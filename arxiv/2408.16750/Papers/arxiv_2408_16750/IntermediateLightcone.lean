module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16750.IntermediateCoreDephase

/-!
# Intermediate-Time Transfer-Matrix Factorization

This module proves the intermediate-time (`x < 2 * t < x + 2 * l`) Fig. 3 transfer-matrix
factorization of the two-interval reduced density matrix for dual-unitary circuits
(`arXiv:2408.16750v3`) under standard Lean axioms, building on the wire-grid factorization
in `IntermediateWireGrid` and re-exporting the soliton-dephased core reduction from
`IntermediateCoreDephase`.

## Main declarations

* `Papers.arxiv_2408_16750.bipartite_iterStaircase_channel`: identifies the two-arm iterated
  staircase channel with `bipartiteMap` of the `p`-th powers of the left/right transfer matrices.
* `Papers.arxiv_2408_16750.exists_intermediate_transfer_factorization`: Fig. 3 exact
  factorization of `reducedDensityMatrix U L l x t` in the intermediate-time window
  `x < 2 * t < x + 2 * l`, including maximally mixed left and right marginals.

## Source correspondence

* Intermediate-time transfer-matrix reduction: `\label{fig:rhoA2}`,
  `\label{sec:entanglementchaotic}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Iterated Staircase Channel -/

private lemma iterStaircase_channel {d l : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (p : ℕ) (A : Matrix (Fin l → Fin d) (Fin l → Fin d) ℂ),
      Matrix.partialTraceRight
        (iterStaircase (leftStaircaseUnitary U l) p *
          (A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ))) *
          (iterStaircase (leftStaircaseUnitary U l) p)ᴴ) =
        (leftTransferChannel U l)^[p] A
  | 0, A => by
      have h1 : iterStaircase (leftStaircaseUnitary U l) 0 = 1 := by simp [iterStaircase_def]
      rw [h1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Function.iterate_zero_apply]
      ext a b; simp [Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply]
  | p + 1, A => by
      set W := leftStaircaseUnitary U l
      let eH : (((Fin l → Fin d) × Fin d) × (Fin p → Fin d)) ≃
          ((Fin l → Fin d) × (Fin (p + 1) → Fin d)) :=
        { toFun := fun ⟨⟨a, x⟩, u⟩ ↦ (a, Fin.cons (α := fun _ ↦ Fin d) x u)
          invFun := fun ⟨a, f⟩ ↦ ((a, f 0), f ∘ Fin.succ)
          left_inv := fun ⟨⟨a, x⟩, u⟩ ↦ Prod.ext (Prod.ext rfl rfl) (funext fun _ ↦ rfl)
          right_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) }
      let eSw : (((Fin l → Fin d) × Fin d) × (Fin p → Fin d)) ≃
          (Fin d × ((Fin l → Fin d) × (Fin p → Fin d))) :=
        (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
      have hhead : (liftStaircaseAt (p := p + 1) W 0).submatrix eH eH = W ⊗ₖ 1 := by
        ext ⟨⟨a, x⟩, u⟩ ⟨⟨b, y⟩, v⟩
        simp only [Matrix.submatrix_apply, liftStaircaseAt_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, eH, Equiv.coe_fn_mk, Fin.cons_zero]
        have hiff : (∀ c' : Fin (p + 1), c' ≠ 0 →
            Fin.cons (α := fun _ ↦ Fin d) x u c' = Fin.cons (α := fun _ ↦ Fin d) y v c') ↔ u = v :=
          ⟨fun h ↦ funext fun j ↦ by simpa using h j.succ (Fin.succ_ne_zero j),
           fun h c' hc' ↦ by
             refine Fin.cases (fun h0 ↦ absurd rfl h0) (fun j _ ↦ ?_) c' hc'
             simp [h]⟩
        simp only [hiff]; split_ifs <;> simp
      have htail : ∀ L : List (Fin p),
          ((L.map fun c : Fin p ↦ liftStaircaseAt (p := p + 1) W c.succ).prod).submatrix eH eH =
            ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (L.map (liftStaircaseAt W)).prod).submatrix
              eSw eSw := by
        intro L; induction L with
        | nil =>
          rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Matrix.one_kronecker_one]
          ext; simp [Matrix.one_apply, eSw.injective.eq_iff]
        | cons c L ih =>
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
            ← Matrix.submatrix_mul_equiv _ _ eH eH eH, ih,
            ← Matrix.mul_one (1 : Matrix (Fin d) (Fin d) ℂ), Matrix.mul_kronecker_mul,
            Matrix.mul_one, ← Matrix.submatrix_mul_equiv _ _ eSw eSw eSw]
          congr 1; ext ⟨⟨a, x⟩, u⟩ ⟨⟨b, y⟩, v⟩
          simp only [Matrix.submatrix_apply, liftStaircaseAt_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, eH, eSw, Equiv.trans_apply,
            Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply, Equiv.refl_apply,
            Equiv.prodAssoc_apply, Equiv.coe_fn_mk, Prod.swap_prod_mk, Fin.cons_succ]
          have hiff : (∀ c' : Fin (p + 1), c' ≠ c.succ →
              Fin.cons (α := fun _ ↦ Fin d) x u c' = Fin.cons (α := fun _ ↦ Fin d) y v c') ↔
              x = y ∧ ∀ j : Fin p, j ≠ c → u j = v j :=
            ⟨fun h ↦ ⟨by simpa using h 0 (Fin.succ_ne_zero c).symm,
                fun j hj ↦ by simpa using h j.succ (fun h' ↦ hj (Fin.succ_injective _ h'))⟩,
             fun ⟨hxy, hu⟩ c' hc' ↦ by
               refine Fin.cases (fun _ ↦ by simpa using hxy) (fun j hj ↦ ?_) c' hc'
               simpa using hu j (fun h' ↦ hj (congrArg Fin.succ h'))⟩
          simp only [hiff]; by_cases hx : x = y <;>
            by_cases hu : ∀ j : Fin p, j ≠ c → u j = v j <;> simp [hx, hu]
      have hiter_sub : (iterStaircase W (p + 1)).submatrix eH eH =
          (W ⊗ₖ (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)) *
            ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ iterStaircase W p).submatrix eSw eSw := by
        have hstep : iterStaircase W (p + 1) = liftStaircaseAt (p := p + 1) W 0 *
            ((List.finRange p).map fun c ↦ liftStaircaseAt (p := p + 1) W c.succ).prod := by
          simp [iterStaircase_def, List.finRange_succ, List.map_map, Function.comp_def]
        rw [hstep, ← Matrix.submatrix_mul_equiv _ _ eH eH eH, hhead, htail, ← iterStaircase_def]
      have hρ_sub : (A ⊗ₖ (((d : ℝ) ^ (p + 1))⁻¹ •
            (1 : Matrix (Fin (p + 1) → Fin d) (Fin (p + 1) → Fin d) ℂ))).submatrix eH eH =
          (((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
            (A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • (1 : Matrix (Fin p → Fin d) _ ℂ)))).submatrix eSw eSw := by
        ext ⟨⟨a, x⟩, u⟩ ⟨⟨b, y⟩, v⟩
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
          Matrix.one_apply, RCLike.real_smul_eq_coe_mul, eH, eSw, Equiv.trans_apply,
          Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply, Equiv.refl_apply,
          Equiv.prodAssoc_apply, Equiv.coe_fn_mk, Prod.swap_prod_mk]
        have hcons : Fin.cons (α := fun _ ↦ Fin d) x u = Fin.cons (α := fun _ ↦ Fin d) y v ↔
            x = y ∧ u = v :=
          ⟨fun h ↦ ⟨by simpa using congr_fun h 0, funext fun j ↦ by simpa using congr_fun h j.succ⟩,
           fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
        simp only [hcons]; by_cases hx : x = y <;> by_cases hu : u = v
        · simp only [hx, hu, and_self, ↓reduceIte, mul_one, pow_succ', mul_inv]; push_cast; ring
        all_goals simp [hx, hu]
      have htr : Matrix.partialTraceRight
            (iterStaircase W (p + 1) * (A ⊗ₖ (((d : ℝ) ^ (p + 1))⁻¹ • 1)) *
              (iterStaircase W (p + 1))ᴴ) =
          Matrix.partialTraceRight (Matrix.partialTraceRight
            ((iterStaircase W (p + 1) * (A ⊗ₖ (((d : ℝ) ^ (p + 1))⁻¹ • 1)) *
              (iterStaircase W (p + 1))ᴴ).submatrix eH eH)) := by
        let eCons : Fin d × (Fin p → Fin d) ≃ (Fin (p + 1) → Fin d) :=
          { toFun := fun ⟨x, u⟩ ↦ Fin.cons (α := fun _ ↦ Fin d) x u
            invFun := fun f ↦ (f 0, f ∘ Fin.succ)
            left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
            right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
        ext a b; simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
        rw [← eCons.sum_comp, Fintype.sum_prod_type]; rfl
      have hct : ((iterStaircase W (p + 1))ᴴ).submatrix eH eH =
          ((iterStaircase W (p + 1)).submatrix eH eH)ᴴ := by ext; simp [Matrix.conjTranspose_apply]
      have hct2 : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ iterStaircase W p).submatrix eSw eSw)ᴴ =
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (iterStaircase W p)ᴴ).submatrix eSw eSw := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases h : (eSw i).1 = (eSw j).1 <;> simp [h, eq_comm]
      rw [htr, ← Matrix.submatrix_mul_equiv (iterStaircase W (p + 1) * _) _ eH eH eH,
        ← Matrix.submatrix_mul_equiv (iterStaircase W (p + 1)) _ eH eH eH, hct, hiter_sub,
        hρ_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        hct2]
      have hmid :
          ((W ⊗ₖ (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)) *
            (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ iterStaircase W p).submatrix eSw eSw) *
            ((((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
              (A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)))).submatrix
                eSw eSw) *
            ((((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (iterStaircase W p)ᴴ).submatrix eSw eSw) *
              (Wᴴ ⊗ₖ (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)))) =
          (W ⊗ₖ (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)) *
            ((((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
              (iterStaircase W p * (A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • 1)) * (iterStaircase W p)ᴴ)).submatrix
                eSw eSw) *
            (Wᴴ ⊗ₖ (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)) := by
        calc _ = (W ⊗ₖ (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)) *
              ((((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ iterStaircase W p).submatrix eSw eSw) *
               ((((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
                 (A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • 1))).submatrix eSw eSw) *
               (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (iterStaircase W p)ᴴ).submatrix eSw eSw)) *
              (Wᴴ ⊗ₖ (1 : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
                ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                Matrix.mul_one]
      rw [hmid, Matrix.partialTraceRight_mul_kronecker_one,
        Matrix.partialTraceRight_kronecker_one_mul]
      have hpt : Matrix.partialTraceRight
            ((((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
              (iterStaircase W p * (A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • 1)) * (iterStaircase W p)ᴴ)).submatrix
                eSw eSw) =
          (Matrix.partialTraceRight
            (iterStaircase W p * (A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • 1)) * (iterStaircase W p)ᴴ)) ⊗ₖ
            ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
        ext ⟨a, x⟩ ⟨b, y⟩
        simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, eSw, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.prodComm_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.swap_prod_mk,
          ← Finset.mul_sum, mul_comm]
      rw [hpt, iterStaircase_channel U p A, ← leftTransferChannel_def, Function.iterate_succ_apply']

/-- Two-arm iterated staircase unitary channel coincides with the bipartite folded transfer-matrix
power `bipartiteMap (((d : ℂ)⁻¹ • leftTransferMatrix U₁ l) ^ p) (...)`. -/
theorem bipartite_iterStaircase_channel {d l : ℕ}
    (U₁ U₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p : ℕ)
    (X : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ) :
    let eSep := Equiv.prodProdProdComm (Fin l → Fin d) (Fin l → Fin d)
      (Fin p → Fin d) (Fin p → Fin d)
    let Uboth := (iterStaircase (leftStaircaseUnitary U₁ l) p ⊗ₖ
      iterStaircase (leftStaircaseUnitary U₂ l) p).submatrix eSep eSep
    Matrix.partialTraceRight
      (Uboth * (X ⊗ₖ (((d : ℝ) ^ (2 * p))⁻¹ •
        (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ))) * Ubothᴴ) =
      bipartiteMap (((d : ℂ)⁻¹ • leftTransferMatrix U₁ l) ^ p)
        (((d : ℂ)⁻¹ • leftTransferMatrix U₂ l) ^ p) X := by
  intro eSep Uboth
  have hprod : ∀ A B : Matrix (Fin l → Fin d) (Fin l → Fin d) ℂ,
      Matrix.partialTraceRight
        (Uboth * ((A ⊗ₖ B) ⊗ₖ (((d : ℝ) ^ (2 * p))⁻¹ •
          (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ))) * Ubothᴴ) =
      (leftTransferChannel U₁ l)^[p] A ⊗ₖ (leftTransferChannel U₂ l)^[p] B := fun A B ↦ by
    have hstate : ((A ⊗ₖ B) ⊗ₖ (((d : ℝ) ^ (2 * p))⁻¹ •
          (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ))) =
        ((A ⊗ₖ (((d : ℝ) ^ p)⁻¹ • (1 : Matrix (Fin p → Fin d) _ ℂ))) ⊗ₖ
          (B ⊗ₖ (((d : ℝ) ^ p)⁻¹ • (1 : Matrix (Fin p → Fin d) _ ℂ)))).submatrix eSep eSep := by
      ext ⟨⟨a₁, a₂⟩, ⟨x₁, x₂⟩⟩ ⟨⟨b₁, b₂⟩, ⟨y₁, y₂⟩⟩
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        Matrix.one_apply, RCLike.real_smul_eq_coe_mul, eSep, Equiv.prodProdProdComm_apply,
        Prod.mk.injEq]
      by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂
      · simp only [h1, h2, and_self, ↓reduceIte, mul_one, show 2 * p = p + p by omega, pow_add,
          mul_inv]; push_cast; ring
      all_goals simp [h1, h2]
    have hct : Ubothᴴ = ((iterStaircase (leftStaircaseUnitary U₁ l) p)ᴴ ⊗ₖ
        (iterStaircase (leftStaircaseUnitary U₂ l) p)ᴴ).submatrix eSep eSep := by
      ext; simp [Uboth, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hstate, hct]; dsimp only [Uboth]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← iterStaircase_channel U₁ p A, ← iterStaircase_channel U₂ p B]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
      eSep, Equiv.prodProdProdComm_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have hlin_lhs : ∀ (f : (Fin l → Fin d) → Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ),
      Matrix.partialTraceRight
        (Uboth * ((∑ i, f i) ⊗ₖ (((d : ℝ) ^ (2 * p))⁻¹ •
          (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ))) * Ubothᴴ) =
      ∑ i, Matrix.partialTraceRight
        (Uboth * (f i ⊗ₖ (((d : ℝ) ^ (2 * p))⁻¹ •
          (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ))) * Ubothᴴ) := fun f ↦ by
    ext a b; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hlin_rhs : ∀ (f : (Fin l → Fin d) → Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ),
      bipartiteMap (((d : ℂ)⁻¹ • leftTransferMatrix U₁ l) ^ p)
        (((d : ℂ)⁻¹ • leftTransferMatrix U₂ l) ^ p) (∑ i, f i) =
      ∑ i, bipartiteMap (((d : ℂ)⁻¹ • leftTransferMatrix U₁ l) ^ p)
        (((d : ℂ)⁻¹ • leftTransferMatrix U₂ l) ^ p) (f i) := fun f ↦ by
    ext a b
    simp only [bipartiteMap_def, foldedToOpBip_apply, Matrix.sum_apply, Matrix.mulVec, dotProduct,
      opToFoldedBip_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  conv_lhs => rw [matrix_eq_sum_kronecker X]
  conv_rhs => rw [matrix_eq_sum_kronecker X]
  rw [hlin_lhs, hlin_rhs]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [hlin_lhs, hlin_rhs]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [hprod, bipartiteMap_kronecker, ← opToFolded_leftTransferChannel_iterate,
    ← opToFolded_leftTransferChannel_iterate, foldedToOp_opToFolded, foldedToOp_opToFolded]

/-! ### 2. Master Intermediate-Time Transfer-Matrix Factorization (Fig. 3) -/

private lemma partialTraceLeft_kronecker_conj_unitary {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    {U₁ : Matrix α α ℂ} (hU₁ : U₁ ∈ Matrix.unitaryGroup α ℂ)
    (U₂ : Matrix β β ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix.partialTraceLeft ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ) =
      U₂ * Matrix.partialTraceLeft ρ * U₂ᴴ := by
  have hsw := partialTraceRight_kronecker_conj_unitary hU₁ U₂ (ρ.submatrix Prod.swap Prod.swap)
  have h1 : Matrix.partialTraceRight ((U₂ ⊗ₖ U₁) * ρ.submatrix Prod.swap Prod.swap * (U₂ ⊗ₖ U₁)ᴴ) =
      Matrix.partialTraceLeft ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ) := by
    ext a b; simp only [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_kronecker, Prod.swap_prod_mk]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : Matrix.partialTraceRight (ρ.submatrix Prod.swap Prod.swap) =
      Matrix.partialTraceLeft ρ := by
    ext; simp [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  rw [← h1, hsw, h2]

private lemma partialTrace_block_sandwich {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
    (U : Matrix (α × β) (α × β) ℂ) (X : Matrix (α × γ) (α × γ) ℂ)
    (M : Matrix β β ℂ) (N : Matrix δ δ ℂ) (d1 d2 : δ) (a1 a2 : α) :
    (∑ f : β, ∑ c : γ,
      ((U ⊗ₖ (1 : Matrix (γ × δ) (γ × δ) ℂ)) *
        Matrix.of (fun r s : (α × β) × (γ × δ) ↦ X (r.1.1, r.2.1) (s.1.1, s.2.1) *
          (M r.1.2 s.1.2 * N r.2.2 s.2.2)) *
        (U ⊗ₖ (1 : Matrix (γ × δ) (γ × δ) ℂ))ᴴ) ((a1, f), (c, d1)) ((a2, f), (c, d2))) =
    N d1 d2 * Matrix.partialTraceRight (U * (Matrix.partialTraceRight X ⊗ₖ M) * Uᴴ) a1 a2 := by
  have hterm : ∀ f c,
      ((U ⊗ₖ (1 : Matrix (γ × δ) (γ × δ) ℂ)) *
        Matrix.of (fun r s : (α × β) × (γ × δ) ↦ X (r.1.1, r.2.1) (s.1.1, s.2.1) *
          (M r.1.2 s.1.2 * N r.2.2 s.2.2)) *
        (U ⊗ₖ (1 : Matrix (γ × δ) (γ × δ) ℂ))ᴴ) ((a1, f), (c, d1)) ((a2, f), (c, d2)) =
      N d1 d2 * ∑ x2 : α × β,
        (∑ x1 : α × β, U (a1, f) x1 * (X (x1.1, c) (x2.1, c) * M x1.2 x2.2)) * Uᴴ x2 (a2, f) := by
    intro f c
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := α × β), Matrix.of_apply,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ ↦ ?_
    rw [Finset.sum_eq_single (c, d2) (fun _ _ h ↦ by simp [h]) (by simp)]
    simp only [↓reduceIte, mul_one]
    rw [← mul_assoc]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ ↦ ?_
    rw [Finset.sum_eq_single (c, d1) (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
    simp only [↓reduceIte, mul_one]; ring
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x2 _ ↦ ?_
  simp_rw [← Finset.sum_mul]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x1 _ ↦ ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Master Intermediate-Time Transfer-Matrix Factorization (Fig. 3)**: for `1 ≤ d`, dual-unitary
`U`, `l ≤ x`, `x < 2 * t < x + 2 * l`, and `2 * l + x + 2 * t ≤ L`, the disjoint-interval reduced
density matrix is unitarily equivalent (by a product unitary on `A_L ∪ A_R`) to `2 * l` maximally
mixed decoupled qudits tensored with `p = min x (2 * t - l)` steps of left and right spatial
transfer matrices acting on `coreTwoIntervalState U l x t`, whose left and right marginals are both
maximally mixed. -/
theorem exists_intermediate_transfer_factorization {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (L : ℕ) [NeZero L] (l x t : ℕ)
    (hlx : l ≤ x) (ht1 : x < 2 * t) (ht2 : 2 * t < x + 2 * l)
    (hL : 2 * l + x + 2 * t ≤ L) :
    let p := min x (2 * t - l)
    ∃ (e : (disjointIntervalCells L l x → Fin d × Fin d) ≃ StrippedConfig l d)
      (W : Matrix (disjointIntervalCells L l x → Fin d × Fin d)
        (disjointIntervalCells L l x → Fin d × Fin d) ℂ),
      W ∈ Matrix.unitaryGroup (disjointIntervalCells L l x → Fin d × Fin d) ℂ ∧
      (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm =
        ((((d : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ
          bipartiteMap
            (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p)
            (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p)
            (coreTwoIntervalState U l x t)) ∧
      Matrix.partialTraceLeft (bipartiteMap
          (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p)
          (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p)
          (coreTwoIntervalState U l x t)) =
        ((d : ℝ) ^ l)⁻¹ • 1 ∧
      Matrix.partialTraceRight (bipartiteMap
          (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p)
          (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p)
          (coreTwoIntervalState U l x t)) =
        ((d : ℝ) ^ l)⁻¹ • 1 := by
  intro p
  have hp : p ≤ x := Nat.min_le_left _ _
  have hLx : 2 * l + x ≤ L := by omega
  have hrn : 2 * t ≤ l + x + l := by omega
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := hU.mem_unitaryGroup
  let eL := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : l ≤ L))
    (Equiv.refl (Fin d × Fin d))
  let eR := Equiv.arrowCongr (intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L))
    (Equiv.refl (Fin d × Fin d))
  let hlen : l + x + l = 2 * l + x := by omega
  let eLen := Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin d × Fin d))
  let eSplit := disjointIntervalSplitEquiv hLx (Fin d × Fin d)
  let eCell := (Equiv.prodCongr eL eR).trans eSplit.symm
  let eWireA := Equiv.prodCongr (cellToWireEquiv l d).symm (cellToWireEquiv l d).symm
  let eFull : (WireConfig l d × WireConfig l d) ≃ (disjointIntervalCells L l x → Fin d × Fin d) :=
    eWireA.trans eCell
  let e : (disjointIntervalCells L l x → Fin d × Fin d) ≃ StrippedConfig l d :=
    eFull.symm.trans (strippedWireEquiv l d)
  obtain ⟨WL, WR, WG, hWL, hWR, hWG, hWedges⟩ := wireProd_wedges_submatrix_threeBlock (x := x)
    (t := t) hU_mem
  let W_wire : Matrix (WireConfig l d × WireConfig l d) (WireConfig l d × WireConfig l d) ℂ :=
    (WL ⊗ₖ WR)ᴴ
  have hW_wire_u : W_wire ∈ Matrix.unitaryGroup (WireConfig l d × WireConfig l d) ℂ :=
    conjTranspose_mem_unitaryGroup (kronecker_mem_unitaryGroup hWL hWR)
  let W : Matrix (disjointIntervalCells L l x → Fin d × Fin d)
      (disjointIntervalCells L l x → Fin d × Fin d) ℂ := W_wire.submatrix eFull.symm eFull.symm
  have hctW : Wᴴ = W_wireᴴ.submatrix eFull.symm eFull.symm := by
    ext; simp [W, Matrix.conjTranspose_apply]
  have hW_u : W ∈ Matrix.unitaryGroup (disjointIntervalCells L l x → Fin d × Fin d) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr <| by
      rw [Matrix.star_eq_conjTranspose, hctW, Matrix.submatrix_mul_equiv,
        show W_wire * W_wireᴴ = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_wire_u]
      ext; simp [Matrix.one_apply]
  set V_LR := wireProd U (l + x + l) (leftFullGateList l x t) *
    wireProd U (l + x + l) (rightFullGateList l x t)
  set V_core := wireProd U (l + x + l) (coreGateList l x t)
  set ρ_inner := V_LR * V_core * wireCoreState d (l + x + l) (2 * t) hrn * (V_LR * V_core)ᴴ
  have hstrip : (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull =
      Matrix.partialTraceRight
        (ρ_inner.submatrix (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d)) := by
    have hred_wire : (reducedDensityMatrix U L l x t).submatrix eFull eFull =
        Matrix.partialTraceRight
          ((wireProd U (l + x + l) (pyramidGateList (l + x + l) (2 * t)) *
            wireCoreState d (l + x + l) (2 * t) hrn *
            (wireProd U (l + x + l) (pyramidGateList (l + x + l) (2 * t)))ᴴ).submatrix
            (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d)) := by
      have h1 := reducedDensityMatrix_eq_traceGap U l x t hLx
      dsimp only at h1
      rw [intervalReducedDensity_eq_pyramidIter hd hU_mem 0 (2 * l + x) t hL] at h1
      have hpyr_congr : (pyramidIter U (2 * l + x) (2 * t)).submatrix eLen eLen =
          pyramidIter U (l + x + l) (2 * t) := by
        have haux : ∀ m (hm : l + x + l = m),
            (pyramidIter U m (2 * t)).submatrix
              (Equiv.arrowCongr (finCongr hm) (Equiv.refl (Fin d × Fin d)))
              (Equiv.arrowCongr (finCongr hm) (Equiv.refl (Fin d × Fin d))) =
            pyramidIter U (l + x + l) (2 * t) := by
          intro m hm; subst hm; simp
        exact haux (2 * l + x) hlen
      rw [hpyr_congr] at h1
      have hcell : (reducedDensityMatrix U L l x t).submatrix eCell eCell =
          traceGap l x l (pyramidIter U (l + x + l) (2 * t)) := by
        dsimp only [eCell]; rw [Equiv.coe_trans, ← Matrix.submatrix_submatrix]; exact h1
      dsimp only [eFull]; rw [Equiv.coe_trans, ← Matrix.submatrix_submatrix, hcell, traceGap_def,
        ← pyramidIter_submatrix_wire hd hU (l + x + l) (2 * t) hrn]
      ext a b; simp only [Matrix.submatrix_apply, Matrix.partialTraceRight_apply]
      rw [← (cellToWireEquiv x d).symm.sum_comp]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have harg : ∀ w : WireConfig l d × WireConfig l d,
          (cellToWireEquiv (l + x + l) d).symm (wireThreeBlockEquiv l x d (w, μ)) =
            threeBlockEquiv l x l (Fin d × Fin d) (eWireA w, (cellToWireEquiv x d).symm μ) := by
        intro ⟨w1, w2⟩; apply (cellToWireEquiv (l + x + l) d).injective
        rw [Equiv.apply_symm_apply, cellToWire_threeBlock]; simp [eWireA]
      rw [harg a, harg b]
    rw [← Matrix.submatrix_mul_equiv (W * _) _ eFull eFull eFull,
      ← Matrix.submatrix_mul_equiv W _ eFull eFull eFull, hctW,
      Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
      Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id, hred_wire]
    have hfac : wireProd U (l + x + l) (pyramidGateList (l + x + l) (2 * t)) =
        (wireProd U (l + x + l) (wlGateList l x t) *
          wireProd U (l + x + l) (wgGateList l x t) *
          wireProd U (l + x + l) (wrGateList l x t)) * (V_LR * V_core) := by
      rw [wireProd_pyramidGateList_factor U l x t hlx ht1]
      simp only [V_LR, V_core, Matrix.mul_assoc]
    have hct1 : ((wireProd U (l + x + l) (wlGateList l x t) *
          wireProd U (l + x + l) (wgGateList l x t) *
          wireProd U (l + x + l) (wrGateList l x t))ᴴ).submatrix
          (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d) = ((WL ⊗ₖ WR) ⊗ₖ WG)ᴴ := by
      rw [← hWedges]; ext; simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    have hmid : (wireProd U (l + x + l) (pyramidGateList (l + x + l) (2 * t)) *
          wireCoreState d (l + x + l) (2 * t) hrn *
          (wireProd U (l + x + l) (pyramidGateList (l + x + l) (2 * t)))ᴴ).submatrix
          (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d) =
        ((WL ⊗ₖ WR) ⊗ₖ WG) *
          (ρ_inner.submatrix (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d)) *
          ((WL ⊗ₖ WR) ⊗ₖ WG)ᴴ := by
      rw [hfac, Matrix.conjTranspose_mul]
      have hre : (wireProd U (l + x + l) (wlGateList l x t) *
            wireProd U (l + x + l) (wgGateList l x t) *
            wireProd U (l + x + l) (wrGateList l x t)) * (V_LR * V_core) *
            wireCoreState d (l + x + l) (2 * t) hrn *
            ((V_LR * V_core)ᴴ * (wireProd U (l + x + l) (wlGateList l x t) *
              wireProd U (l + x + l) (wgGateList l x t) *
              wireProd U (l + x + l) (wrGateList l x t))ᴴ) =
          (wireProd U (l + x + l) (wlGateList l x t) *
            wireProd U (l + x + l) (wgGateList l x t) *
            wireProd U (l + x + l) (wrGateList l x t)) * ρ_inner *
            (wireProd U (l + x + l) (wlGateList l x t) *
              wireProd U (l + x + l) (wgGateList l x t) *
              wireProd U (l + x + l) (wrGateList l x t))ᴴ := by
        simp only [ρ_inner, Matrix.mul_assoc]
      rw [hre, ← Matrix.submatrix_mul_equiv _ _ (wireThreeBlockEquiv l x d)
          (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d),
        ← Matrix.submatrix_mul_equiv _ _ (wireThreeBlockEquiv l x d)
          (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d), hWedges, hct1]
    rw [hmid, partialTraceRight_kronecker_conj_unitary hWG]
    have hWW : W_wire * (WL ⊗ₖ WR) = 1 := by
      simpa [W_wire, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (kronecker_mem_unitaryGroup hWL hWR)
    have hWW' : (WL ⊗ₖ WR)ᴴ * W_wireᴴ = 1 := by
      simpa [W_wire, Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (kronecker_mem_unitaryGroup hWL hWR)
    set M0 := Matrix.partialTraceRight
      (ρ_inner.submatrix (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d))
    calc W_wire * ((WL ⊗ₖ WR) * M0 * (WL ⊗ₖ WR)ᴴ) * W_wireᴴ
        = (W_wire * (WL ⊗ₖ WR)) * M0 * ((WL ⊗ₖ WR)ᴴ * W_wireᴴ) := by simp only [Matrix.mul_assoc]
      _ = M0 := by rw [hWW, hWW', Matrix.one_mul, Matrix.mul_one]
  set eC := coreBlockEquiv l x p d hp
  obtain ⟨V_AC, hV_core_C⟩ := wireProd_coreGateList_submatrix_coreBlock (l := l) (x := x) (t := t) U
  obtain ⟨ρ_AC, hρ_AC⟩ := wireCoreState_submatrix_coreBlock (d := d) hlx ht1 ht2
  let X_AC := V_AC * ρ_AC * V_ACᴴ
  have hcore_C : (V_core * wireCoreState d (l + x + l) (2 * t) hrn * V_coreᴴ).submatrix eC eC =
      X_AC ⊗ₖ ((((d : ℝ) ^ (2 * p))⁻¹ •
          (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) ⊗ₖ
        (((d : ℝ) ^ (2 * l))⁻¹ •
          (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ))) := by
    have hct : (V_coreᴴ).submatrix eC eC = (V_core.submatrix eC eC)ᴴ := by
      ext; simp [Matrix.conjTranspose_apply]
    rw [← Matrix.submatrix_mul_equiv (V_core * _) _ eC eC eC,
      ← Matrix.submatrix_mul_equiv V_core _ eC eC eC, hct, hV_core_C, hρ_AC,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hcore_id : Matrix.partialTraceRight X_AC = coreTwoIntervalState U l x t := by
    rw [coreTwoIntervalState_def]
    let eEnv : (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) ×
        (((Fin p → Fin d) × (Fin p → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d)))) ≃
        ((Fin (x + l) → Fin d) × (Fin (l + x) → Fin d)) :=
      { toFun := fun ⟨⟨lC, rC⟩, ⟨⟨rF, lF⟩, ⟨rL, lR⟩⟩⟩ ↦
          (fun a ↦ if h1 : a.1 < x - p then lC ⟨a.1, h1⟩
            else if h2 : a.1 < x then lF ⟨x - 1 - a.1, by omega⟩ else lR ⟨a.1 - x, by omega⟩,
           fun b ↦ if h1 : b.1 < l then rL ⟨b.1, h1⟩
            else if h2 : b.1 < l + p then rF ⟨b.1 - l, by omega⟩
            else rC ⟨b.1 - (l + p), by omega⟩)
        invFun := fun ⟨lE, rE⟩ ↦
          ((fun k ↦ lE ⟨k.1, by omega⟩, fun k ↦ rE ⟨l + p + k.1, by omega⟩),
           ((fun c ↦ rE ⟨l + c.1, by omega⟩, fun c ↦ lE ⟨x - 1 - c.1, by omega⟩),
            (fun i ↦ rE ⟨i.1, by omega⟩, fun j ↦ lE ⟨x + j.1, by omega⟩)))
        left_inv := fun ⟨⟨lC, rC⟩, ⟨⟨rF, lF⟩, ⟨rL, lR⟩⟩⟩ ↦
          Prod.ext
            (Prod.ext (funext fun k ↦ by simp [k.2]) (funext fun k ↦ by
              simp only [show ¬ (l + p + k.1 < l) by omega, show ¬ (l + p + k.1 < l + p) by omega,
                ↓reduceDIte]; exact congrArg rC (Fin.ext (by dsimp; omega))))
            (Prod.ext
              (Prod.ext (funext fun c ↦ by
                simp only [show ¬ (l + c.1 < l) by omega, show l + c.1 < l + p by omega,
                  ↓reduceDIte]
                exact congrArg rF (Fin.ext (by dsimp; omega)))
                (funext fun c ↦ by
                  have hc := c.2
                  simp only [show ¬ (x - 1 - c.1 < x - p) by omega, show x - 1 - c.1 < x by omega,
                    ↓reduceDIte]; exact congrArg lF (Fin.ext (by dsimp; omega))))
              (Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun j ↦ by
                simp only [show ¬ (x + j.1 < x - p) by omega, show ¬ (x + j.1 < x) by omega,
                  ↓reduceDIte]; exact congrArg lR (Fin.ext (by dsimp; omega)))))
        right_inv := fun ⟨lE, rE⟩ ↦ Prod.ext
          (funext fun a ↦ by
            dsimp only; split_ifs <;> first | rfl | exact congrArg lE (Fin.ext (by dsimp; omega)))
          (funext fun b ↦ by
            dsimp only; split_ifs <;> first | rfl | exact congrArg rE (Fin.ext (by dsimp; omega))) }
    have hact_eq : ∀ a c0 fd0,
        (activeWireEquiv l x d).symm (a, eEnv (c0, fd0)) = eC ((a, c0), fd0) := by
      intro ⟨lL, rR⟩ ⟨lC, rC⟩ ⟨⟨rF, lF⟩, ⟨rL, lR⟩⟩
      refine Prod.ext (funext fun u ↦ ?_) (funext fun v ↦ ?_)
      · simp only [eEnv, eC, activeWireEquiv_symm_apply, coreBlockEquiv_apply, Equiv.coe_fn_mk]
        by_cases h1 : u.1 < l
        · simp [h1]
        · by_cases h2 : u.1 < l + x - p
          · simp [h1, h2, show u.1 - l < x - p by omega]
          · by_cases h3 : u.1 < l + x
            · simp only [h1, h2, h3, ↓reduceDIte, show ¬ (u.1 - l < x - p) by omega,
                show u.1 - l < x by omega]; exact congrArg lF (Fin.ext (by dsimp; omega))
            · simp only [h1, h2, h3, ↓reduceDIte, show ¬ (u.1 - l < x - p) by omega,
                show ¬ (u.1 - l < x) by omega]; exact congrArg lR (Fin.ext (by dsimp; omega))
      · simp only [eEnv, eC, activeWireEquiv_symm_apply, coreBlockEquiv_apply, Equiv.coe_fn_mk]
        by_cases h1 : v.1 < l
        · simp [h1, show v.1 < l + x by omega]
        · by_cases h2 : v.1 < l + p
          · simp [h1, h2, show v.1 < l + x by omega]
          · by_cases h3 : v.1 < l + x <;> simp [h1, h2, h3]
    have hcore_min : wireCoreState d (l + x + l) (min (2 * t) (l + x + l)) (Nat.min_le_right _ _) =
        wireCoreState d (l + x + l) (2 * t) hrn := by
      have hm : min (2 * t) (l + x + l) = 2 * t := Nat.min_eq_left hrn
      ext p1 q1; simp [wireCoreState_apply, hm]
    ext a b; simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
    conv_rhs => rw [← eEnv.sum_comp, Fintype.sum_prod_type]
    rw [hcore_min]; simp_rw [hact_eq]
    have hpt : ∀ c0 fd0, (V_core * wireCoreState d (l + x + l) (2 * t) hrn * V_coreᴴ)
        (eC ((a, c0), fd0)) (eC ((b, c0), fd0)) = X_AC (a, c0) (b, c0) *
        ((((d : ℝ) ^ (2 * p))⁻¹ • (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) ⊗ₖ
          (((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)))
            fd0 fd0 :=
      fun c0 fd0 ↦ by
        simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] using
          congrArg (fun M ↦ M ((a, c0), fd0) ((b, c0), fd0)) hcore_C
    have htr1 : (∑ x_1 : ((Fin p → Fin d) × (Fin p → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d)),
        ((((d : ℝ) ^ (2 * p))⁻¹ • (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) ⊗ₖ
          (((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)))
            x_1 x_1) = 1 :=
      (isDensityMatrix_kronecker
        (isDensityMatrix_inv_pow_smul_one hd (by simp [show 2 * p = p + p by omega, pow_add]))
        (isDensityMatrix_inv_pow_smul_one hd
          (by simp [show 2 * l = l + l by omega, pow_add]))).trace
    apply Finset.sum_congr rfl
    intro c0 _
    calc X_AC (a, c0) (b, c0)
        = X_AC (a, c0) (b, c0) * 1 := (mul_one _).symm
      _ = X_AC (a, c0) (b, c0) *
          (∑ x_1 : ((Fin p → Fin d) × (Fin p → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d)),
            ((((d : ℝ) ^ (2 * p))⁻¹ • (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) ⊗ₖ
              (((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)))
                x_1 x_1) := congrArg (X_AC (a, c0) (b, c0) * ·) htr1.symm
      _ = ∑ fd0, X_AC (a, c0) (b, c0) *
            ((((d : ℝ) ^ (2 * p))⁻¹ • (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) ⊗ₖ
              (((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)))
                fd0 fd0 := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun fd0 _ ↦ (hpt c0 fd0).symm
  set eSep := Equiv.prodProdProdComm (Fin l → Fin d) (Fin l → Fin d)
    (Fin p → Fin d) (Fin p → Fin d)
  set Uboth := (iterStaircase (leftStaircaseUnitary U l) p ⊗ₖ
    iterStaircase (leftStaircaseUnitary (swapGate d * U * swapGate d) l) p).submatrix eSep eSep
  have hmain : (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm =
      ((((d : ℝ) ^ (2 * l))⁻¹ •
          (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ
        bipartiteMap
          (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p)
          (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p)
          (coreTwoIntervalState U l x t)) := by
    let eTot := (quadRearrEquiv l x p d).trans eC
    have hV_LR_tot := wireProd_fullStaircases_submatrix_coreBlock (l := l) (x := x) (t := t) U
    have hρ_tot : ρ_inner.submatrix eTot eTot =
        (Uboth ⊗ₖ (1 : Matrix (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) ×
            ((Fin l → Fin d) × (Fin l → Fin d))) _ ℂ)) *
          Matrix.of (fun r s :
              (((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin p → Fin d) × (Fin p → Fin d))) ×
              (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) ×
                ((Fin l → Fin d) × (Fin l → Fin d))) ↦
            X_AC (r.1.1, r.2.1) (s.1.1, s.2.1) *
              ((((d : ℝ) ^ (2 * p))⁻¹ •
                (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) r.1.2 s.1.2 *
               (((d : ℝ) ^ (2 * l))⁻¹ •
                (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) r.2.2 s.2.2)) *
          (Uboth ⊗ₖ 1)ᴴ := by
      have hct : (V_LRᴴ).submatrix eTot eTot = (V_LR.submatrix eTot eTot)ᴴ := by
        ext; simp [Matrix.conjTranspose_apply]
      have hre : ρ_inner = V_LR * (V_core * wireCoreState d (l + x + l) (2 * t) hrn * V_coreᴴ) *
          V_LRᴴ := by simp only [ρ_inner, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hmid : (V_core * wireCoreState d (l + x + l) (2 * t) hrn * V_coreᴴ).submatrix eTot eTot =
          Matrix.of (fun r s ↦ X_AC (r.1.1, r.2.1) (s.1.1, s.2.1) *
            ((((d : ℝ) ^ (2 * p))⁻¹ •
              (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) r.1.2 s.1.2 *
             (((d : ℝ) ^ (2 * l))⁻¹ •
              (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) r.2.2 s.2.2)) := by
        ext ⟨⟨a, f⟩, ⟨c, d0⟩⟩ ⟨⟨a', f'⟩, ⟨c', d0'⟩⟩
        simpa [eTot, quadRearrEquiv_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] using
          congrArg (fun M ↦ M ((a, c), (f, d0)) ((a', c'), (f', d0'))) hcore_C
      rw [hre, ← Matrix.submatrix_mul_equiv (V_LR * _) _ eTot eTot eTot,
        ← Matrix.submatrix_mul_equiv V_LR _ eTot eTot eTot, hct, hV_LR_tot, hmid]
    let eGap : (((Fin p → Fin d) × (Fin p → Fin d)) ×
        ((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d))) ≃ WireConfig x d :=
      { toFun := fun ⟨⟨rF, lF⟩, ⟨lC, rC⟩⟩ ↦
          (fun a : Fin x ↦ if h : a.1 < x - p then lC ⟨a.1, h⟩ else lF ⟨x - 1 - a.1, by omega⟩,
           fun b : Fin x ↦ if h : b.1 < p then rF ⟨b.1, h⟩ else rC ⟨b.1 - p, by omega⟩)
        invFun := fun g ↦
          ((fun c ↦ g.2 ⟨c.1, by omega⟩, fun c ↦ g.1 ⟨x - 1 - c.1, by omega⟩),
           (fun k ↦ g.1 ⟨k.1, by omega⟩, fun k ↦ g.2 ⟨p + k.1, by omega⟩))
        left_inv := fun ⟨⟨rF, lF⟩, ⟨lC, rC⟩⟩ ↦
          Prod.ext (Prod.ext (funext fun c ↦ by simp [c.2]) (funext fun c ↦ by
            have hc := c.2; simp only [show ¬ (x - 1 - c.1 < x - p) by omega, ↓reduceDIte]
            exact congrArg lF (Fin.ext (by dsimp; omega))))
            (Prod.ext (funext fun k ↦ by simp [k.2]) (funext fun k ↦ by
              simp only [show ¬ (p + k.1 < p) by omega, ↓reduceDIte]
              exact congrArg rC (Fin.ext (by dsimp; omega))))
        right_inv := fun g ↦ Prod.ext
          (funext fun a ↦ by
            dsimp only; split_ifs <;> first | rfl | exact congrArg g.1 (Fin.ext (by dsimp; omega)))
          (funext fun b ↦ by
            dsimp only
            split_ifs <;> first | rfl | exact congrArg g.2 (Fin.ext (by dsimp; omega))) }
    have harg : ∀ d0 a0 f0 c0,
        wireThreeBlockEquiv l x d ((strippedWireEquiv l d).symm (d0, a0), eGap (f0, c0)) =
          eTot ((a0, f0), (c0, d0)) := fun ⟨rL, lR⟩ ⟨lL, rR⟩ ⟨rF, lF⟩ ⟨lC, rC⟩ ↦
      Prod.ext
        (funext fun u ↦ by
          simp only [wireThreeBlockEquiv_apply, strippedWireEquiv_symm_apply, eGap, eTot,
            Equiv.trans_apply, quadRearrEquiv_apply, eC, coreBlockEquiv_apply, Equiv.coe_fn_mk,
            finRevConfigEquiv_apply]
          by_cases h1 : u.1 < l
          · simp [h1]
          · by_cases h2 : u.1 < l + x - p
            · simp [h1, h2, show u.1 < l + x by omega, show u.1 - l < x - p by omega]
            · by_cases h3 : u.1 < l + x
              · simp only [h1, h2, h3, show ¬ (u.1 - l < x - p) by omega, ↓reduceDIte]
                exact congrArg lF (Fin.ext (by dsimp; omega))
              · simp [h1, h2, h3])
        (funext fun v ↦ by
          simp only [wireThreeBlockEquiv_apply, strippedWireEquiv_symm_apply, eGap, eTot,
            Equiv.trans_apply, quadRearrEquiv_apply, eC, coreBlockEquiv_apply, Equiv.coe_fn_mk]
          by_cases h1 : v.1 < l
          · simp [h1]
          · by_cases h2 : v.1 < l + p
            · simp [h1, h2, show v.1 < l + x by omega, show v.1 - l < p by omega]
            · by_cases h3 : v.1 < l + x
              · simp only [h1, h2, h3, show ¬ (v.1 - l < p) by omega, ↓reduceDIte]
                exact congrArg rC (Fin.ext (by dsimp; omega))
              · simp [h1, h2, h3])
    have he_symm : e.symm = (strippedWireEquiv l d).symm.trans eFull := rfl
    rw [he_symm, Equiv.coe_trans, ← Matrix.submatrix_submatrix, hstrip]
    have hstep_b : Matrix.partialTraceRight
          (Uboth * (coreTwoIntervalState U l x t ⊗ₖ
            (((d : ℝ) ^ (2 * p))⁻¹ • (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ))) *
            Ubothᴴ) =
        bipartiteMap (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p)
          (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p) (coreTwoIntervalState U l x t) := by
      rw [rightTransferMatrix_def]
      exact bipartite_iterStaircase_channel U (swapGate d * U * swapGate d) p
        (coreTwoIntervalState U l x t)
    rw [← hstep_b, ← hcore_id]
    ext ⟨d1, a1⟩ ⟨d2, a2⟩
    simp only [Matrix.submatrix_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply]
    rw [← eGap.sum_comp, Fintype.sum_prod_type]; simp_rw [harg]
    have hsub_ent : ∀ f c, ρ_inner (eTot ((a1, f), (c, d1))) (eTot ((a2, f), (c, d2))) =
        (ρ_inner.submatrix eTot eTot) ((a1, f), (c, d1)) ((a2, f), (c, d2)) := fun _ _ ↦ rfl
    simp_rw [hsub_ent, hρ_tot]
    simpa only [Matrix.partialTraceRight_apply] using partialTrace_block_sandwich Uboth X_AC
      (((d : ℝ) ^ (2 * p))⁻¹ • (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ))
      (((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ))
      d1 d2 a1 a2
  set Y := bipartiteMap (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p)
    (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p) (coreTwoIntervalState U l x t)
  have hW_full : (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull =
      (WLᴴ ⊗ₖ WRᴴ) * (reducedDensityMatrix U L l x t).submatrix eFull eFull * (WLᴴ ⊗ₖ WRᴴ)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv (W * _) _ eFull eFull eFull,
      ← Matrix.submatrix_mul_equiv W _ eFull eFull eFull, hctW,
      Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
      Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    simp [W_wire, Matrix.conjTranspose_kronecker]
  have htr_int : ∀ (a : ℕ), a = 0 ∨ a = l + x →
      let ea := Equiv.arrowCongr (intervalFinEquiv (L := L) a (by omega : l ≤ L))
        (Equiv.refl (Fin d × Fin d))
      (intervalReducedDensity U L a l t).submatrix ea ea =
        ((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix (CellConfig l d) (CellConfig l d) ℂ) := fun a ha ↦ by
    intro ea
    rw [intervalReducedDensity_of_le_two_mul hd hU L a l t (by omega)
      (by rcases ha with rfl | rfl <;> omega)]
    ext p1 q1; simp [Matrix.smul_apply, Matrix.one_apply, ea.injective.eq_iff]
  have htr_AL : Matrix.partialTraceLeft ((reducedDensityMatrix U L l x t).submatrix eFull eFull) =
      ((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix (WireConfig l d) (WireConfig l d) ℂ) := by
    have hsub : intervalCells L (l + x) l ⊆ disjointIntervalCells L l x := fun m hm ↦ by
      have hm' := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m).mp hm
      exact mem_disjointIntervalCells_iff.mpr (Or.inr ⟨hm'.1, by omega⟩)
    let eqRest : CellConfig l d ≃
        ({i : ↥(disjointIntervalCells L l x) // (i : Fin L) ∉ intervalCells L (l + x) l} →
          Fin d × Fin d) :=
      { toFun := fun σ₁ j ↦
          have hj : j.1.1.1 < l := by
            rcases mem_disjointIntervalCells_iff.mp j.1.2 with h1 | h2
            · exact h1
            · exact absurd ((mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega)
                j.1.1).mpr ⟨h2.1, by omega⟩) j.2
          eL σ₁ ⟨j.1.1, (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) j.1.1).mpr
            ⟨Nat.zero_le _, by omega⟩⟩
        invFun := fun ζ i ↦
          have hi := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) _).mp
            (intervalFinEquiv (L := L) 0 (by omega : l ≤ L) i).2
          ζ ⟨⟨(intervalFinEquiv (L := L) 0 (by omega : l ≤ L) i).1,
            mem_disjointIntervalCells_iff.mpr (Or.inl (by omega))⟩, fun h ↦ by
            have h2 := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) _).mp h
            dsimp at hi h2; omega⟩
        left_inv := fun σ₁ ↦ funext fun i ↦ by simp [eL, Equiv.arrowCongr_apply]
        right_inv := fun ζ ↦ funext fun j ↦ by
          have hj : j.1.1.1 < l := by
            rcases mem_disjointIntervalCells_iff.mp j.1.2 with h1 | h2
            · exact h1
            · exact absurd ((mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega)
                j.1.1).mpr ⟨h2.1, by omega⟩) j.2
          simp only [eL, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
          have hval : ((intervalFinEquiv (L := L) 0 (by omega : l ≤ L)
              ((intervalFinEquiv (L := L) 0 (by omega : l ≤ L)).symm
                ⟨j.1.1, (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) j.1.1).mpr
                  ⟨Nat.zero_le _, by omega⟩⟩)) : Fin L) = j.1.1 :=
            congrArg Subtype.val ((intervalFinEquiv (L := L) 0 (by omega : l ≤ L)).apply_symm_apply
              ⟨j.1.1, (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) j.1.1).mpr
                ⟨Nat.zero_le _, by omega⟩⟩)
          exact congrArg ζ (Subtype.ext (Subtype.ext hval)) }
    have hpt : Matrix.partialTraceLeft ((reducedDensityMatrix U L l x t).submatrix eCell eCell) =
        (intervalReducedDensity U L (l + x) l t).submatrix eR eR := by
      rw [reducedDensityMatrix_def, intervalReducedDensity_def,
        ← TauCeti.QuantumSpin.partialTrace_partialTrace hsub (Finset.subset_univ _)]
      ext σ₂ τ₂; simp only [Matrix.partialTraceLeft_apply, Matrix.submatrix_apply,
        TauCeti.QuantumSpin.partialTrace_apply]
      rw [← eqRest.sum_comp]; refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      have hcfg : ∀ τ : CellConfig l d,
          eCell (σ₁, τ) = (TauCeti.QuantumSpin.configurationEquiv hsub).symm (eR τ, eqRest σ₁) :=
        fun τ ↦ by
        apply eSplit.injective
        refine Prod.ext (funext fun m ↦ ?_) (funext fun m ↦ ?_)
        · have hm0 : (m : Fin L) ∉ intervalCells L (l + x) l := fun h ↦ by
            have h1 := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m.1).mp m.2
            have h2 := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m.1).mp h
            omega
          simp only [eCell, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
            Prod.map_apply, eSplit, disjointIntervalSplitEquiv_apply_fst]
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hsub (eR τ, eqRest σ₁)
            (i := ⟨m.1, mem_disjointIntervalCells_iff.mpr (Or.inl (by
              have := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m.1).mp m.2
              omega))⟩) hm0]; rfl
        · simp only [eCell, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
            Prod.map_apply, eSplit, disjointIntervalSplitEquiv_apply_snd]
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hsub (eR τ, eqRest σ₁)
            (i := ⟨m.1, hsub m.2⟩) m.2]
      rw [hcfg σ₂, hcfg τ₂]
    ext p₂ q₂
    have hcell_pt := congrArg
      (fun M ↦ M ((cellToWireEquiv l d).symm p₂) ((cellToWireEquiv l d).symm q₂))
      (hpt.trans (htr_int (l + x) (Or.inr rfl)))
    simp only [Matrix.partialTraceLeft_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, RCLike.real_smul_eq_coe_mul, Equiv.apply_eq_iff_eq, eFull,
      Equiv.trans_apply, eWireA, Equiv.prodCongr_apply, Prod.map_apply] at hcell_pt ⊢
    rw [← (cellToWireEquiv l d).symm.sum_comp] at hcell_pt; exact hcell_pt
  have htr_AR : Matrix.partialTraceRight ((reducedDensityMatrix U L l x t).submatrix eFull eFull) =
      ((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix (WireConfig l d) (WireConfig l d) ℂ) := by
    have hsub : intervalCells L 0 l ⊆ disjointIntervalCells L l x := fun m hm ↦ by
      have hm' := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m).mp hm
      exact mem_disjointIntervalCells_iff.mpr (Or.inl (by omega))
    let eqRest : CellConfig l d ≃
        ({i : ↥(disjointIntervalCells L l x) // (i : Fin L) ∉ intervalCells L 0 l} →
          Fin d × Fin d) :=
      { toFun := fun σ₂ j ↦
          have hj : l + x ≤ j.1.1.1 ∧ j.1.1.1 < 2 * l + x := by
            rcases mem_disjointIntervalCells_iff.mp j.1.2 with h1 | h2
            · exact absurd ((mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) j.1.1).mpr
                ⟨Nat.zero_le _, by omega⟩) j.2
            · exact h2
          eR σ₂ ⟨j.1.1, (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) j.1.1).mpr
            ⟨hj.1, by omega⟩⟩
        invFun := fun ζ i ↦
          have hi := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) _).mp
            (intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L) i).2
          ζ ⟨⟨(intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L) i).1,
            mem_disjointIntervalCells_iff.mpr (Or.inr (by omega))⟩, fun h ↦ by
            have h2 := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) _).mp h
            dsimp at hi h2; omega⟩
        left_inv := fun σ₂ ↦ funext fun i ↦ by simp [eR, Equiv.arrowCongr_apply]
        right_inv := fun ζ ↦ funext fun j ↦ by
          have hj : l + x ≤ j.1.1.1 ∧ j.1.1.1 < 2 * l + x := by
            rcases mem_disjointIntervalCells_iff.mp j.1.2 with h1 | h2
            · exact absurd ((mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) j.1.1).mpr
                ⟨Nat.zero_le _, by omega⟩) j.2
            · exact h2
          simp only [eR, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
          have hval : ((intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L)
              ((intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L)).symm
                ⟨j.1.1, (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) j.1.1).mpr
                  ⟨hj.1, by omega⟩⟩)) : Fin L) = j.1.1 :=
            congrArg Subtype.val
              ((intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L)).apply_symm_apply
                ⟨j.1.1, (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) j.1.1).mpr
                  ⟨hj.1, by omega⟩⟩)
          exact congrArg ζ (Subtype.ext (Subtype.ext hval)) }
    have hpt : Matrix.partialTraceRight ((reducedDensityMatrix U L l x t).submatrix eCell eCell) =
        (intervalReducedDensity U L 0 l t).submatrix eL eL := by
      rw [reducedDensityMatrix_def, intervalReducedDensity_def,
        ← TauCeti.QuantumSpin.partialTrace_partialTrace hsub (Finset.subset_univ _)]
      ext σ₁ τ₁; simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
        TauCeti.QuantumSpin.partialTrace_apply]
      rw [← eqRest.sum_comp]; refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
      have hcfg : ∀ τ : CellConfig l d,
          eCell (τ, σ₂) = (TauCeti.QuantumSpin.configurationEquiv hsub).symm (eL τ, eqRest σ₂) :=
        fun τ ↦ by
        apply eSplit.injective
        refine Prod.ext (funext fun m ↦ ?_) (funext fun m ↦ ?_)
        · simp only [eCell, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
            Prod.map_apply, eSplit, disjointIntervalSplitEquiv_apply_fst]
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hsub (eL τ, eqRest σ₂)
            (i := ⟨m.1, hsub m.2⟩) m.2]
        · have hm0 : (m : Fin L) ∉ intervalCells L 0 l := fun h ↦ by
            have h1 := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m.1).mp m.2
            have h2 := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m.1).mp h; omega
          simp only [eCell, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
            Prod.map_apply, eSplit, disjointIntervalSplitEquiv_apply_snd]
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hsub (eL τ, eqRest σ₂)
            (i := ⟨m.1, mem_disjointIntervalCells_iff.mpr (Or.inr (by
              have := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m.1).mp m.2
              omega))⟩) hm0]; rfl
      rw [hcfg σ₁, hcfg τ₁]
    ext p₁ q₁
    have hcell_pt := congrArg
      (fun M ↦ M ((cellToWireEquiv l d).symm p₁) ((cellToWireEquiv l d).symm q₁))
      (hpt.trans (htr_int 0 (Or.inl rfl)))
    simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, RCLike.real_smul_eq_coe_mul, Equiv.apply_eq_iff_eq, eFull,
      Equiv.trans_apply, eWireA, Equiv.prodCongr_apply, Prod.map_apply] at hcell_pt ⊢
    rw [← (cellToWireEquiv l d).symm.sum_comp] at hcell_pt; exact hcell_pt
  have h0 : Fin l → Fin d := fun _ ↦ ⟨0, by omega⟩
  have hd0 : ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    push_cast; exact inv_ne_zero (pow_ne_zero l (Nat.cast_ne_zero.mpr (by omega)))
  have hpow : (d : ℂ) ^ l * ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ) = ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [show 2 * l = l + l by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero l (Nat.cast_ne_zero.mpr (by omega))), one_mul]
  have h2l : ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ) =
      ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [show 2 * l = l + l by omega, pow_add, mul_inv]
  have hmarg_R : Matrix.partialTraceLeft Y = ((d : ℝ) ^ l)⁻¹ • 1 := by
    have hconj_AL : Matrix.partialTraceLeft
        ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull) =
        ((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix (WireConfig l d) (WireConfig l d) ℂ) := by
      rw [hW_full, partialTraceLeft_kronecker_conj_unitary
        (conjTranspose_mem_unitaryGroup hWL) WRᴴ, htr_AL, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.conjTranspose_conjTranspose,
        show WRᴴ * WR = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hWR]
    ext a b
    have hpt_eq := congrArg (fun M ↦ M (h0, a) (h0, b)) hconj_AL
    simp only [Matrix.partialTraceLeft_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul, Prod.mk.injEq, true_and] at hpt_eq
    have hlhs : (∑ x_1 : WireConfig l d,
          (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull (x_1, (h0, a))
            (x_1, (h0, b))) =
        ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * ∑ k : Fin l → Fin d, Y (k, a) (k, b) := by
      rw [Fintype.sum_prod_type]
      have hent : ∀ xL xR : Fin l → Fin d,
          (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull ((xL, xR), (h0, a))
            ((xL, xR), (h0, b)) =
          ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ) * Y (finRevConfigEquiv d l xL, a)
            (finRevConfigEquiv d l xL, b) := fun xL xR ↦ by
        have hm := congrArg
          (fun M ↦ M ((xR, h0), (finRevConfigEquiv d l xL, a))
            ((xR, h0), (finRevConfigEquiv d l xL, b))) hmain
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, mul_one, RCLike.real_smul_eq_coe_mul] at hm
        have he1 : ∀ r, e.symm ((xR, h0), (finRevConfigEquiv d l xL, r)) =
            eFull ((xL, xR), (h0, r)) := fun r ↦ by
          simp only [e, Equiv.symm_trans_apply, Equiv.symm_symm, strippedWireEquiv_symm_apply]
          congr 1; refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) rfl
          simp [finRevConfigEquiv_apply]
        rw [he1 a, he1 b] at hm; exact hm
      trans ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * ∑ xL : Fin l → Fin d,
          Y (finRevConfigEquiv d l xL, a) (finRevConfigEquiv d l xL, b)
      · calc (∑ xL : Fin l → Fin d, ∑ xR : Fin l → Fin d,
              (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull
                ((xL, xR), (h0, a)) ((xL, xR), (h0, b)))
            = ∑ xL : Fin l → Fin d, ∑ xR : Fin l → Fin d,
                ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ) *
                  Y (finRevConfigEquiv d l xL, a) (finRevConfigEquiv d l xL, b) :=
              Finset.sum_congr rfl fun xL _ ↦ Finset.sum_congr rfl fun xR _ ↦ hent xL xR
          _ = ∑ xL : Fin l → Fin d,
                ((d : ℂ) ^ l * ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ)) *
                  Y (finRevConfigEquiv d l xL, a) (finRevConfigEquiv d l xL, b) :=
              Finset.sum_congr rfl fun xL _ ↦ by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
                simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
          _ = ∑ xL : Fin l → Fin d,
                ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) *
                  Y (finRevConfigEquiv d l xL, a) (finRevConfigEquiv d l xL, b) :=
              Finset.sum_congr rfl fun xL _ ↦ congrArg (· * _) hpow
          _ = _ := (Finset.mul_sum _ _ _).symm
      · exact congrArg (((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * ·)
          ((finRevConfigEquiv d l).sum_comp fun k ↦ Y (k, a) (k, b))
    rw [hlhs] at hpt_eq
    have hpt_eq' : ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * ∑ k : Fin l → Fin d, Y (k, a) (k, b) =
        ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) *
          (((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * if a = b then 1 else 0) := by
      rw [← mul_assoc, ← h2l]; exact hpt_eq
    simpa [Matrix.partialTraceLeft_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul] using mul_left_cancel₀ hd0 hpt_eq'
  have hmarg_L : Matrix.partialTraceRight Y = ((d : ℝ) ^ l)⁻¹ • 1 := by
    have hconj_AR : Matrix.partialTraceRight
        ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull) =
        ((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix (WireConfig l d) (WireConfig l d) ℂ) := by
      rw [hW_full, partialTraceRight_kronecker_conj_unitary
        (conjTranspose_mem_unitaryGroup hWR) WLᴴ, htr_AR, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.conjTranspose_conjTranspose,
        show WLᴴ * WL = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hWL]
    ext a b
    have hpt_eq := congrArg
      (fun M ↦ M (finRevConfigEquiv d l a, h0) (finRevConfigEquiv d l b, h0)) hconj_AR
    simp only [Matrix.partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul, Prod.mk.injEq, and_true, Equiv.apply_eq_iff_eq] at hpt_eq
    have hlhs : (∑ x_2 : WireConfig l d,
          (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull
            ((finRevConfigEquiv d l a, h0), x_2) ((finRevConfigEquiv d l b, h0), x_2)) =
        ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * ∑ k : Fin l → Fin d, Y (a, k) (b, k) := by
      rw [Fintype.sum_prod_type]
      have hent : ∀ xL xR : Fin l → Fin d,
          (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull
            ((finRevConfigEquiv d l a, h0), (xL, xR))
            ((finRevConfigEquiv d l b, h0), (xL, xR)) =
          ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ) * Y (a, xR) (b, xR) := fun xL xR ↦ by
        have hm := congrArg (fun M ↦ M ((h0, xL), (a, xR)) ((h0, xL), (b, xR))) hmain
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, mul_one, RCLike.real_smul_eq_coe_mul] at hm
        have he1 : ∀ r, e.symm ((h0, xL), (r, xR)) =
            eFull ((finRevConfigEquiv d l r, h0), (xL, xR)) := fun r ↦ by
          simp [e, strippedWireEquiv_symm_apply]
        rw [he1 a, he1 b] at hm; exact hm
      calc (∑ xL : Fin l → Fin d, ∑ xR : Fin l → Fin d,
            (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix eFull eFull
              ((finRevConfigEquiv d l a, h0), (xL, xR))
              ((finRevConfigEquiv d l b, h0), (xL, xR)))
          = ∑ xL : Fin l → Fin d, ∑ xR : Fin l → Fin d,
              ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ) * Y (a, xR) (b, xR) :=
            Finset.sum_congr rfl fun xL _ ↦ Finset.sum_congr rfl fun xR _ ↦ hent xL xR
        _ = ((d : ℂ) ^ l * ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ)) *
              ∑ xR : Fin l → Fin d, Y (a, xR) (b, xR) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
            simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        _ = _ := congrArg (· * _) hpow
    rw [hlhs] at hpt_eq
    have hpt_eq' : ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * ∑ k : Fin l → Fin d, Y (a, k) (b, k) =
        ((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) *
          (((((d : ℝ) ^ l)⁻¹ : ℝ) : ℂ) * if a = b then 1 else 0) := by
      rw [← mul_assoc, ← h2l]; exact hpt_eq
    simpa [Matrix.partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul] using mul_left_cancel₀ hd0 hpt_eq'
  exact ⟨e, W, hW_u, hmain, hmarg_R, hmarg_L⟩

end Papers.arxiv_2408_16750
