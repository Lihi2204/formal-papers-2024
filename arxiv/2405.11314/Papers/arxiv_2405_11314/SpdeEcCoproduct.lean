module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11314.SpdeEcBoxes

/-!
# Explicit Formulae for the SPDE Extraction-Contraction Coproduct `Δ⁻`

Formalization of Section 5.3 (`\label{extraction_SPDE_1}` and `\label{extraction_SPDE_A}`) of
Y. Bruned and Y. Hou, *Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`),
under standard Lean axioms:

1. **Extraction-contraction coefficients**:
   `spdeEcCoeffTuple`, `spdeEcCoeffTupleAlt`, `spdeEcCoeffTuple_eq_spdeEcCoeffTupleAlt`,
   `spdeEcCoeffTuple_eq_pair_prod`, and `spdeEcCoeffTuple_comp_equiv`.
2. **SPDE extraction-contraction coproduct `Δ⁻`
   (`\eqref{explicit_formula_extraction_1_SPDE}`, `\eqref{explicit_formula_extraction_1_SPDE_2}`)**:
   `spdeEcBox`, `spdeEcBoxAlt`, `spdeEcBox_eq_spdeEcBoxAlt`, `spdeEcBox_term_ofTuple`,
   duality (`tensorPair_spdeEcBox`, `tensorPair_spdeEcBoxAlt`), stabilization
   (`spdeEcTensorPair_spdeEcBox_stabilize`), span uniqueness (`spdeEcSpanSet`,
   `spdeEcTensorPair_eq_zero_of_forall`, `spdeEcBox_eq_of_tensorPair_eq`,
   `spdeEcBoxAlt_eq_of_tensorPair_eq`), and `spdeEcBox_witness`.
-/

public section

namespace Papers.arxiv_2405_11314.Spde

open MvPolynomial
open scoped TensorProduct

/-! ### 1. SPDE Extraction-Contraction Coproduct `Δ⁻`, Duality, and Span Uniqueness -/

section ExtractionContraction

private lemma orderedDecompositions_congr {σ : Type*} (d₁ d₂ : DecidableEq σ) (n : ℕ)
    (β : σ →₀ ℕ) :
    @Finsupp.orderedDecompositions σ d₁ n β = @Finsupp.orderedDecompositions σ d₂ n β := by
  ext; simp only [Finsupp.mem_orderedDecompositions]

/-- Extraction-contraction coefficient `E(\tilde{\prod} z^{\beta_i}, z^\alpha, z^\beta)` from
Proposition `\label{extraction_SPDE_1}` (`\eqref{explicit_formula_extraction_1_SPDE}`). -/
noncomputable def spdeEcCoeffTuple (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d n : ℕ}
    (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d) (β : SpdePopulated L d) : 𝕜 :=
  (by
    classical
    exact ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
      ((MvPolynomial.degreeFactorialProd (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) *
        (spdeSym β.1 : 𝕜) /
        ((spdeTreeSym (spdeTreeOfTuple g) : 𝕜) *
          (spdeSym (spdeBaseTupleMultiIndex (L := L) w) : 𝕜))) *
        ∏ i : Fin n,
          spdePair (spdeWordOp L 𝕜 (w i) (monomial (g i).1 (1 : 𝕜)))
            (monomial (hatβ i) (1 : 𝕜)) / (spdeSym (hatβ i) : 𝕜))

/-- Definitional expansion of `spdeEcCoeffTuple`. -/
theorem spdeEcCoeffTuple_def (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d n : ℕ}
    (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d) (β : SpdePopulated L d) :
    spdeEcCoeffTuple L 𝕜 g w β = (by
      classical
      exact ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
        ((MvPolynomial.degreeFactorialProd (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) *
          (spdeSym β.1 : 𝕜) /
          ((spdeTreeSym (spdeTreeOfTuple g) : 𝕜) *
            (spdeSym (spdeBaseTupleMultiIndex (L := L) w) : 𝕜))) *
          ∏ i : Fin n,
            spdePair (spdeWordOp L 𝕜 (w i) (monomial (g i).1 (1 : 𝕜)))
              (monomial (hatβ i) (1 : 𝕜)) / (spdeSym (hatβ i) : 𝕜)) := by rfl

/-- Adjoint extraction-contraction coefficient from Theorem `\label{extraction_SPDE_A}`
(`\eqref{explicit_formula_extraction_1_SPDE_2}`). -/
noncomputable def spdeEcCoeffTupleAlt (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d n : ℕ}
    (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d) (β : SpdePopulated L d) : 𝕜 :=
  (by
    classical
    exact ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
      ((MvPolynomial.degreeFactorialProd (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) /
        ((spdeSym (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) *
          (spdeTreeExtSym (spdeTreeOfTuple g) : 𝕜))) *
        ∏ i : Fin n,
          spdePair (monomial (g i).1 (1 : 𝕜))
            (spdeWordOpAdj L 𝕜 (w i) (monomial (hatβ i) (1 : 𝕜))) / (spdeSym (g i).1 : 𝕜))

/-- Definitional expansion of `spdeEcCoeffTupleAlt`. -/
theorem spdeEcCoeffTupleAlt_def (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d n : ℕ}
    (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d) (β : SpdePopulated L d) :
    spdeEcCoeffTupleAlt L 𝕜 g w β = (by
      classical
      exact ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
        ((MvPolynomial.degreeFactorialProd (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) /
          ((spdeSym (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) *
            (spdeTreeExtSym (spdeTreeOfTuple g) : 𝕜))) *
          ∏ i : Fin n,
            spdePair (monomial (g i).1 (1 : 𝕜))
              (spdeWordOpAdj L 𝕜 (w i) (monomial (hatβ i) (1 : 𝕜))) /
              (spdeSym (g i).1 : 𝕜)) := by rfl

/-- Equality of `spdeEcCoeffTuple` and `spdeEcCoeffTupleAlt`
(Theorem `\label{extraction_SPDE_A}`). -/
theorem spdeEcCoeffTuple_eq_spdeEcCoeffTupleAlt {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L]
    {d n : ℕ} (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d)
    (β : SpdePopulated L d) :
    spdeEcCoeffTuple L 𝕜 g w β = spdeEcCoeffTupleAlt L 𝕜 g w β := by
  classical
  rw [spdeEcCoeffTuple_def, spdeEcCoeffTupleAlt_def]
  refine Finset.sum_congr (orderedDecompositions_congr _ _ n β.1) fun hatβ hhatβ ↦ ?_
  have hsym_f : (spdeTreeSym (spdeTreeOfTuple g) : 𝕜) =
      (spdeTreeExtSym (spdeTreeOfTuple g) : 𝕜) * ∏ i : Fin n, (spdeSym (g i).1 : 𝕜) := by
    rw [spdeTreeSym_def, spdeTreeSum_ofTuple, spdeSym_sum, Nat.cast_mul, Nat.cast_prod]
  have hne_hat : (∏ i : Fin n, (spdeSym (hatβ i) : 𝕜)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
  simp_rw [Finset.prod_div_distrib, spdePair_spdeWordOp_eq]
  rw [← Finsupp.mem_orderedDecompositions.mp hhatβ, spdeSym_sum, Nat.cast_prod, hsym_f]
  simp only [div_eq_mul_inv, mul_inv]
  calc _ = ((∏ i : Fin n, (spdeSym (hatβ i) : 𝕜)) *
        (∏ i : Fin n, (spdeSym (hatβ i) : 𝕜))⁻¹) *
      ((MvPolynomial.degreeFactorialProd (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) *
        ((spdeSym (spdeBaseTupleMultiIndex (L := L) w) : 𝕜)⁻¹ *
          (spdeTreeExtSym (spdeTreeOfTuple g) : 𝕜)⁻¹) *
        ((∏ i : Fin n, spdePair (monomial (g i).1 (1 : 𝕜))
            (spdeWordOpAdj L 𝕜 (w i) (monomial (hatβ i) (1 : 𝕜)))) *
          (∏ i : Fin n, (spdeSym (g i).1 : 𝕜))⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hne_hat, one_mul]

/-- Inner-product evaluation of `spdeEcCoeffTuple` over any characteristic-zero field `𝕜`. -/
theorem spdeEcCoeffTuple_eq_pair_prod {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L] {d n : ℕ}
    (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d) (β : SpdePopulated L d) :
    spdeEcCoeffTuple L 𝕜 g w β =
      ((MvPolynomial.degreeFactorialProd (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) /
        ((spdeTreeSym (spdeTreeOfTuple g) : 𝕜) *
          (spdeSym (spdeBaseTupleMultiIndex (L := L) w) : 𝕜))) *
        spdePair (∏ i : Fin n, spdeWordOp L 𝕜 (w i) (monomial (g i).1 (1 : 𝕜)))
          (monomial β.1 1) := by
  classical
  rw [spdeEcCoeffTuple_def, spdePair_prod_monomial_one, Finset.mul_sum]
  refine Finset.sum_congr (orderedDecompositions_congr _ _ n β.1) fun hatβ hhatβ ↦ ?_
  have hne_hat : (∏ i : Fin n, (spdeSym (hatβ i) : 𝕜)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
  rw [Finset.prod_div_distrib, ← Finsupp.mem_orderedDecompositions.mp hhatβ, spdeSym_sum,
    Nat.cast_prod]
  simp only [div_eq_mul_inv, mul_inv]
  calc _ = ((∏ i : Fin n, (spdeSym (hatβ i) : 𝕜)) *
        (∏ i : Fin n, (spdeSym (hatβ i) : 𝕜))⁻¹) *
      ((MvPolynomial.degreeFactorialProd (spdeBaseTupleMultiIndex (L := L) w) : 𝕜) *
        ((spdeTreeSym (spdeTreeOfTuple g) : 𝕜)⁻¹ *
          (spdeSym (spdeBaseTupleMultiIndex (L := L) w) : 𝕜)⁻¹) *
        ∏ i : Fin n, spdePair (spdeWordOp L 𝕜 (w i) (monomial (g i).1 (1 : 𝕜)))
          (monomial (hatβ i) (1 : 𝕜))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hne_hat, one_mul]

/-- Permutation invariance of `spdeEcCoeffTuple` under permuting both `g` and `w`. -/
theorem spdeEcCoeffTuple_comp_equiv {L 𝕜 : Type*} [Field 𝕜] [Zero L] {d n : ℕ}
    (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d) (σ : Equiv.Perm (Fin n))
    (β : SpdePopulated L d) :
    spdeEcCoeffTuple L 𝕜 (g ∘ σ) (w ∘ σ) β = spdeEcCoeffTuple L 𝕜 g w β := by
  classical
  rw [spdeEcCoeffTuple_def, spdeEcCoeffTuple_def, orderedDecompositions_congr _ _ n β.1]
  refine Finset.sum_nbij (fun hatβ ↦ hatβ ∘ σ.symm)
    (fun hatβ hhatβ ↦ Finsupp.mem_orderedDecompositions.mpr
      (by rw [← Finsupp.mem_orderedDecompositions.mp hhatβ]; exact Equiv.sum_comp σ.symm hatβ))
    (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ i))
    (fun hatβ hhatβ ↦ ⟨hatβ ∘ σ, Finsupp.mem_orderedDecompositions.mpr
      (by rw [← Finsupp.mem_orderedDecompositions.mp hhatβ]; exact Equiv.sum_comp σ hatβ),
      funext fun i ↦ by simp⟩) fun hatβ _ ↦ ?_
  rw [spdeBaseTupleMultiIndex_comp_equiv,
    ((spdeTreeOfTuple_eq_ofTuple_iff_exists_perm g (g ∘ σ)).mpr ⟨σ, rfl⟩).symm,
    (Equiv.prod_comp σ fun i ↦ spdePair (spdeWordOp L 𝕜 (w i) (monomial (g i).1 (1 : 𝕜)))
      (monomial ((hatβ ∘ σ.symm) i) (1 : 𝕜)) / (spdeSym ((hatβ ∘ σ.symm) i) : 𝕜)).symm]
  simp

/-- Finite `S_W`-truncation of the SPDE extraction-contraction coproduct `Δ⁻ z^\beta`
(Proposition `\label{extraction_SPDE_1}`, `\eqref{explicit_formula_extraction_1_SPDE}`). -/
noncomputable def spdeEcBox (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d : ℕ}
    (β : SpdePopulated L d) (S_W : Finset (CanonWord d)) :
    MvPolynomial (SpdePopulated L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  ∑ f ∈ spdeEcForestsOfNorm β.1 S_W, ∑ w ∈ spdeEcPopTuplesOfNorm (spdeTreeLength f) S_W,
    spdeEcCoeffTuple L 𝕜 (spdeTreeRepTuple f) w β •
      (spdeTreeBasis f ⊗ₜ[𝕜] monomial (spdeBaseTupleMultiIndex (L := L) w) 1)

/-- Definitional expansion of `spdeEcBox`. -/
theorem spdeEcBox_def (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d : ℕ} (β : SpdePopulated L d)
    (S_W : Finset (CanonWord d)) :
    spdeEcBox L 𝕜 β S_W =
      ∑ f ∈ spdeEcForestsOfNorm β.1 S_W, ∑ w ∈ spdeEcPopTuplesOfNorm (spdeTreeLength f) S_W,
        spdeEcCoeffTuple L 𝕜 (spdeTreeRepTuple f) w β •
          (spdeTreeBasis f ⊗ₜ[𝕜] monomial (spdeBaseTupleMultiIndex (L := L) w) 1) := by rfl

/-- Finite `S_W`-truncation of the adjoint SPDE extraction-contraction coproduct `Δ⁻ z^\beta`
(Theorem `\label{extraction_SPDE_A}`, `\eqref{explicit_formula_extraction_1_SPDE_2}`). -/
noncomputable def spdeEcBoxAlt (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d : ℕ}
    (β : SpdePopulated L d) (S_W : Finset (CanonWord d)) :
    MvPolynomial (SpdePopulated L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  ∑ f ∈ spdeEcForestsOfNorm β.1 S_W, ∑ w ∈ spdeEcPopTuplesOfNorm (spdeTreeLength f) S_W,
    spdeEcCoeffTupleAlt L 𝕜 (spdeTreeRepTuple f) w β •
      (spdeTreeBasis f ⊗ₜ[𝕜] monomial (spdeBaseTupleMultiIndex (L := L) w) 1)

/-- Definitional expansion of `spdeEcBoxAlt`. -/
theorem spdeEcBoxAlt_def (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d : ℕ} (β : SpdePopulated L d)
    (S_W : Finset (CanonWord d)) :
    spdeEcBoxAlt L 𝕜 β S_W =
      ∑ f ∈ spdeEcForestsOfNorm β.1 S_W, ∑ w ∈ spdeEcPopTuplesOfNorm (spdeTreeLength f) S_W,
        spdeEcCoeffTupleAlt L 𝕜 (spdeTreeRepTuple f) w β •
          (spdeTreeBasis f ⊗ₜ[𝕜] monomial (spdeBaseTupleMultiIndex (L := L) w) 1) := by rfl

/-- Equality of `spdeEcBox` and `spdeEcBoxAlt` (Theorem `\label{extraction_SPDE_A}`). -/
theorem spdeEcBox_eq_spdeEcBoxAlt {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L] {d : ℕ}
    (β : SpdePopulated L d) (S_W : Finset (CanonWord d)) :
    spdeEcBox L 𝕜 β S_W = spdeEcBoxAlt L 𝕜 β S_W := by
  rw [spdeEcBox_def, spdeEcBoxAlt_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [spdeEcCoeffTuple_eq_spdeEcCoeffTupleAlt]

/-- Independence of the `spdeEcBox` forest summand from the tuple representative `g`. -/
theorem spdeEcBox_term_ofTuple {L 𝕜 : Type*} [Field 𝕜] [Zero L] {d n : ℕ}
    {f : SpdePopulated L d →₀ ℕ} (g : Fin n → SpdePopulated L d) (hg : spdeTreeOfTuple g = f)
    (β : SpdePopulated L d) (S_W : Finset (CanonWord d)) :
    (∑ w ∈ spdeEcPopTuplesOfNorm (spdeTreeLength f) S_W,
      spdeEcCoeffTuple L 𝕜 (spdeTreeRepTuple f) w β •
        ((spdeTreeBasis f : MvPolynomial (SpdePopulated L d) 𝕜) ⊗ₜ[𝕜]
          monomial (spdeBaseTupleMultiIndex (L := L) w) (1 : 𝕜))) =
    ∑ w ∈ spdeEcPopTuplesOfNorm n S_W,
      spdeEcCoeffTuple L 𝕜 g w β •
        ((spdeTreeBasis f : MvPolynomial (SpdePopulated L d) 𝕜) ⊗ₜ[𝕜]
          monomial (spdeBaseTupleMultiIndex (L := L) w) (1 : 𝕜)) := by
  have hn : spdeTreeLength f = n := by rw [← hg, spdeTreeLength_ofTuple]
  let g' : Fin n → SpdePopulated L d := spdeTreeRepTuple f ∘ Fin.cast hn.symm
  let F : ∀ m, (Fin m → SpdePopulated L d) →
      MvPolynomial (SpdePopulated L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
    fun m g₀ ↦ ∑ w ∈ spdeEcPopTuplesOfNorm m S_W,
      spdeEcCoeffTuple L 𝕜 g₀ w β •
        ((spdeTreeBasis f : MvPolynomial (SpdePopulated L d) 𝕜) ⊗ₜ[𝕜]
          monomial (spdeBaseTupleMultiIndex (L := L) w) (1 : 𝕜))
  have hcast : ∀ m (h : m = n) (g₀ : Fin m → SpdePopulated L d),
      F m g₀ = F n (g₀ ∘ Fin.cast h.symm) := by
    rintro m rfl _; rfl
  obtain ⟨σ, hσ⟩ := (spdeTreeOfTuple_eq_ofTuple_iff_exists_perm g' g).mp
    (by dsimp only [g']; rw [spdeTreeOfTuple_comp_cast hn, spdeTreeOfTuple_repTuple, hg])
  change F (spdeTreeLength f) (spdeTreeRepTuple f) = F n g
  rw [hcast (spdeTreeLength f) hn (spdeTreeRepTuple f), ← hσ]
  exact Finset.sum_nbij (fun w ↦ w ∘ σ)
    (fun w hw ↦ (mem_spdeEcPopTuplesOfNorm_iff_isSpdeBaseZero (L := L)).mpr
      ⟨fun i ↦ ((mem_spdeEcPopTuplesOfNorm_iff.mp hw).1 (σ i)), by
        rw [spdeBaseTupleMultiIndex_comp_equiv]
        exact (mem_spdeEcPopTuplesOfNorm_iff_isSpdeBaseZero.mp hw).2⟩)
    (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ.symm i))
    (fun w hw ↦ ⟨w ∘ σ.symm, (mem_spdeEcPopTuplesOfNorm_iff_isSpdeBaseZero (L := L)).mpr
      ⟨fun i ↦ ((mem_spdeEcPopTuplesOfNorm_iff.mp hw).1 (σ.symm i)), by
        rw [spdeBaseTupleMultiIndex_comp_equiv]
        exact (mem_spdeEcPopTuplesOfNorm_iff_isSpdeBaseZero.mp hw).2⟩,
      funext fun i ↦ by simp⟩) fun w _ ↦ by
    rw [spdeEcCoeffTuple_comp_equiv, spdeBaseTupleMultiIndex_comp_equiv]

private lemma mem_filter_any {α : Type*} {s : Finset α} {p : α → Prop}
    {d₁ : DecidablePred p} {x : α} (hx : x ∈ @Finset.filter α p d₁ s) : x ∈ s ∧ p x :=
  (@Finset.mem_filter α p d₁ s x).mp hx

/-- Exact duality between `⋆_1` and `spdeEcBox` (Proposition `\label{extraction_SPDE_1}`). -/
theorem tensorPair_spdeEcBox {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L] {d : ℕ}
    {f : SpdePopulated L d →₀ ℕ} (_hf : f ≠ 0) {α : SpdeBaseZero L d}
    (hn : spdeNorm α.1 = spdeTreeLength f) {S_W : Finset (CanonWord d)}
    (hα : ∀ x ∈ α.1.support, x.2 ∈ S_W) (β : SpdePopulated L d) :
    spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1) (spdeEcBox L 𝕜 β S_W) =
      spdePair (spdeStarOne f (monomial α.1 1)) (monomial β.1 1) := by
  classical
  rw [spdeEcBox_def, map_sum]; simp only [map_sum, map_smul, smul_eq_mul, spdeEcTensorPair_tmul,
    spdeTreePair_spdeTreeBasis, spdePair_monomial, mul_one]
  by_cases hfmem : f ∈ spdeEcForestsOfNorm β.1 S_W
  · rw [Finset.sum_eq_single f (fun f' _ hf' ↦ Finset.sum_eq_zero fun w _ ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hf'), zero_mul, mul_zero])
      (fun hnot ↦ absurd hfmem hnot), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      spdePair_spdeStarOne_monomial f α β.1 hn hα]
    have hfilt_eq : (spdeEcPopTuplesOfNorm (spdeTreeLength f) S_W).filter
          (fun w ↦ spdeBaseTupleMultiIndex (L := L) w = α.1) =
        (Fintype.piFinset fun _ : Fin (spdeTreeLength f) ↦ S_W).filter
          (fun w ↦ spdeBaseTupleMultiIndex (L := L) w = α.1) := by
      ext w
      rw [Finset.mem_filter, Finset.mem_filter,
        mem_spdeEcPopTuplesOfNorm_iff_isSpdeBaseZero (L := L), Fintype.mem_piFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.symm ▸ α.2⟩, h2⟩⟩
    rw [← hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : spdeBaseTupleMultiIndex (L := L) w = α.1
    · have h1 : (spdeTreeSym f : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeTreeSym_ne_zero f)
      have h2 : (spdeSym α.1 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeSym_ne_zero α.1)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw.symm h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hw h), spdeEcCoeffTuple_eq_pair_prod,
        spdeTreeOfTuple_repTuple, hw, spdePair_prod_monomial_one,
        orderedDecompositions_congr _ inferInstance (spdeTreeLength f) β.1]
      simp only [div_eq_mul_inv, mul_inv]
      calc _ = ((spdeTreeSym f : 𝕜) * (spdeTreeSym f : 𝕜)⁻¹) *
            ((spdeSym α.1 : 𝕜) * (spdeSym α.1 : 𝕜)⁻¹) *
            ((MvPolynomial.degreeFactorialProd α.1 : 𝕜) *
              ∑ hatβ ∈ Finsupp.orderedDecompositions (spdeTreeLength f) β.1,
                ∏ i : Fin (spdeTreeLength f),
                  spdePair (spdeWordOp L 𝕜 (w i) (monomial (spdeTreeRepTuple f i).1 (1 : 𝕜)))
                    (monomial (hatβ i) (1 : 𝕜))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hw),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hw), mul_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun f' hf' ↦ Finset.sum_eq_zero fun w _ ↦ by
      rw [ite_eq_right_iff.mpr (fun heq : f = f' ↦ absurd (heq ▸ hf') hfmem), zero_mul, mul_zero],
      spdePair_spdeStarOne_monomial f α β.1 hn hα]
    symm; refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hpi := Fintype.mem_piFinset.mp (mem_filter_any hw).1
    rw [← spdePair_prod_monomial_one,
      spdePair_prod_spdeWordOp_eq_zero_of_notMem_forests (spdeTreeRepTuple f) w β.2.ne_zero
        hpi (by rw [spdeTreeOfTuple_repTuple]; exact hfmem), mul_zero]

/-- Exact duality between `⋆_1` and `spdeEcBoxAlt` (Theorem `\label{extraction_SPDE_A}`). -/
theorem tensorPair_spdeEcBoxAlt {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L] {d : ℕ}
    {f : SpdePopulated L d →₀ ℕ} (hf : f ≠ 0) {α : SpdeBaseZero L d}
    (hn : spdeNorm α.1 = spdeTreeLength f) {S_W : Finset (CanonWord d)}
    (hα : ∀ x ∈ α.1.support, x.2 ∈ S_W) (β : SpdePopulated L d) :
    spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1) (spdeEcBoxAlt L 𝕜 β S_W) =
      spdePair (spdeStarOne f (monomial α.1 1)) (monomial β.1 1) := by
  rw [← spdeEcBox_eq_spdeEcBoxAlt]; exact tensorPair_spdeEcBox hf hn hα β

/-- Stabilization of `spdeEcTensorPair` against `spdeEcBox` under enlarging `S_W`. -/
theorem spdeEcTensorPair_spdeEcBox_stabilize {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L]
    {d : ℕ} {f : SpdePopulated L d →₀ ℕ} (hf : f ≠ 0) {α : SpdeBaseZero L d}
    (hn : spdeNorm α.1 = spdeTreeLength f) {S_W S_W' : Finset (CanonWord d)}
    (hsub : S_W ⊆ S_W') (hα : ∀ x ∈ α.1.support, x.2 ∈ S_W) (β : SpdePopulated L d) :
    spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1) (spdeEcBox L 𝕜 β S_W) =
      spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1) (spdeEcBox L 𝕜 β S_W') := by
  rw [tensorPair_spdeEcBox hf hn hα,
    tensorPair_spdeEcBox hf hn (fun x hx ↦ hsub (hα x hx))]

/-- Generating set of test tensors `z̃^f ⊗ z^α` supported in `S_W` with `f ≠ 0` and
`|α| = |f|`. -/
def spdeEcSpanSet (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d : ℕ}
    (S_W : Finset (CanonWord d)) :
    Set (MvPolynomial (SpdePopulated L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜) :=
  {t | ∃ (f : SpdePopulated L d →₀ ℕ) (α : SpdeBaseZero L d),
    f ≠ 0 ∧ spdeNorm α.1 = spdeTreeLength f ∧ (∀ x ∈ α.1.support, x.2 ∈ S_W) ∧
    t = spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1}

/-- Definitional expansion of `spdeEcSpanSet`. -/
theorem spdeEcSpanSet_def (L 𝕜 : Type*) [Field 𝕜] [Zero L] {d : ℕ}
    (S_W : Finset (CanonWord d)) :
    spdeEcSpanSet L 𝕜 S_W =
      {t | ∃ (f : SpdePopulated L d →₀ ℕ) (α : SpdeBaseZero L d),
        f ≠ 0 ∧ spdeNorm α.1 = spdeTreeLength f ∧ (∀ x ∈ α.1.support, x.2 ∈ S_W) ∧
        t = spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1} := by rfl

/-- `spdeEcBox L 𝕜 β S_W` lies in `Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W)`. -/
theorem spdeEcBox_mem_span {L 𝕜 : Type*} [Field 𝕜] [Zero L] {d : ℕ}
    (β : SpdePopulated L d) (S_W : Finset (CanonWord d)) :
    spdeEcBox L 𝕜 β S_W ∈ Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W) := by
  rw [spdeEcBox_def]
  refine Submodule.sum_mem _ fun f hf ↦ Submodule.sum_mem _ fun w hw ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hf0 : f ≠ 0 := ((mem_spdeEcForestsOfNorm_iff β.1 S_W f).mp hf).1
  obtain ⟨hwS, hwB⟩ := (mem_spdeEcPopTuplesOfNorm_iff_isSpdeBaseZero (L := L)).mp hw
  refine ⟨f, ⟨spdeBaseTupleMultiIndex (L := L) w, hwB⟩, hf0,
    spdeNorm_spdeBaseTupleMultiIndex w, fun x hx ↦ ?_, rfl⟩
  obtain ⟨i, rfl⟩ := (mem_support_spdeBaseTupleMultiIndex_iff w x).mp hx
  exact hwS i

/-- `spdeEcBoxAlt L 𝕜 β S_W` lies in `Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W)`. -/
theorem spdeEcBoxAlt_mem_span {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L] {d : ℕ}
    (β : SpdePopulated L d) (S_W : Finset (CanonWord d)) :
    spdeEcBoxAlt L 𝕜 β S_W ∈ Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W) := by
  rw [← spdeEcBox_eq_spdeEcBoxAlt]; exact spdeEcBox_mem_span β S_W

/-- Nondegeneracy of `spdeEcTensorPair` on `Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W)`. -/
theorem spdeEcTensorPair_eq_zero_of_forall {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L]
    {d : ℕ} {S_W : Finset (CanonWord d)}
    {X : MvPolynomial (SpdePopulated L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜}
    (hX : X ∈ Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W))
    (hzero : ∀ (f : SpdePopulated L d →₀ ℕ) (α : SpdeBaseZero L d),
      f ≠ 0 → spdeNorm α.1 = spdeTreeLength f → (∀ x ∈ α.1.support, x.2 ∈ S_W) →
      spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1) X = 0) :
    X = 0 := by
  classical
  obtain ⟨c, hc_supp, rfl⟩ := Submodule.mem_span_set.mp hX
  suffices h0 : ∀ t ∈ c.support, c t = 0 by
    rw [Finsupp.sum, Finset.sum_eq_zero fun t ht ↦ by rw [h0 t ht, zero_smul]]
  intro t₀ ht₀
  obtain ⟨f₀, α₀, hf₀, hn₀, hα₀, rfl⟩ := hc_supp ht₀
  have heval := hzero f₀ α₀ hf₀ hn₀ hα₀
  rw [Finsupp.sum, map_sum] at heval
  have hdiag : ∀ t ∈ c.support,
      spdeEcTensorPair (spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial α₀.1 1) (c t • t) =
        if t = spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial α₀.1 1 then
          c t * ((spdeTreeSym f₀ : 𝕜) * (spdeSym α₀.1 : 𝕜))
        else 0 := by
    intro t ht
    obtain ⟨f, α, _, _, _, rfl⟩ := hc_supp ht
    rw [map_smul, smul_eq_mul, spdeEcTensorPair_tmul, spdeTreePair_spdeTreeBasis,
      spdePair_monomial, mul_one, mul_one]
    by_cases heq : f₀ = f ∧ α₀.1 = α.1
    · rcases heq with ⟨rfl, hαeq⟩
      have hαeq' : α₀ = α := Subtype.ext hαeq
      subst hαeq'
      simp
    · have hne_t : spdeTreeBasis f ⊗ₜ[𝕜] (monomial α.1 (1 : 𝕜)) ≠
          spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial α₀.1 1 := fun h ↦ by
        have hp := congrArg
          (spdeEcTensorPair (spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial α₀.1 1)) h
        rw [spdeEcTensorPair_tmul, spdeEcTensorPair_tmul, spdeTreePair_spdeTreeBasis,
          spdePair_monomial, spdeTreePair_spdeTreeBasis, spdePair_monomial, mul_one, mul_one,
          ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')] at hp
        by_cases hf' : f₀ = f
        · have hα' : α₀.1 ≠ α.1 := fun ha ↦ heq ⟨hf', ha⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα'), mul_zero] at hp
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (spdeTreeSym_ne_zero _))
            (Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)) hp.symm
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf'), zero_mul] at hp
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (spdeTreeSym_ne_zero _))
            (Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)) hp.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_t)]
      rcases not_and_or.mp heq with hf' | hα'
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf'), zero_mul, mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα'), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd ht₀ h)]
    at heval
  exact (mul_eq_zero.mp heval).resolve_right (mul_ne_zero
    (Nat.cast_ne_zero.mpr (spdeTreeSym_ne_zero f₀))
    (Nat.cast_ne_zero.mpr (spdeSym_ne_zero α₀.1)))

/-- Uniqueness of `spdeEcBox L 𝕜 β S_W` in `Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W)`
characterized by exact duality with `spdeStarOne`. -/
theorem spdeEcBox_eq_of_tensorPair_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L] {d : ℕ}
    (β : SpdePopulated L d) {S_W : Finset (CanonWord d)}
    {X : MvPolynomial (SpdePopulated L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜}
    (hX : X ∈ Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W))
    (hpair : ∀ (f : SpdePopulated L d →₀ ℕ) (α : SpdeBaseZero L d),
      f ≠ 0 → spdeNorm α.1 = spdeTreeLength f → (∀ x ∈ α.1.support, x.2 ∈ S_W) →
      spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1) X =
        spdePair (spdeStarOne f (monomial α.1 1)) (monomial β.1 1)) :
    X = spdeEcBox L 𝕜 β S_W := by
  refine sub_eq_zero.mp (spdeEcTensorPair_eq_zero_of_forall
    (Submodule.sub_mem (Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W)) hX (spdeEcBox_mem_span β S_W))
    fun f α hf hn hα ↦ ?_)
  rw [map_sub, hpair f α hf hn hα, tensorPair_spdeEcBox hf hn hα β, sub_self]

/-- Uniqueness of `spdeEcBoxAlt L 𝕜 β S_W` in `Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W)`. -/
theorem spdeEcBoxAlt_eq_of_tensorPair_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Zero L] {d : ℕ}
    (β : SpdePopulated L d) {S_W : Finset (CanonWord d)}
    {X : MvPolynomial (SpdePopulated L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜}
    (hX : X ∈ Submodule.span 𝕜 (spdeEcSpanSet L 𝕜 S_W))
    (hpair : ∀ (f : SpdePopulated L d →₀ ℕ) (α : SpdeBaseZero L d),
      f ≠ 0 → spdeNorm α.1 = spdeTreeLength f → (∀ x ∈ α.1.support, x.2 ∈ S_W) →
      spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 1) X =
        spdePair (spdeStarOne f (monomial α.1 1)) (monomial β.1 1)) :
    X = spdeEcBoxAlt L 𝕜 β S_W :=
  (spdeEcBox_eq_of_tensorPair_eq β hX hpair).trans (spdeEcBox_eq_spdeEcBoxAlt β S_W)

/-- Concrete non-trivial witness for `spdeEcBox`, `spdeEcBoxAlt`, and `tensorPair_spdeEcBox`. -/
theorem spdeEcBox_witness {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let w₀ : CanonWord 0 := (0, 0)
    let z0 : (Unit × CanonWord 0) →₀ ℕ := Finsupp.single ((), w₀) 1
    let z0p : SpdePopulated Unit 0 := ⟨z0, isSpdePopulated_single_b () 0⟩
    let α₀ : SpdeBaseZero Unit 0 := ⟨z0, isSpdeBaseZero_single_b 0⟩
    let f₀ : SpdePopulated Unit 0 →₀ ℕ := Finsupp.single z0p 1
    let S_W : Finset (CanonWord 0) := {w₀}
    spdeEcBox Unit 𝕜 z0p S_W = spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial z0 1 ∧
      spdeEcBox Unit 𝕜 z0p S_W = spdeEcBoxAlt Unit 𝕜 z0p S_W ∧
      spdeEcTensorPair (spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial α₀.1 1) (spdeEcBox Unit 𝕜 z0p S_W) = 1 ∧
      spdeEcTensorPair (spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial α₀.1 1) (spdeEcBox Unit 𝕜 z0p S_W) ≠
        0 := by
  classical
  intro w₀ z0 z0p α₀ f₀ S_W
  have hf₀ : f₀ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hn₀ : spdeNorm α₀.1 = spdeTreeLength f₀ := by simp [α₀, z0, f₀]
  have hα₀ : ∀ x ∈ α₀.1.support, x.2 ∈ S_W := fun x hx ↦ by
    rw [show α₀.1 = z0 from rfl, Finsupp.support_single _ one_ne_zero] at hx
    rw [Finset.mem_singleton.mp hx]; exact Finset.mem_singleton_self w₀
  have hstar0 :
      spdePair (spdeStarOne f₀ (monomial α₀.1 (1 : 𝕜))) (monomial z0p.1 1) = 1 := by
    rw [spdeStarOne_ofTuple ![z0p] (by simp [spdeTreeOfTuple_def, f₀])]
    have hvars : ∀ x ∈ (monomial α₀.1 (1 : 𝕜)).vars, x.1 = () → x.2 ∈ S_W := fun x hx _ ↦ by
      obtain ⟨_, hδ, hkδ⟩ := (mem_vars_iff_mem_support x).mp hx
      rw [Finset.mem_singleton.mp (support_monomial_subset hδ)] at hkδ
      exact hα₀ x hkδ
    rw [spdeStarOneTuple_eq_sum_of_subset _ _ hvars,
      show (Fintype.piFinset fun _ : Fin 1 ↦ S_W) = {fun _ ↦ w₀} by
        ext w; simp [S_W, funext_iff],
      Finset.sum_singleton, Fin.prod_univ_one,
      show (![z0p] (0 : Fin 1)).1 = z0 from rfl, show w₀ = 0 from rfl, spdeWordOp_zero,
      List.ofFn_succ, List.ofFn_zero, MvPolynomial.foldlPderiv_cons,
      MvPolynomial.foldlPderiv_nil, show ((), (0 : CanonWord 0)) = ((), w₀) from rfl,
      show α₀.1 = Finsupp.single ((), w₀) 1 from rfl,
      MvPolynomial.pderiv_monomial, tsub_self, Finsupp.single_eq_same, Nat.cast_one, mul_one,
      MvPolynomial.monomial_zero', MvPolynomial.C_1, mul_one,
      spdePair_monomial_left, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      show spdeSym z0 = 1 by simp [z0, w₀, spdeSym_single, wordSym_def],
      Nat.cast_one, mul_one, mul_one]
  have hpair :
      spdeEcTensorPair (spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial α₀.1 1) (spdeEcBox Unit 𝕜 z0p S_W) = 1 :=
    (tensorPair_spdeEcBox hf₀ hn₀ hα₀ z0p).trans hstar0
  refine ⟨?_, spdeEcBox_eq_spdeEcBoxAlt z0p S_W, hpair, by rw [hpair]; exact one_ne_zero⟩
  symm; refine spdeEcBox_eq_of_tensorPair_eq z0p (Submodule.subset_span
    ⟨f₀, α₀, hf₀, hn₀, hα₀, rfl⟩) fun f α hf hn hα ↦ ?_
  by_cases heq : f = f₀ ∧ α.1 = α₀.1
  · rcases heq with ⟨rfl, ha⟩
    have hαeq : α = α₀ := Subtype.ext ha
    subst hαeq
    rw [spdeEcTensorPair_tmul, spdeTreePair_spdeTreeBasis, spdePair_monomial, mul_one, mul_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      show spdeTreeSym f₀ = 1 by simp [f₀, z0p, z0, w₀, spdeSym_single, wordSym_def],
      show spdeSym z0 = 1 by simp [z0, w₀, spdeSym_single, wordSym_def],
      hstar0]; norm_num
  · have hlhs : spdeEcTensorPair (spdeTreeBasis f ⊗ₜ[𝕜] monomial α.1 (1 : 𝕜))
        (spdeTreeBasis f₀ ⊗ₜ[𝕜] monomial z0 1) = 0 := by
      rw [spdeEcTensorPair_tmul, spdeTreePair_spdeTreeBasis, spdePair_monomial, mul_one, mul_one]
      rcases not_and_or.mp heq with hne | hne
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    rw [hlhs, spdePair_spdeStarOne_monomial f α z0p.1 hn hα]
    symm
    refine Finset.sum_eq_zero fun w hw ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero
      fun hatβ hhatβ ↦ ?_)
    by_contra hprod
    obtain ⟨hwS, hwα⟩ := mem_filter_any hw
    have hw_eq : ∀ i, w i = w₀ := fun i ↦ Finset.mem_singleton.mp (Fintype.mem_piFinset.mp hwS i)
    have hhat_sum : ∑ i : Fin (spdeTreeLength f), hatβ i = z0p.1 :=
      (orderedDecompositions_congr _ _ (spdeTreeLength f) z0p.1 ▸
        Finsupp.mem_orderedDecompositions).mp hhatβ
    have hrep_eq : ∀ i : Fin (spdeTreeLength f), (spdeTreeRepTuple f i).1 = hatβ i := by
      intro i
      have hi := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
      rw [hw_eq i, show w₀ = 0 from rfl, spdeWordOp_zero, spdePair_monomial, mul_one, mul_one]
        at hi
      exact (ite_ne_right_iff.mp hi).1
    have hnorm_sum : ∑ i : Fin (spdeTreeLength f), spdeNorm (spdeTreeRepTuple f i).1 = 1 := by
      rw [← spdeNorm_sum]
      simp_rw [hrep_eq, hhat_sum]
      simp [z0p, z0]
    have hlen_le : spdeTreeLength f ≤ 1 := by
      have hge : spdeTreeLength f ≤
          ∑ i : Fin (spdeTreeLength f), spdeNorm (spdeTreeRepTuple f i).1 := by
        simpa using Finset.sum_le_sum (s := Finset.univ)
          fun (i : Fin (spdeTreeLength f)) _ ↦
            Nat.succ_le_of_lt (spdeTreeRepTuple f i).2.spdeNorm_pos
      omega
    have hlen_pos : 0 < spdeTreeLength f := by
      by_contra h0
      have hz : spdeTreeLength f = 0 := by omega
      apply hf
      rw [← spdeTreeOfTuple_repTuple f, spdeTreeOfTuple_def]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hi : i.1 < 0 := lt_of_lt_of_eq i.2 hz
        exact (Nat.not_lt_zero _ hi).elim
    have hlen1 : spdeTreeLength f = 1 := by omega
    let i₀ : Fin (spdeTreeLength f) := ⟨0, hlen1 ▸ Nat.zero_lt_one⟩
    have huniq : ∀ i : Fin (spdeTreeLength f), i = i₀ := fun i ↦ Fin.ext (by omega)
    have hhat0 : hatβ i₀ = z0p.1 := by
      rw [← hhat_sum, Finset.sum_eq_single i₀ (fun i _ hne ↦ absurd (huniq i) hne)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    have hf_eq : f = f₀ := by
      rw [← spdeTreeOfTuple_repTuple f, spdeTreeOfTuple_def,
        Finset.sum_eq_single i₀ (fun i _ hne ↦ absurd (huniq i) hne)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      exact congrArg (fun p ↦ Finsupp.single p 1) (Subtype.ext ((hrep_eq i₀).trans hhat0))
    have hα_eq : α.1 = α₀.1 := by
      rw [← hwα, spdeBaseTupleMultiIndex_def,
        Finset.sum_eq_single i₀ (fun i _ hne ↦ absurd (huniq i) hne)
          (fun h ↦ absurd (Finset.mem_univ i₀) h), hw_eq i₀]
    exact heq ⟨hf_eq, hα_eq⟩

end ExtractionContraction

end Papers.arxiv_2405_11314.Spde
