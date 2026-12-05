module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Rane, "Joint spectrum of matrix and
   operator tuples on spaces over bi complex numbers", arXiv:2409.09038 (v1),
   https://arxiv.org/abs/2409.09038v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09038.BicomplexHilbert
public import Papers.arxiv_2409_09038.KoszulVasilescu

/-!
# Joint Spectra of Commuting Bicomplex Operator Pairs

Formalization of the bicomplex operator-tuple spectral theory in Section 3 of Akshay Rane, *Joint
spectrum of matrix and operator tuples on spaces over bi complex numbers* (`arXiv:2409.09038v1`):
single-operator resolvent splitting, the bicomplex `2 × 2` Vasilescu block operator and its
orthogonal idempotent diagonalization, the Taylor joint spectrum `bcJointSpectrum` and its
unboundedness, the joint approximate point spectrum `bcJointApproxPointSpectrum` (strengthened from
one-way inclusion to exact equality and unboundedness), the joint point spectrum
`bcJointPointSpectrum`, and the repaired characterization of Dash's joint residual spectrum
`bcJointResidualSpectrum`.

## Main declarations

- `isUnit_sub_smul_iff_exact_idem`, `bcResolventBlock`, `prodIdemEquiv`,
  `bcResolventBlock_conj_idemEquiv`, `isUnit_bcResolventBlock_iff`: single-operator and `2 × 2`
  block resolvent decompositions along `H = H₁ ⊕₂ H₂`.
- `bcJointSpectrum`, `mem_bcJointSpectrum_iff_not_isUnit_bcResolventBlock`,
  `mem_bcJointSpectrum_iff_not_isKoszulExact`, `bcJointSpectrum_eq_union`,
  `bcJointSpectrum_unbounded`: bicomplex Taylor joint spectrum and its idempotent cylinder union.
- `bcJointApproxPointSpectrum`, `bcJointApproxPointSpectrum_eq_union`,
  `bcJointApproxPointSpectrum_eq_idem_union`, `bcJointApproxPointSpectrum_unbounded`: bicomplex
  joint approximate point spectrum equality and unboundedness.
- `bcJointPointSpectrum`, `bcJointPointSpectrum_subset_approx`, `bcJointPointSpectrum_eq_union`,
  `bcJointPointSpectrum_unbounded`: bicomplex joint point spectrum characterization.
- `bcJointResidualSpectrum`, `bcJointResidualSpectrum_eq_union_sdiff`,
  `bcJointResidualSpectrum_unbounded`, `mem_bcJointResidualSpectrum_iff_not_dense_range`: Dash's
  residual spectrum characterization, unboundedness, and non-dense joint range equivalence.

## Source correspondence

- Section 3 (`arXiv:2409.09038v1`): `isUnit_sub_smul_iff_exact_idem`, `bcResolventBlock`,
  `bcResolventBlock_conj_idemEquiv`, `isUnit_bcResolventBlock_iff`, `bcJointSpectrum`,
  `bcJointSpectrum_eq_union`, `bcJointApproxPointSpectrum_eq_union`,
  `bcJointPointSpectrum_eq_union`, `bcJointResidualSpectrum_eq_union_sdiff`.

## Formalization Notes

1. Section 1 and Section 3 (`arXiv:2409.09038v1`): the preprint asserts `σ_ap(T₁, T₂)` is bounded
   and writes only `⊂` in Section 3; in fact `bcJointApproxPointSpectrum_eq_union` is an equality
   and `bcJointApproxPointSpectrum_unbounded` proves unboundedness whenever nonempty.
2. Section 3 (`arXiv:2409.09038v1`): under Dash's disjoint residual spectrum `σ_p(T₁*, T₂*)^* \
   σ_p(T₁, T₂)`, points whose complementary idempotent part creates a joint eigenvalue must be
   removed (`bcJointResidualSpectrum_eq_union_sdiff`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_09038

open ContinuousLinearMap

/-! ### Bicomplex Operator Tuples, Block Conjugation, and Joint Spectra -/

section BicomplexJointSpectra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Module BC H] [IsScalarTower ℂ BC H] [BicomplexHilbertSpace H]

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Action of a bicomplex scalar `z` on an element of `idemSubspace₁ H` reduces to `idem₁ z`. -/
theorem smul_eq_idem₁_smul_of_mem {x : H} (hx : x ∈ idemSubspace₁ H) (z : BC) :
    z • x = idem₁ z • x := by
  have h : e₁ • x = x := (mem_idemSubspace₁_iff x).mp hx
  conv_lhs => rw [← h, ← mul_smul, mul_e₁_eq z, smul_assoc, h]

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Action of a bicomplex scalar `z` on an element of `idemSubspace₂ H` reduces to `idem₂ z`. -/
theorem smul_eq_idem₂_smul_of_mem {x : H} (hx : x ∈ idemSubspace₂ H) (z : BC) :
    z • x = idem₂ z • x := by
  have h : e₂ • x = x := (mem_idemSubspace₂_iff x).mp hx
  conv_lhs => rw [← h, ← mul_smul, mul_e₂_eq z, smul_assoc, h]

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
private lemma idem₁_smul_e₁_smul (z : BC) (x : H) :
    idem₁ z • (e₁ • x) = e₁ • (z • x) :=
  (smul_eq_idem₁_smul_of_mem (e₁_smul_mem_idemSubspace₁ x) z).symm.trans (by
    rw [← mul_smul, mul_comm z e₁, mul_smul])

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
private lemma idem₂_smul_e₂_smul (z : BC) (x : H) :
    idem₂ z • (e₂ • x) = e₂ • (z • x) :=
  (smul_eq_idem₂_smul_of_mem (e₂_smul_mem_idemSubspace₂ x) z).symm.trans (by
    rw [← mul_smul, mul_comm z e₂, mul_smul])

/-- A bicomplex number `z` lies in the resolvent of `T` iff `T₁ - z₁ I` on `H₁` and `T₂ - z₂ I`
on `H₂` have exact short resolvent sequences `0 → H_k → H_k → 0`. -/
theorem isUnit_sub_smul_iff_exact_idem (T : H →L[BC] H) (z : BC) :
    IsUnit (T - z • (1 : H →L[BC] H)) ↔
      (Function.Injective (idemOp₁ T - idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H)) ∧
       Function.Surjective (idemOp₁ T - idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H))) ∧
      (Function.Injective (idemOp₂ T - idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H)) ∧
       Function.Surjective
         (idemOp₂ T - idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H))) := by
  have hid1 : idemOp₁ (T - z • (1 : H →L[BC] H)) =
      idemOp₁ T - idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H) := by
    ext u : 2
    change T u.1 - (z • u.1) = (idemOp₁ T u : H) - (idem₁ z • u.1)
    rw [idemOp₁_apply, smul_eq_idem₁_smul_of_mem u.2 z]
  have hid2 : idemOp₂ (T - z • (1 : H →L[BC] H)) =
      idemOp₂ T - idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H) := by
    ext u : 2
    change T u.1 - (z • u.1) = (idemOp₂ T u : H) - (idem₂ z • u.1)
    rw [idemOp₂_apply, smul_eq_idem₂_smul_of_mem u.2 z]
  rw [isUnit_iff_idemOp, hid1, hid2, isUnit_iff_bijective, isUnit_iff_bijective]
  rfl

/-- Bicomplex `2 × 2` Vasilescu resolvent block operator
`[[λ₁ I - T₁, λ₂ I - T₂], [-(λ₂* I - T₂*), λ₁* I - T₁*]]` on `WithLp 2 (H × H)`. -/
def bcResolventBlock (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    WithLp 2 (H × H) →L[BC] WithLp 2 (H × H) :=
  blockOp (lam.1 • (1 : H →L[BC] H) - T₁) (lam.2 • (1 : H →L[BC] H) - T₂)
    (-(bcAdjoint (lam.2 • (1 : H →L[BC] H) - T₂)))
    (bcAdjoint (lam.1 • (1 : H →L[BC] H) - T₁))

/-- Definitional expansion of `bcResolventBlock`. -/
theorem bcResolventBlock_def (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    bcResolventBlock T₁ T₂ lam =
      blockOp (lam.1 • (1 : H →L[BC] H) - T₁) (lam.2 • (1 : H →L[BC] H) - T₂)
        (-(bcAdjoint (lam.2 • (1 : H →L[BC] H) - T₂)))
        (bcAdjoint (lam.1 • (1 : H →L[BC] H) - T₁)) := rfl

private lemma idemOp₁_bcSmul_sub (T : H →L[BC] H) (z : BC) :
    idemOp₁ (z • (1 : H →L[BC] H) - T) =
      idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H) - idemOp₁ T := by
  ext u : 2
  change (z • u.1 - T u.1) = idem₁ z • u.1 - (idemOp₁ T u : H)
  rw [idemOp₁_apply, smul_eq_idem₁_smul_of_mem u.2 z]

private lemma idemOp₂_bcSmul_sub (T : H →L[BC] H) (z : BC) :
    idemOp₂ (z • (1 : H →L[BC] H) - T) =
      idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H) - idemOp₂ T := by
  ext u : 2
  change (z • u.1 - T u.1) = idem₂ z • u.1 - (idemOp₂ T u : H)
  rw [idemOp₂_apply, smul_eq_idem₂_smul_of_mem u.2 z]

variable (H) in
/-- Orthogonal `ℂ`-linear isometry reordering
`WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (WithLp 2 (H₁ × H₁) × WithLp 2 (H₂ × H₂))`
along the idempotent decomposition `H = H₁ ⊕₂ H₂`. -/
def prodIdemEquiv :
    WithLp 2 (H × H) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (↥(idemSubspace₁ H) × ↥(idemSubspace₁ H)) ×
        WithLp 2 (↥(idemSubspace₂ H) × ↥(idemSubspace₂ H))) where
  toFun p := WithLp.toLp 2
    (WithLp.toLp 2 ((idemEquivProdL2 H p.fst).fst, (idemEquivProdL2 H p.snd).fst),
     WithLp.toLp 2 ((idemEquivProdL2 H p.fst).snd, (idemEquivProdL2 H p.snd).snd))
  invFun q := WithLp.toLp 2
    ((idemEquivProdL2 H).symm (WithLp.toLp 2 (q.fst.fst, q.snd.fst)),
     (idemEquivProdL2 H).symm (WithLp.toLp 2 (q.fst.snd, q.snd.snd)))
  left_inv p := by
    apply WithLp.ofLp_injective 2; ext <;> simp [idemEquivProdL2_symm_apply, ← add_smul]
  right_inv q := by
    apply WithLp.ofLp_injective 2; ext
    · refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [idemEquivProdL2_apply, idemEquivProdL2_symm_apply,
          (mem_idemSubspace₁_iff _).mp q.fst.fst.2,
          e₁_smul_eq_zero_of_mem_idemSubspace₂ q.snd.fst.2]
      · simp [idemEquivProdL2_apply, idemEquivProdL2_symm_apply,
          (mem_idemSubspace₁_iff _).mp q.fst.snd.2,
          e₁_smul_eq_zero_of_mem_idemSubspace₂ q.snd.snd.2]
    · refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [idemEquivProdL2_apply, idemEquivProdL2_symm_apply,
          (mem_idemSubspace₂_iff _).mp q.snd.fst.2,
          e₂_smul_eq_zero_of_mem_idemSubspace₁ q.fst.fst.2]
      · simp [idemEquivProdL2_apply, idemEquivProdL2_symm_apply,
          (mem_idemSubspace₂_iff _).mp q.snd.snd.2,
          e₂_smul_eq_zero_of_mem_idemSubspace₁ q.fst.snd.2]
  map_add' p₁ p₂ := by
    apply WithLp.ofLp_injective 2; ext
    · apply WithLp.ofLp_injective 2; ext <;> simp [WithLp.ofLp_add, smul_add]
    · apply WithLp.ofLp_injective 2; ext <;> simp [WithLp.ofLp_add, smul_add]
  map_smul' c p := by
    apply WithLp.ofLp_injective 2; ext
    · apply WithLp.ofLp_injective 2; ext <;> simp [WithLp.ofLp_smul, smul_comm c]
    · apply WithLp.ofLp_injective 2; ext <;> simp [WithLp.ofLp_smul, smul_comm c]
  norm_map' p := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have h1 := norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq p.fst
    have h2 := norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq p.snd
    change ‖e₁ • p.fst‖ ^ 2 + ‖e₁ • p.snd‖ ^ 2 + (‖e₂ • p.fst‖ ^ 2 + ‖e₂ • p.snd‖ ^ 2) =
      ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    linarith

/-- Conjugating `(bcResolventBlock T₁ T₂ lam).restrictScalars ℂ` by `prodIdemEquiv H` yields the
block-diagonal pair of complex Vasilescu blocks on `H₁ ⊕₂ H₁` and `H₂ ⊕₂ H₂`. -/
theorem bcResolventBlock_conj_idemEquiv (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    (prodIdemEquiv H).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (bcResolventBlock T₁ T₂ lam).restrictScalars ℂ ∘L
        (prodIdemEquiv H).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      blockOp
        (vasilescuBlock (idem₁ lam.1 • 1 - idemOp₁ T₁) (idem₁ lam.2 • 1 - idemOp₁ T₂)) 0 0
        (vasilescuBlock (idem₂ lam.1 • 1 - idemOp₂ T₁) (idem₂ lam.2 • 1 - idemOp₂ T₂)) := by
  let A : H →L[BC] H := lam.1 • 1 - T₁
  let B : H →L[BC] H := lam.2 • 1 - T₂
  have he1A : idemOp₁ A = idem₁ lam.1 • 1 - idemOp₁ T₁ := idemOp₁_bcSmul_sub T₁ lam.1
  have he2A : idemOp₂ A = idem₂ lam.1 • 1 - idemOp₂ T₁ := idemOp₂_bcSmul_sub T₁ lam.1
  have he1B : idemOp₁ B = idem₁ lam.2 • 1 - idemOp₁ T₂ := idemOp₁_bcSmul_sub T₂ lam.2
  have he2B : idemOp₂ B = idem₂ lam.2 • 1 - idemOp₂ T₂ := idemOp₂_bcSmul_sub T₂ lam.2
  rw [← he1A, ← he1B, ← he2A, ← he2B]
  ext q
  apply WithLp.ofLp_injective 2
  have h11 : ∀ (M : H →L[BC] H) (u : idemSubspace₁ H), e₁ • (M u.1) = M u.1 := fun M u ↦ by
    rw [← M.map_smul, (mem_idemSubspace₁_iff u.1).mp u.2]
  have h12 : ∀ (M : H →L[BC] H) (v : idemSubspace₂ H), e₁ • (M v.1) = 0 := fun M v ↦ by
    rw [← M.map_smul, e₁_smul_eq_zero_of_mem_idemSubspace₂ v.2, M.map_zero]
  have h21 : ∀ (M : H →L[BC] H) (u : idemSubspace₁ H), e₂ • (M u.1) = 0 := fun M u ↦ by
    rw [← M.map_smul, e₂_smul_eq_zero_of_mem_idemSubspace₁ u.2, M.map_zero]
  have h22 : ∀ (M : H →L[BC] H) (v : idemSubspace₂ H), e₂ • (M v.1) = M v.1 := fun M v ↦ by
    rw [← M.map_smul, (mem_idemSubspace₂_iff v.1).mp v.2]
  simp only [comp_apply, coe_restrictScalars', blockOp_apply, zero_apply, add_zero, zero_add,
    WithLp.ofLp_toLp, bcResolventBlock_def]
  change (prodIdemEquiv H
    (blockOp A B (-bcAdjoint B) (bcAdjoint A) ((prodIdemEquiv H).symm q))).ofLp =
    (vasilescuBlock (idemOp₁ A) (idemOp₁ B) q.fst,
     vasilescuBlock (idemOp₂ A) (idemOp₂ B) q.snd)
  refine Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      (WithLp.ofLp_injective 2 <| Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change e₁ • (A (q.fst.fst.1 + q.snd.fst.1) + B (q.fst.snd.1 + q.snd.snd.1)) =
      (idemOp₁ A q.fst.fst : H) + (idemOp₁ B q.fst.snd : H)
    rw [A.map_add, B.map_add, smul_add, smul_add, smul_add, h11 A, h12 A, h11 B, h12 B,
      add_zero, add_zero]; rfl
  · change e₁ • ((-bcAdjoint B) (q.fst.fst.1 + q.snd.fst.1) +
      (bcAdjoint A) (q.fst.snd.1 + q.snd.snd.1)) =
      ((-(idemOp₁ B).adjoint) q.fst.fst : H) + ((idemOp₁ A).adjoint q.fst.snd : H)
    have h1 : (bcAdjoint B) (q.fst.fst.1 + q.snd.fst.1) =
        (bcAdjoint B) q.fst.fst.1 + (bcAdjoint B) q.snd.fst.1 := (bcAdjoint B).map_add _ _
    have h2 : (bcAdjoint A) (q.fst.snd.1 + q.snd.snd.1) =
        (bcAdjoint A) q.fst.snd.1 + (bcAdjoint A) q.snd.snd.1 := (bcAdjoint A).map_add _ _
    rw [neg_apply, h1, h2, smul_add, smul_neg, smul_add, smul_add,
      h11 (bcAdjoint B), h12 (bcAdjoint B), h11 (bcAdjoint A), h12 (bcAdjoint A),
      add_zero, add_zero, neg_apply, ← idemOp₁_bcAdjoint B, ← idemOp₁_bcAdjoint A]; rfl
  · change e₂ • (A (q.fst.fst.1 + q.snd.fst.1) + B (q.fst.snd.1 + q.snd.snd.1)) =
      (idemOp₂ A q.snd.fst : H) + (idemOp₂ B q.snd.snd : H)
    rw [A.map_add, B.map_add, smul_add, smul_add, smul_add, h21 A, h22 A, h21 B, h22 B,
      zero_add, zero_add]; rfl
  · change e₂ • ((-bcAdjoint B) (q.fst.fst.1 + q.snd.fst.1) +
      (bcAdjoint A) (q.fst.snd.1 + q.snd.snd.1)) =
      ((-(idemOp₂ B).adjoint) q.snd.fst : H) + ((idemOp₂ A).adjoint q.snd.snd : H)
    have h1 : (bcAdjoint B) (q.fst.fst.1 + q.snd.fst.1) =
        (bcAdjoint B) q.fst.fst.1 + (bcAdjoint B) q.snd.fst.1 := (bcAdjoint B).map_add _ _
    have h2 : (bcAdjoint A) (q.fst.snd.1 + q.snd.snd.1) =
        (bcAdjoint A) q.fst.snd.1 + (bcAdjoint A) q.snd.snd.1 := (bcAdjoint A).map_add _ _
    rw [neg_apply, h1, h2, smul_add, smul_neg, smul_add, smul_add,
      h21 (bcAdjoint B), h22 (bcAdjoint B), h21 (bcAdjoint A), h22 (bcAdjoint A),
      zero_add, zero_add, neg_apply, ← idemOp₂_bcAdjoint B, ← idemOp₂_bcAdjoint A]; rfl

/-- Invertibility of the bicomplex Vasilescu resolvent block coincides with invertibility of both
complex idempotent Vasilescu blocks. -/
theorem isUnit_bcResolventBlock_iff (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    IsUnit (bcResolventBlock T₁ T₂ lam) ↔
      IsUnit (vasilescuBlock (idem₁ lam.1 • 1 - idemOp₁ T₁) (idem₁ lam.2 • 1 - idemOp₁ T₂)) ∧
      IsUnit (vasilescuBlock (idem₂ lam.1 • 1 - idemOp₂ T₁) (idem₂ lam.2 • 1 - idemOp₂ T₂)) := by
  have : BicomplexHilbertSpace (WithLp 2 (H × H)) := instBicomplexHilbertSpaceProdL2
  let E := (prodIdemEquiv H).toContinuousLinearEquiv
  have hconj :
      E.conjContinuousAlgEquiv ((bcResolventBlock T₁ T₂ lam).restrictScalars ℂ) =
        blockOp
          (vasilescuBlock (idem₁ lam.1 • 1 - idemOp₁ T₁) (idem₁ lam.2 • 1 - idemOp₁ T₂)) 0 0
          (vasilescuBlock (idem₂ lam.1 • 1 - idemOp₂ T₁) (idem₂ lam.2 • 1 - idemOp₂ T₂)) := by
    simpa [E, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply] using
      bcResolventBlock_conj_idemEquiv T₁ T₂ lam
  rw [isUnit_iff_isUnit_restrictScalars,
    ← MulEquiv.isUnit_map E.conjContinuousAlgEquiv.toMulEquiv]
  change IsUnit (E.conjContinuousAlgEquiv ((bcResolventBlock T₁ T₂ lam).restrictScalars ℂ)) ↔ _
  rw [hconj, isUnit_blockOp_diag_iff]

/-- Taylor/Vasilescu joint spectrum `σ(T₁, T₂)` of a bicomplex operator pair `(T₁, T₂)` on `H`. -/
def bcJointSpectrum (T₁ T₂ : H →L[BC] H) : Set (BC × BC) :=
  { lam |
    (idem₁ lam.1, idem₁ lam.2) ∈ complexJointSpectrum (idemOp₁ T₁) (idemOp₁ T₂) ∨
    (idem₂ lam.1, idem₂ lam.2) ∈ complexJointSpectrum (idemOp₂ T₁) (idemOp₂ T₂) }

/-- Membership characterization of `bcJointSpectrum`. -/
theorem mem_bcJointSpectrum_iff (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    lam ∈ bcJointSpectrum T₁ T₂ ↔
      (idem₁ lam.1, idem₁ lam.2) ∈ complexJointSpectrum (idemOp₁ T₁) (idemOp₁ T₂) ∨
      (idem₂ lam.1, idem₂ lam.2) ∈ complexJointSpectrum (idemOp₂ T₁) (idemOp₂ T₂) := Iff.rfl

/-- Characterization of `bcJointSpectrum T₁ T₂` as failure of invertibility of `bcResolventBlock`.
-/
theorem mem_bcJointSpectrum_iff_not_isUnit_bcResolventBlock (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    lam ∈ bcJointSpectrum T₁ T₂ ↔ ¬IsUnit (bcResolventBlock T₁ T₂ lam) := by
  rw [mem_bcJointSpectrum_iff, isUnit_bcResolventBlock_iff, not_and_or,
    mem_complexJointSpectrum_iff, mem_complexJointSpectrum_iff]

/-- Koszul exactness characterization of `bcJointSpectrum` for commuting `T₁, T₂`. -/
theorem mem_bcJointSpectrum_iff_not_isKoszulExact (T₁ T₂ : H →L[BC] H)
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) (lam : BC × BC) :
    lam ∈ bcJointSpectrum T₁ T₂ ↔
      ¬IsKoszulExact (idem₁ lam.1 • 1 - idemOp₁ T₁) (idem₁ lam.2 • 1 - idemOp₁ T₂) ∨
      ¬IsKoszulExact (idem₂ lam.1 • 1 - idemOp₂ T₁) (idem₂ lam.2 • 1 - idemOp₂ T₂) := by
  have hc1 : idemOp₁ T₁ ∘L idemOp₁ T₂ = idemOp₁ T₂ ∘L idemOp₁ T₁ := by
    have h := congrArg (fun M ↦ (bcOperatorEquiv H M).1) hcomm
    change idemOp₁ (T₁ ∘L T₂) = idemOp₁ (T₂ ∘L T₁) at h
    exact h
  have hc2 : idemOp₂ T₁ ∘L idemOp₂ T₂ = idemOp₂ T₂ ∘L idemOp₂ T₁ := by
    have h := congrArg (fun M ↦ (bcOperatorEquiv H M).2) hcomm
    change idemOp₂ (T₁ ∘L T₂) = idemOp₂ (T₂ ∘L T₁) at h
    exact h
  rw [mem_bcJointSpectrum_iff, mem_complexJointSpectrum_iff_not_isKoszulExact _ _ hc1,
    mem_complexJointSpectrum_iff_not_isKoszulExact _ _ hc2]

/-- Idempotent union representation
`σ(T₁, T₂) = (σ(T₁', T₂') e₁ + ℂ² e₂) ∪ (ℂ² e₁ + σ(T₁'', T₂'') e₂)`. -/
theorem bcJointSpectrum_eq_union (T₁ T₂ : H →L[BC] H) :
    bcJointSpectrum T₁ T₂ =
      { lam | ∃ mu ∈ complexJointSpectrum (idemOp₁ T₁) (idemOp₁ T₂), ∃ gam : ℂ × ℂ,
          lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } ∪
      { lam | ∃ mu : ℂ × ℂ, ∃ gam ∈ complexJointSpectrum (idemOp₂ T₁) (idemOp₂ T₂),
          lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } := by
  ext lam
  simp only [mem_bcJointSpectrum_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h1 | h2)
    · left
      refine ⟨(idem₁ lam.1, idem₁ lam.2), h1, (idem₂ lam.1, idem₂ lam.2), ?_⟩
      ext1 <;> exact bc_idem_decomp _
    · right
      refine ⟨(idem₁ lam.1, idem₁ lam.2), (idem₂ lam.1, idem₂ lam.2), h2, ?_⟩
      ext1 <;> exact bc_idem_decomp _
  · rintro (⟨mu, hmu, gam, hlam⟩ | ⟨mu, gam, hgam, hlam⟩)
    · left
      have h1 : idem₁ lam.1 = mu.1 := by rw [hlam]; simp
      have h2 : idem₁ lam.2 = mu.2 := by rw [hlam]; simp
      rwa [show (idem₁ lam.1, idem₁ lam.2) = mu from Prod.ext h1 h2]
    · right
      have h1 : idem₂ lam.1 = gam.1 := by rw [hlam]; simp
      have h2 : idem₂ lam.2 = gam.2 := by rw [hlam]; simp
      rwa [show (idem₂ lam.1, idem₂ lam.2) = gam from Prod.ext h1 h2]

private lemma norm_smul_e₁_add_smul_e₂_ge_left (μ γ : ℂ) :
    ‖μ‖ / Real.sqrt 2 ≤ ‖μ • e₁ + γ • e₂‖ := by
  rw [bc_norm_eq_bcEuclidNorm, bcEuclidNorm_def]
  have hid1 : idem₁ (μ • e₁ + γ • e₂) = μ := by simp
  have hid2 : idem₂ (μ • e₁ + γ • e₂) = γ := by simp
  rw [hid1, hid2, ← Real.sqrt_sq (norm_nonneg μ), ← Real.sqrt_div (sq_nonneg ‖μ‖) 2]
  exact Real.sqrt_le_sqrt
    (by
      rw [Real.sq_sqrt (sq_nonneg ‖μ‖)]
      linarith [div_nonneg (sq_nonneg ‖γ‖) (by norm_num : (0 : ℝ) ≤ 2)])

private lemma norm_smul_e₁_add_smul_e₂_ge_right (μ γ : ℂ) :
    ‖γ‖ / Real.sqrt 2 ≤ ‖μ • e₁ + γ • e₂‖ := by
  rw [bc_norm_eq_bcEuclidNorm, bcEuclidNorm_def]
  have hid1 : idem₁ (μ • e₁ + γ • e₂) = μ := by simp
  have hid2 : idem₂ (μ • e₁ + γ • e₂) = γ := by simp
  rw [hid1, hid2, ← Real.sqrt_sq (norm_nonneg γ), ← Real.sqrt_div (sq_nonneg ‖γ‖) 2]
  exact Real.sqrt_le_sqrt
    (by
      rw [Real.sq_sqrt (sq_nonneg ‖γ‖)]
      linarith [div_nonneg (sq_nonneg ‖μ‖) (by norm_num : (0 : ℝ) ≤ 2)])

/-- Unboundedness of `bcJointSpectrum` whenever it is nonempty. -/
theorem bcJointSpectrum_unbounded (T₁ T₂ : H →L[BC] H)
    (hne : (bcJointSpectrum T₁ T₂).Nonempty) (R : ℝ) :
    ∃ lam ∈ bcJointSpectrum T₁ T₂, R < ‖lam.1‖ + ‖lam.2‖ := by
  obtain ⟨lam₀, hlam₀⟩ := hne
  let c : ℂ := ((Real.sqrt 2 * (|R| + 1) : ℝ) : ℂ)
  have hc_norm : ‖c‖ = Real.sqrt 2 * (|R| + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hdiv : Real.sqrt 2 * (|R| + 1) / Real.sqrt 2 = |R| + 1 := by field_simp
  rcases hlam₀ with h1 | h2
  · let lam : BC × BC := (idem₁ lam₀.1 • e₁ + c • e₂, idem₁ lam₀.2 • e₁ + c • e₂)
    refine ⟨lam, Or.inl ?_, ?_⟩
    · have hid1 : idem₁ lam.1 = idem₁ lam₀.1 := by simp [lam]
      have hid2 : idem₁ lam.2 = idem₁ lam₀.2 := by simp [lam]
      simpa [hid1, hid2] using h1
    · have hge := norm_smul_e₁_add_smul_e₂_ge_right (idem₁ lam₀.1) c
      rw [hc_norm, hdiv] at hge
      linarith [norm_nonneg lam.2, le_abs_self R]
  · let lam : BC × BC := (c • e₁ + idem₂ lam₀.1 • e₂, c • e₁ + idem₂ lam₀.2 • e₂)
    refine ⟨lam, Or.inr ?_, ?_⟩
    · have hid1 : idem₂ lam.1 = idem₂ lam₀.1 := by simp [lam]
      have hid2 : idem₂ lam.2 = idem₂ lam₀.2 := by simp [lam]
      simpa [hid1, hid2] using h2
    · have hge := norm_smul_e₁_add_smul_e₂_ge_left c (idem₂ lam₀.1)
      rw [hc_norm, hdiv] at hge
      linarith [norm_nonneg lam.2, le_abs_self R]

/-! ### Bicomplex Joint Approximate Point, Point, and Residual Spectra -/

/-- Bicomplex joint approximate point spectrum `σ_ap(T₁, T₂)` (`∃ x_n, ‖x_n‖ = 1` with
`‖(T₁ - λ₁ I) x_n‖ → 0` and `‖(T₂ - λ₂ I) x_n‖ → 0`). -/
def bcJointApproxPointSpectrum (T₁ T₂ : H →L[BC] H) : Set (BC × BC) :=
  { lam | ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
    Filter.Tendsto (fun n ↦ ‖(T₁ - lam.1 • (1 : H →L[BC] H)) (x n)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n ↦ ‖(T₂ - lam.2 • (1 : H →L[BC] H)) (x n)‖) Filter.atTop (nhds 0) }

/-- Membership characterization of `bcJointApproxPointSpectrum`. -/
theorem mem_bcJointApproxPointSpectrum_iff (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    lam ∈ bcJointApproxPointSpectrum T₁ T₂ ↔
      ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Filter.Tendsto (fun n ↦ ‖(T₁ - lam.1 • (1 : H →L[BC] H)) (x n)‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n ↦ ‖(T₂ - lam.2 • (1 : H →L[BC] H)) (x n)‖) Filter.atTop (nhds 0) :=
  Iff.rfl

private lemma norm_idemProj₁_sub_smul_le (T : H →L[BC] H) (z : BC) (x : H) :
    ‖(idemOp₁ T - idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H))
        ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩‖ ≤ ‖(T - z • (1 : H →L[BC] H)) x‖ := by
  have hval : ((idemOp₁ T - idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H))
      ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ : H) = e₁ • ((T - z • (1 : H →L[BC] H)) x) := by
    change T (e₁ • x) - idem₁ z • (e₁ • x) = e₁ • (T x - z • x)
    rw [T.map_smul, smul_sub, idem₁_smul_e₁_smul]
  change ‖((idemOp₁ T - idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H))
      ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ : H)‖ ≤ _
  rw [hval]
  exact norm_e₁_smul_le _

private lemma norm_idemProj₂_sub_smul_le (T : H →L[BC] H) (z : BC) (x : H) :
    ‖(idemOp₂ T - idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H))
        ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩‖ ≤ ‖(T - z • (1 : H →L[BC] H)) x‖ := by
  have hval : ((idemOp₂ T - idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H))
      ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ : H) = e₂ • ((T - z • (1 : H →L[BC] H)) x) := by
    change T (e₂ • x) - idem₂ z • (e₂ • x) = e₂ • (T x - z • x)
    rw [T.map_smul, smul_sub, idem₂_smul_e₂_smul]
  change ‖((idemOp₂ T - idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H))
      ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ : H)‖ ≤ _
  rw [hval]
  exact norm_e₂_smul_le _

private lemma exists_subseq_norm_ge_inv_sqrt_two (x : ℕ → H) (hx : ∀ n, ‖x n‖ = 1) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 / Real.sqrt 2 ≤ ‖e₁ • x (φ k)‖) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 / Real.sqrt 2 ≤ ‖e₂ • x (φ k)‖) := by
  have hsplit : ∀ n, 1 / Real.sqrt 2 ≤ ‖e₁ • x n‖ ∨ 1 / Real.sqrt 2 ≤ ‖e₂ • x n‖ := by
    intro n
    by_contra h
    push Not at h
    have h1 : ‖e₁ • x n‖ ^ 2 < 1 / 2 := by
      have hs := pow_lt_pow_left₀ h.1 (norm_nonneg _) (by norm_num : 2 ≠ 0)
      simpa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hs
    have h2 : ‖e₂ • x n‖ ^ 2 < 1 / 2 := by
      have hs := pow_lt_pow_left₀ h.2 (norm_nonneg _) (by norm_num : 2 ≠ 0)
      simpa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hs
    have hsum := norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq (x n)
    rw [hx n, one_pow] at hsum
    linarith
  have hfreq : (∀ N : ℕ, ∃ n ≥ N, 1 / Real.sqrt 2 ≤ ‖e₁ • x n‖) ∨
      (∀ N : ℕ, ∃ n ≥ N, 1 / Real.sqrt 2 ≤ ‖e₂ • x n‖) := by
    by_contra h
    push Not at h
    obtain ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ := h
    let N := max N₁ N₂
    rcases hsplit N with hn | hn
    · exact absurd hn (not_le_of_gt (hN₁ N (le_max_left _ _)))
    · exact absurd hn (not_le_of_gt (hN₂ N (le_max_right _ _)))
  have mk_subseq : ∀ (P : ℕ → Prop), (∀ N : ℕ, ∃ n ≥ N, P n) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
    intro P hP
    choose f hf using hP
    let φ : ℕ → ℕ := fun k ↦ Nat.rec (f 0) (fun _ prev ↦ f (prev + 1)) k
    refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
    · change φ k < f (φ k + 1)
      have := (hf (φ k + 1)).1
      omega
    · cases k with
      | zero => exact (hf 0).2
      | succ k => exact (hf (φ k + 1)).2
  rcases hfreq with h1 | h2
  · exact Or.inl (mk_subseq _ h1)
  · exact Or.inr (mk_subseq _ h2)

/-- Exact idempotent union decomposition of the bicomplex joint approximate point spectrum
`σ_ap(T₁, T₂) = (σ_ap(T₁', T₂') e₁ + ℂ² e₂) ∪ (ℂ² e₁ + σ_ap(T₁'', T₂'') e₂)`, strengthening the
paper's one-way inclusion `⊂` to equality. -/
theorem bcJointApproxPointSpectrum_eq_union (T₁ T₂ : H →L[BC] H) :
    bcJointApproxPointSpectrum T₁ T₂ =
      { lam | (idem₁ lam.1, idem₁ lam.2) ∈
          complexJointApproxPointSpectrum (idemOp₁ T₁) (idemOp₁ T₂) } ∪
      { lam | (idem₂ lam.1, idem₂ lam.2) ∈
          complexJointApproxPointSpectrum (idemOp₂ T₁) (idemOp₂ T₂) } := by
  ext lam
  simp only [mem_bcJointApproxPointSpectrum_iff, Set.mem_union, Set.mem_ofPred_eq,
    mem_complexJointApproxPointSpectrum_iff]
  constructor
  · rintro ⟨x, hxnorm, ht1, ht2⟩
    rcases exists_subseq_norm_ge_inv_sqrt_two x hxnorm with ⟨φ, hφ_mono, hφ⟩ | ⟨φ, hφ_mono, hφ⟩
    · left
      let u : ℕ → idemSubspace₁ H := fun k ↦
        (‖(⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩ : idemSubspace₁ H)‖⁻¹ : ℂ) •
          ⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩
      have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by
        apply norm_smul_inv_norm
        intro hz
        have hnz : ‖e₁ • x (φ k)‖ = 0 := by simpa using congrArg norm hz
        have hpos : 0 < 1 / Real.sqrt 2 := by positivity
        linarith [hφ k]
      have ht_comp : ∀ (T : H →L[BC] H) (z : BC),
          Filter.Tendsto (fun n ↦ ‖(T - z • (1 : H →L[BC] H)) (x n)‖) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun k ↦ ‖(idemOp₁ T - idem₁ z •
            (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H)) (u k)‖) Filter.atTop (nhds 0) := by
        intro T z ht
        have htlim : Filter.Tendsto
            (fun k ↦ Real.sqrt 2 * ‖(T - z • (1 : H →L[BC] H)) (x (φ k))‖)
            Filter.atTop (nhds 0) := by
          simpa using (ht.comp hφ_mono.tendsto_atTop).const_mul (Real.sqrt 2)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htlim
        have hbd : ‖(⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩ : idemSubspace₁ H)‖⁻¹ ≤
            Real.sqrt 2 := by
          have hk : 1 / Real.sqrt 2 ≤
              ‖(⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩ : idemSubspace₁ H)‖ := hφ k
          calc ‖(⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩ : idemSubspace₁ H)‖⁻¹
              = 1 / ‖(⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩ : idemSubspace₁ H)‖ :=
                (one_div _).symm
            _ ≤ 1 / (1 / Real.sqrt 2) := one_div_le_one_div_of_le (by positivity) hk
            _ = Real.sqrt 2 := one_div_one_div _
        change ‖(idemOp₁ T - idem₁ z • (1 : idemSubspace₁ H →L[ℂ] idemSubspace₁ H))
          ((‖(⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩ : idemSubspace₁ H)‖⁻¹ : ℂ) •
            ⟨e₁ • x (φ k), e₁_smul_mem_idemSubspace₁ _⟩)‖ ≤ _
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul hbd (norm_idemProj₁_sub_smul_le T z (x (φ k))) (norm_nonneg _)
          (by positivity)
      exact ⟨u, hu_norm, ht_comp T₁ lam.1 ht1, ht_comp T₂ lam.2 ht2⟩
    · right
      let u : ℕ → idemSubspace₂ H := fun k ↦
        (‖(⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩ : idemSubspace₂ H)‖⁻¹ : ℂ) •
          ⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩
      have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by
        apply norm_smul_inv_norm
        intro hz
        have hnz : ‖e₂ • x (φ k)‖ = 0 := by simpa using congrArg norm hz
        have hpos : 0 < 1 / Real.sqrt 2 := by positivity
        linarith [hφ k]
      have ht_comp : ∀ (T : H →L[BC] H) (z : BC),
          Filter.Tendsto (fun n ↦ ‖(T - z • (1 : H →L[BC] H)) (x n)‖) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun k ↦ ‖(idemOp₂ T - idem₂ z •
            (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H)) (u k)‖) Filter.atTop (nhds 0) := by
        intro T z ht
        have htlim : Filter.Tendsto
            (fun k ↦ Real.sqrt 2 * ‖(T - z • (1 : H →L[BC] H)) (x (φ k))‖)
            Filter.atTop (nhds 0) := by
          simpa using (ht.comp hφ_mono.tendsto_atTop).const_mul (Real.sqrt 2)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htlim
        have hbd : ‖(⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩ : idemSubspace₂ H)‖⁻¹ ≤
            Real.sqrt 2 := by
          have hk : 1 / Real.sqrt 2 ≤
              ‖(⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩ : idemSubspace₂ H)‖ := hφ k
          calc ‖(⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩ : idemSubspace₂ H)‖⁻¹
              = 1 / ‖(⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩ : idemSubspace₂ H)‖ :=
                (one_div _).symm
            _ ≤ 1 / (1 / Real.sqrt 2) := one_div_le_one_div_of_le (by positivity) hk
            _ = Real.sqrt 2 := one_div_one_div _
        change ‖(idemOp₂ T - idem₂ z • (1 : idemSubspace₂ H →L[ℂ] idemSubspace₂ H))
          ((‖(⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩ : idemSubspace₂ H)‖⁻¹ : ℂ) •
            ⟨e₂ • x (φ k), e₂_smul_mem_idemSubspace₂ _⟩)‖ ≤ _
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul hbd (norm_idemProj₂_sub_smul_le T z (x (φ k))) (norm_nonneg _)
          (by positivity)
      exact ⟨u, hu_norm, ht_comp T₁ lam.1 ht1, ht_comp T₂ lam.2 ht2⟩
  · rintro (⟨u, hunorm, ht1, ht2⟩ | ⟨u, hunorm, ht1, ht2⟩)
    · refine ⟨fun n ↦ (u n : H), fun n ↦ hunorm n, ?_, ?_⟩
      · refine ht1.congr fun n ↦ congrArg norm ?_
        change T₁ (u n).1 - idem₁ lam.1 • (u n).1 = T₁ (u n).1 - lam.1 • (u n).1
        rw [smul_eq_idem₁_smul_of_mem (u n).2 lam.1]
      · refine ht2.congr fun n ↦ congrArg norm ?_
        change T₂ (u n).1 - idem₁ lam.2 • (u n).1 = T₂ (u n).1 - lam.2 • (u n).1
        rw [smul_eq_idem₁_smul_of_mem (u n).2 lam.2]
    · refine ⟨fun n ↦ (u n : H), fun n ↦ hunorm n, ?_, ?_⟩
      · refine ht1.congr fun n ↦ congrArg norm ?_
        change T₁ (u n).1 - idem₂ lam.1 • (u n).1 = T₁ (u n).1 - lam.1 • (u n).1
        rw [smul_eq_idem₂_smul_of_mem (u n).2 lam.1]
      · refine ht2.congr fun n ↦ congrArg norm ?_
        change T₂ (u n).1 - idem₂ lam.2 • (u n).1 = T₂ (u n).1 - lam.2 • (u n).1
        rw [smul_eq_idem₂_smul_of_mem (u n).2 lam.2]

/-- Idempotent sum form of `bcJointApproxPointSpectrum_eq_union`. -/
theorem bcJointApproxPointSpectrum_eq_idem_union (T₁ T₂ : H →L[BC] H) :
    bcJointApproxPointSpectrum T₁ T₂ =
      { lam | ∃ mu ∈ complexJointApproxPointSpectrum (idemOp₁ T₁) (idemOp₁ T₂), ∃ gam : ℂ × ℂ,
          lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } ∪
      { lam | ∃ mu : ℂ × ℂ, ∃ gam ∈ complexJointApproxPointSpectrum (idemOp₂ T₁) (idemOp₂ T₂),
          lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } := by
  rw [bcJointApproxPointSpectrum_eq_union]
  ext lam
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl ⟨(idem₁ lam.1, idem₁ lam.2), h1, (idem₂ lam.1, idem₂ lam.2),
        Prod.ext (bc_idem_decomp _) (bc_idem_decomp _)⟩
    · exact Or.inr ⟨(idem₁ lam.1, idem₁ lam.2), (idem₂ lam.1, idem₂ lam.2), h2,
        Prod.ext (bc_idem_decomp _) (bc_idem_decomp _)⟩
  · rintro (⟨mu, hmu, gam, hlam⟩ | ⟨mu, gam, hgam, hlam⟩)
    · left
      have h1 : idem₁ lam.1 = mu.1 := by rw [hlam]; simp
      have h2 : idem₁ lam.2 = mu.2 := by rw [hlam]; simp
      rwa [show (idem₁ lam.1, idem₁ lam.2) = mu from Prod.ext h1 h2]
    · right
      have h1 : idem₂ lam.1 = gam.1 := by rw [hlam]; simp
      have h2 : idem₂ lam.2 = gam.2 := by rw [hlam]; simp
      rwa [show (idem₂ lam.1, idem₂ lam.2) = gam from Prod.ext h1 h2]

/-- Unboundedness of `bcJointApproxPointSpectrum` whenever it is nonempty. -/
theorem bcJointApproxPointSpectrum_unbounded (T₁ T₂ : H →L[BC] H)
    (hne : (bcJointApproxPointSpectrum T₁ T₂).Nonempty) (R : ℝ) :
    ∃ lam ∈ bcJointApproxPointSpectrum T₁ T₂, R < ‖lam.1‖ + ‖lam.2‖ := by
  obtain ⟨lam₀, hlam₀⟩ := hne
  rw [bcJointApproxPointSpectrum_eq_union] at hlam₀
  let c : ℂ := ((Real.sqrt 2 * (|R| + 1) : ℝ) : ℂ)
  have hc_norm : ‖c‖ = Real.sqrt 2 * (|R| + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hdiv : Real.sqrt 2 * (|R| + 1) / Real.sqrt 2 = |R| + 1 := by field_simp
  rcases hlam₀ with h1 | h2
  · let lam : BC × BC := (idem₁ lam₀.1 • e₁ + c • e₂, idem₁ lam₀.2 • e₁ + c • e₂)
    refine ⟨lam, ?_, ?_⟩
    · rw [bcJointApproxPointSpectrum_eq_union]
      left
      have hid1 : idem₁ lam.1 = idem₁ lam₀.1 := by simp [lam]
      have hid2 : idem₁ lam.2 = idem₁ lam₀.2 := by simp [lam]
      simpa [hid1, hid2] using h1
    · have hge := norm_smul_e₁_add_smul_e₂_ge_right (idem₁ lam₀.1) c
      rw [hc_norm, hdiv] at hge
      linarith [norm_nonneg lam.2, le_abs_self R]
  · let lam : BC × BC := (c • e₁ + idem₂ lam₀.1 • e₂, c • e₁ + idem₂ lam₀.2 • e₂)
    refine ⟨lam, ?_, ?_⟩
    · rw [bcJointApproxPointSpectrum_eq_union]
      right
      have hid1 : idem₂ lam.1 = idem₂ lam₀.1 := by simp [lam]
      have hid2 : idem₂ lam.2 = idem₂ lam₀.2 := by simp [lam]
      simpa [hid1, hid2] using h2
    · have hge := norm_smul_e₁_add_smul_e₂_ge_left c (idem₂ lam₀.1)
      rw [hc_norm, hdiv] at hge
      linarith [norm_nonneg lam.2, le_abs_self R]

/-- Bicomplex joint point spectrum `σ_p(T₁, T₂)` (`∃ x ≠ 0, T₁ x = λ₁ x ∧ T₂ x = λ₂ x`). -/
def bcJointPointSpectrum (T₁ T₂ : H →L[BC] H) : Set (BC × BC) :=
  { lam | ∃ x : H, x ≠ 0 ∧ T₁ x = lam.1 • x ∧ T₂ x = lam.2 • x }

omit [InnerProductSpace ℂ H] [CompleteSpace H] [IsScalarTower ℂ BC H]
  [BicomplexHilbertSpace H] in
/-- Membership characterization of `bcJointPointSpectrum`. -/
theorem mem_bcJointPointSpectrum_iff (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    lam ∈ bcJointPointSpectrum T₁ T₂ ↔
      ∃ x : H, x ≠ 0 ∧ T₁ x = lam.1 • x ∧ T₂ x = lam.2 • x := Iff.rfl

/-- Inclusion `σ_p(T₁, T₂) ⊆ σ_ap(T₁, T₂)` in the bicomplex Hilbert space `H`. -/
theorem bcJointPointSpectrum_subset_approx (T₁ T₂ : H →L[BC] H) :
    bcJointPointSpectrum T₁ T₂ ⊆ bcJointApproxPointSpectrum T₁ T₂ := by
  rintro ⟨lam₁, lam₂⟩ ⟨x, hx0, h1, h2⟩
  let u : H := (‖x‖⁻¹ : ℂ) • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx0
  have hu1 : (T₁ - lam₁ • (1 : H →L[BC] H)) u = 0 := by
    change T₁ ((‖x‖⁻¹ : ℂ) • x) - lam₁ • ((‖x‖⁻¹ : ℂ) • x) = 0
    rw [← smul_one_smul BC (‖x‖⁻¹ : ℂ) x, T₁.map_smul, smul_one_smul, h1, smul_comm lam₁,
      smul_one_smul, sub_self]
  have hu2 : (T₂ - lam₂ • (1 : H →L[BC] H)) u = 0 := by
    change T₂ ((‖x‖⁻¹ : ℂ) • x) - lam₂ • ((‖x‖⁻¹ : ℂ) • x) = 0
    rw [← smul_one_smul BC (‖x‖⁻¹ : ℂ) x, T₂.map_smul, smul_one_smul, h2, smul_comm lam₂,
      smul_one_smul, sub_self]
  exact ⟨fun _ ↦ u, fun _ ↦ hu, by simp [hu1], by simp [hu2]⟩

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Idempotent union characterization of `σ_p(T₁, T₂)`:
`σ_p(T₁, T₂) = (σ_p(T₁', T₂') e₁ + ℂ² e₂) ∪ (ℂ² e₁ + σ_p(T₁'', T₂'') e₂)`. -/
theorem bcJointPointSpectrum_eq_union (T₁ T₂ : H →L[BC] H) :
    bcJointPointSpectrum T₁ T₂ =
      { lam | ∃ mu ∈ complexJointPointSpectrum (idemOp₁ T₁) (idemOp₁ T₂), ∃ gam : ℂ × ℂ,
          lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } ∪
      { lam | ∃ mu : ℂ × ℂ, ∃ gam ∈ complexJointPointSpectrum (idemOp₂ T₁) (idemOp₂ T₂),
          lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } := by
  ext lam
  simp only [mem_bcJointPointSpectrum_iff, Set.mem_union, Set.mem_ofPred_eq,
    mem_complexJointPointSpectrum_iff]
  constructor
  · rintro ⟨x, hx0, h1, h2⟩
    have hxsplit : e₁ • x + e₂ • x = x := by rw [← add_smul, e₁_add_e₂, one_smul]
    by_cases h10 : e₁ • x = 0
    · have h20 : e₂ • x ≠ 0 := fun h2z ↦ hx0 (by rw [← hxsplit, h10, h2z, add_zero])
      right
      refine ⟨(idem₁ lam.1, idem₁ lam.2), (idem₂ lam.1, idem₂ lam.2),
        ⟨⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩,
          fun hz ↦ h20 (congrArg Subtype.val hz), Subtype.ext ?_, Subtype.ext ?_⟩,
        Prod.ext (bc_idem_decomp _) (bc_idem_decomp _)⟩
      · change T₁ (e₂ • x) = idem₂ lam.1 • (e₂ • x)
        rw [T₁.map_smul, h1, idem₂_smul_e₂_smul]
      · change T₂ (e₂ • x) = idem₂ lam.2 • (e₂ • x)
        rw [T₂.map_smul, h2, idem₂_smul_e₂_smul]
    · left
      refine ⟨(idem₁ lam.1, idem₁ lam.2),
        ⟨⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩,
          fun hz ↦ h10 (congrArg Subtype.val hz), Subtype.ext ?_, Subtype.ext ?_⟩,
        (idem₂ lam.1, idem₂ lam.2), Prod.ext (bc_idem_decomp _) (bc_idem_decomp _)⟩
      · change T₁ (e₁ • x) = idem₁ lam.1 • (e₁ • x)
        rw [T₁.map_smul, h1, idem₁_smul_e₁_smul]
      · change T₂ (e₁ • x) = idem₁ lam.2 • (e₁ • x)
        rw [T₂.map_smul, h2, idem₁_smul_e₁_smul]
  · rintro (⟨mu, ⟨u, hu0, hu1, hu2⟩, gam, hlam⟩ | ⟨mu, gam, ⟨v, hv0, hv1, hv2⟩, hlam⟩)
    · refine ⟨u.1, fun hz ↦ hu0 (Subtype.ext hz), ?_, ?_⟩
      · have he1 : idem₁ lam.1 = mu.1 := by rw [hlam]; simp
        have hT1 : T₁ u.1 = mu.1 • u.1 := congrArg Subtype.val hu1
        rw [hT1, ← he1, smul_eq_idem₁_smul_of_mem u.2 lam.1]
      · have he2 : idem₁ lam.2 = mu.2 := by rw [hlam]; simp
        have hT2 : T₂ u.1 = mu.2 • u.1 := congrArg Subtype.val hu2
        rw [hT2, ← he2, smul_eq_idem₁_smul_of_mem u.2 lam.2]
    · refine ⟨v.1, fun hz ↦ hv0 (Subtype.ext hz), ?_, ?_⟩
      · have he1 : idem₂ lam.1 = gam.1 := by rw [hlam]; simp
        have hT1 : T₁ v.1 = gam.1 • v.1 := congrArg Subtype.val hv1
        rw [hT1, ← he1, smul_eq_idem₂_smul_of_mem v.2 lam.1]
      · have he2 : idem₂ lam.2 = gam.2 := by rw [hlam]; simp
        have hT2 : T₂ v.1 = gam.2 • v.1 := congrArg Subtype.val hv2
        rw [hT2, ← he2, smul_eq_idem₂_smul_of_mem v.2 lam.2]

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Unboundedness of `bcJointPointSpectrum` whenever it is nonempty. -/
theorem bcJointPointSpectrum_unbounded (T₁ T₂ : H →L[BC] H)
    (hne : (bcJointPointSpectrum T₁ T₂).Nonempty) (R : ℝ) :
    ∃ lam ∈ bcJointPointSpectrum T₁ T₂, R < ‖lam.1‖ + ‖lam.2‖ := by
  obtain ⟨lam₀, hlam₀⟩ := hne
  rw [bcJointPointSpectrum_eq_union] at hlam₀
  let c : ℂ := ((Real.sqrt 2 * (|R| + 1) : ℝ) : ℂ)
  have hc_norm : ‖c‖ = Real.sqrt 2 * (|R| + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hdiv : Real.sqrt 2 * (|R| + 1) / Real.sqrt 2 = |R| + 1 := by field_simp
  rcases hlam₀ with ⟨mu, hmu, gam₀, _⟩ | ⟨mu₀, gam, hgam, _⟩
  · let lam : BC × BC := (mu.1 • e₁ + c • e₂, mu.2 • e₁ + c • e₂)
    refine ⟨lam, ?_, ?_⟩
    · rw [bcJointPointSpectrum_eq_union]
      exact Or.inl ⟨mu, hmu, (c, c), rfl⟩
    · have hge := norm_smul_e₁_add_smul_e₂_ge_right mu.1 c
      rw [hc_norm, hdiv] at hge
      linarith [norm_nonneg lam.2, le_abs_self R]
  · let lam : BC × BC := (c • e₁ + gam.1 • e₂, c • e₁ + gam.2 • e₂)
    refine ⟨lam, ?_, ?_⟩
    · rw [bcJointPointSpectrum_eq_union]
      exact Or.inr ⟨(c, c), gam, hgam, rfl⟩
    · have hge := norm_smul_e₁_add_smul_e₂_ge_left c gam.1
      rw [hc_norm, hdiv] at hge
      linarith [norm_nonneg lam.2, le_abs_self R]

/-- Bicomplex joint residual spectrum `σ_r(T₁, T₂)` under Dash's (1973) convention:
`{ lam | (starConj lam.1, starConj lam.2) ∈ σ_p(bcAdjoint T₁, bcAdjoint T₂) } \ σ_p(T₁, T₂)`.
-/
def bcJointResidualSpectrum (T₁ T₂ : H →L[BC] H) : Set (BC × BC) :=
  { lam | (starConj lam.1, starConj lam.2) ∈
      bcJointPointSpectrum (bcAdjoint T₁) (bcAdjoint T₂) } \
    bcJointPointSpectrum T₁ T₂

/-- Membership characterization of `bcJointResidualSpectrum`. -/
theorem mem_bcJointResidualSpectrum_iff (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    lam ∈ bcJointResidualSpectrum T₁ T₂ ↔
      (starConj lam.1, starConj lam.2) ∈ bcJointPointSpectrum (bcAdjoint T₁) (bcAdjoint T₂) ∧
        lam ∉ bcJointPointSpectrum T₁ T₂ := Iff.rfl

/-- Sharp characterization of the bicomplex joint residual spectrum under Dash's (1973) disjoint
convention:
`σ_r(T₁, T₂) = ((σ_p(T₁'*, T₂'*)^* e₁ + ℂ² e₂) ∪ (ℂ² e₁ + σ_p(T₁''*, T₂''*)^* e₂)) \ σ_p(T₁, T₂)`.
-/
theorem bcJointResidualSpectrum_eq_union_sdiff (T₁ T₂ : H →L[BC] H) :
    bcJointResidualSpectrum T₁ T₂ =
      ({ lam | ∃ mu : ℂ × ℂ,
            (star mu.1, star mu.2) ∈
              complexJointPointSpectrum (idemOp₁ T₁).adjoint (idemOp₁ T₂).adjoint ∧
            ∃ gam : ℂ × ℂ, lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } ∪
        { lam | ∃ mu : ℂ × ℂ, ∃ gam : ℂ × ℂ,
            (star gam.1, star gam.2) ∈
              complexJointPointSpectrum (idemOp₂ T₁).adjoint (idemOp₂ T₂).adjoint ∧
            lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) }) \
        bcJointPointSpectrum T₁ T₂ := by
  ext lam
  simp only [mem_bcJointResidualSpectrum_iff, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq]
  refine and_congr_left fun _ ↦ ?_
  rw [bcJointPointSpectrum_eq_union, idemOp₁_bcAdjoint, idemOp₁_bcAdjoint, idemOp₂_bcAdjoint,
    idemOp₂_bcAdjoint]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨mu, hmu, gam, hlam⟩ | ⟨mu, gam, hgam, hlam⟩)
    · left
      have hs : lam = ((star mu.1) • e₁ + (star gam.1) • e₂,
          (star mu.2) • e₁ + (star gam.2) • e₂) := by
        have hfst := congrArg (fun p : BC × BC ↦ starConj p.1) hlam
        have hsnd := congrArg (fun p : BC × BC ↦ starConj p.2) hlam
        simp only [starConj_involutive, map_add, starConj_complex_smul, starConj_e₁,
          starConj_e₂] at hfst hsnd
        exact Prod.ext hfst hsnd
      refine ⟨(star mu.1, star mu.2), ?_, (star gam.1, star gam.2), hs⟩
      simpa [star_star] using hmu
    · right
      have hs : lam = ((star mu.1) • e₁ + (star gam.1) • e₂,
          (star mu.2) • e₁ + (star gam.2) • e₂) := by
        have hfst := congrArg (fun p : BC × BC ↦ starConj p.1) hlam
        have hsnd := congrArg (fun p : BC × BC ↦ starConj p.2) hlam
        simp only [starConj_involutive, map_add, starConj_complex_smul, starConj_e₁,
          starConj_e₂] at hfst hsnd
        exact Prod.ext hfst hsnd
      refine ⟨(star mu.1, star mu.2), (star gam.1, star gam.2), ?_, hs⟩
      simpa [star_star] using hgam
  · rintro (⟨mu, hmu, gam, rfl⟩ | ⟨mu, gam, hgam, rfl⟩)
    · left
      refine ⟨(star mu.1, star mu.2), hmu, (star gam.1, star gam.2), ?_⟩
      simp [starConj_complex_smul]
    · right
      refine ⟨(star mu.1, star mu.2), (star gam.1, star gam.2), hgam, ?_⟩
      simp [starConj_complex_smul]

/-- Unboundedness of `bcJointResidualSpectrum` whenever it is nonempty. -/
theorem bcJointResidualSpectrum_unbounded (T₁ T₂ : H →L[BC] H)
    (hne : (bcJointResidualSpectrum T₁ T₂).Nonempty) (R : ℝ) :
    ∃ lam ∈ bcJointResidualSpectrum T₁ T₂, R < ‖lam.1‖ + ‖lam.2‖ := by
  obtain ⟨lam₀, hlam₀⟩ := hne
  rw [mem_bcJointResidualSpectrum_iff] at hlam₀
  obtain ⟨hstar, hnot⟩ := hlam₀
  have hnot_comp := hnot
  rw [bcJointPointSpectrum_eq_union] at hnot_comp
  let m₁ := ‖idemOp₁ T₁‖
  let m₂ := ‖idemOp₂ T₁‖
  let c₀ : ℝ := max (Real.sqrt 2 * (|R| + 1)) (max m₁ m₂ + 1)
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c : ℂ := (c₀ : ℂ)
  have hc_norm : ‖c‖ = c₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀_pos]
  have hge_R : |R| + 1 ≤ ‖c‖ / Real.sqrt 2 := by
    rw [hc_norm, le_div_iff₀ (by positivity), mul_comm]
    exact le_max_left _ _
  have hc_gt1 : m₁ < ‖c‖ := by
    rw [hc_norm]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left m₁ m₂) (lt_add_one _)) (le_max_right _ _)
  have hc_gt2 : m₂ < ‖c‖ := by
    rw [hc_norm]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right m₁ m₂) (lt_add_one _)) (le_max_right _ _)
  have hstar_comp := hstar
  rw [bcJointPointSpectrum_eq_union] at hstar_comp
  rcases hstar_comp with ⟨mu, hmu, gam, hlam⟩ | ⟨mu, gam, hgam, hlam⟩
  · have hmu1 : idem₁ (starConj lam₀.1) = mu.1 := by
      have h1 : starConj lam₀.1 = mu.1 • e₁ + gam.1 • e₂ := congrArg Prod.fst hlam
      rw [h1]; simp
    have hmu2 : idem₁ (starConj lam₀.2) = mu.2 := by
      have h2 : starConj lam₀.2 = mu.2 • e₁ + gam.2 • e₂ := congrArg Prod.snd hlam
      rw [h2]; simp
    let lam : BC × BC := (idem₁ lam₀.1 • e₁ + c • e₂, idem₁ lam₀.2 • e₁ + c • e₂)
    refine ⟨lam, ?_, ?_⟩
    · rw [mem_bcJointResidualSpectrum_iff]
      refine ⟨?_, ?_⟩
      · rw [bcJointPointSpectrum_eq_union]
        left
        refine ⟨mu, hmu, (star c, star c), Prod.ext ?_ ?_⟩
        · simp [lam, starConj_complex_smul, ← hmu1]
        · simp [lam, starConj_complex_smul, ← hmu2]
      · rw [bcJointPointSpectrum_eq_union]
        rintro (⟨mu', hmu', gam', hlam'⟩ | ⟨mu', gam', hgam', hlam'⟩)
        · apply hnot_comp
          left
          refine ⟨mu', hmu', (idem₂ lam₀.1, idem₂ lam₀.2), ?_⟩
          have h1 : idem₁ lam₀.1 = mu'.1 := by
            have := congrArg idem₁ (congrArg Prod.fst hlam')
            simpa [lam] using this
          have h2 : idem₁ lam₀.2 = mu'.2 := by
            have := congrArg idem₁ (congrArg Prod.snd hlam')
            simpa [lam] using this
          ext1 <;> [rw [← h1]; rw [← h2]] <;> exact bc_idem_decomp _
        · have hc_eq : c = gam'.1 := by
            have := congrArg idem₂ (congrArg Prod.fst hlam')
            simpa [lam] using this
          obtain ⟨v, hv0, hv1, -⟩ := hgam'
          rw [← hc_eq] at hv1
          have hvnz : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have hle : ‖c‖ * ‖v‖ ≤ m₂ * ‖v‖ := by
            calc ‖c‖ * ‖v‖ = ‖c • v‖ := (norm_smul c v).symm
              _ = ‖idemOp₂ T₁ v‖ := by rw [hv1]
              _ ≤ ‖idemOp₂ T₁‖ * ‖v‖ := (idemOp₂ T₁).le_opNorm v
          have hcle : ‖c‖ ≤ m₂ := (mul_le_mul_iff_left₀ hvnz).mp hle
          exact absurd hcle (not_le_of_gt hc_gt2)
    · have hge := norm_smul_e₁_add_smul_e₂_ge_right (idem₁ lam₀.1) c
      linarith [norm_nonneg lam.2, le_abs_self R]
  · have hgam1 : idem₂ (starConj lam₀.1) = gam.1 := by
      have h1 : starConj lam₀.1 = mu.1 • e₁ + gam.1 • e₂ := congrArg Prod.fst hlam
      rw [h1]; simp
    have hgam2 : idem₂ (starConj lam₀.2) = gam.2 := by
      have h2 : starConj lam₀.2 = mu.2 • e₁ + gam.2 • e₂ := congrArg Prod.snd hlam
      rw [h2]; simp
    let lam : BC × BC := (c • e₁ + idem₂ lam₀.1 • e₂, c • e₁ + idem₂ lam₀.2 • e₂)
    refine ⟨lam, ?_, ?_⟩
    · rw [mem_bcJointResidualSpectrum_iff]
      refine ⟨?_, ?_⟩
      · rw [bcJointPointSpectrum_eq_union]
        right
        refine ⟨(star c, star c), gam, hgam, Prod.ext ?_ ?_⟩
        · simp [lam, starConj_complex_smul, ← hgam1]
        · simp [lam, starConj_complex_smul, ← hgam2]
      · rw [bcJointPointSpectrum_eq_union]
        rintro (⟨mu', hmu', gam', hlam'⟩ | ⟨mu', gam', hgam', hlam'⟩)
        · have hc_eq : c = mu'.1 := by
            have := congrArg idem₁ (congrArg Prod.fst hlam')
            simpa [lam] using this
          obtain ⟨u, hu0, hu1, -⟩ := hmu'
          rw [← hc_eq] at hu1
          have hunz : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          have hle : ‖c‖ * ‖u‖ ≤ m₁ * ‖u‖ := by
            calc ‖c‖ * ‖u‖ = ‖c • u‖ := (norm_smul c u).symm
              _ = ‖idemOp₁ T₁ u‖ := by rw [hu1]
              _ ≤ ‖idemOp₁ T₁‖ * ‖u‖ := (idemOp₁ T₁).le_opNorm u
          have hcle : ‖c‖ ≤ m₁ := (mul_le_mul_iff_left₀ hunz).mp hle
          exact absurd hcle (not_le_of_gt hc_gt1)
        · apply hnot_comp
          right
          refine ⟨(idem₁ lam₀.1, idem₁ lam₀.2), gam', hgam', ?_⟩
          have h1 : idem₂ lam₀.1 = gam'.1 := by
            have := congrArg idem₂ (congrArg Prod.fst hlam')
            simpa [lam] using this
          have h2 : idem₂ lam₀.2 = gam'.2 := by
            have := congrArg idem₂ (congrArg Prod.snd hlam')
            simpa [lam] using this
          ext1 <;> [rw [← h1]; rw [← h2]] <;> exact bc_idem_decomp _
    · have hge := norm_smul_e₁_add_smul_e₂_ge_left c (idem₂ lam₀.1)
      linarith [norm_nonneg lam.2, le_abs_self R]

/-- Dash's (1973) residual spectrum equivalence on a bicomplex Hilbert space:
`λ ∈ σ_r(T₁, T₂)` iff the joint range `(T₁ - λ₁ I)(H) + (T₂ - λ₂ I)(H)` is not dense in `H` and
`λ ∉ σ_p(T₁, T₂)`. -/
theorem mem_bcJointResidualSpectrum_iff_not_dense_range (T₁ T₂ : H →L[BC] H) (lam : BC × BC) :
    lam ∈ bcJointResidualSpectrum T₁ T₂ ↔
      (LinearMap.range ((T₁ - lam.1 • (1 : H →L[BC] H)).restrictScalars ℂ).toLinearMap ⊔
        LinearMap.range
          ((T₂ - lam.2 • (1 : H →L[BC] H)).restrictScalars ℂ).toLinearMap).topologicalClosure ≠
          ⊤ ∧
      lam ∉ bcJointPointSpectrum T₁ T₂ := by
  have hadj : ∀ (T : H →L[BC] H) (z : BC),
      ((T - z • (1 : H →L[BC] H)).restrictScalars ℂ).adjoint =
        (bcAdjoint T - starConj z • (1 : H →L[BC] H)).restrictScalars ℂ := by
    intro T z
    rw [← restrictScalars_bcAdjoint, bcAdjoint_sub, bcAdjoint_smul, bcAdjoint_one]
  rw [mem_bcJointResidualSpectrum_iff, not_topologicalClosure_range_sup_eq_top_iff,
    mem_bcJointPointSpectrum_iff]
  refine and_congr_left fun _ ↦ ?_
  simp only [hadj, coe_restrictScalars', sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]

end BicomplexJointSpectra

end Papers.arxiv_2409_09038

end
