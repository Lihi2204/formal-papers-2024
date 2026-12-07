module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.Coboundary

/-!
# Coboundary Coalgebra and Bialgebra Characterizations

Formalization of Section 7 (Part 1b: coalgebra/bialgebra characterizations for coboundary
comultiplication `coboundaryComul r` and `LRYBE` corollaries) of E. Barreiro, S. Benayadi, and
C. Rizzo (`arXiv:2409.00390v2`, `main.tex` lines `1622–2048`) under
standard Lean axioms.

## Main declarations

- **Proposition 7.1 (`pro: nearly coass coalg`, `main.tex:1622`)**:
  `isNearlyCoassociative_coboundaryComul_iff`, `coboundaryComul_nearlyAssoc_cancel`,
  `isNearlyCoassociative_coboundaryComul_iff_of_isNearlyAssociative`,
  `coboundaryComul_assoc_rTensor_sub_cyclicPermRight_symm_lTensor`,
  `printedCoboundaryNearlyCoassoc_iff_unrepaired`.
- **Proposition 7.3 (`pro: L-coalg, R-coalg r-matrices`, `main.tex:1717–1719`)**:
  `isLCoalgebra_coboundaryComul_iff`, `isRCoalgebra_coboundaryComul_iff`.
- **Theorem 7.10 (`teo: coboundary NALR-algebra`, `main.tex:1857`)**:
  `isNearlyAssociativeBialgebra_coboundaryComul_iff_nearlyCoassoc`,
  `isNearlyAssociativeBialgebra_coboundaryComul_iff`.
- **Corollaries 7.16–7.17 (`main.tex:2021, 2027`)**:
  `IsLRYBESolution.isLRCoalgebra_coboundaryComul`,
  `IsLRYBESolution.isNearlyAssociativeBialgebra_coboundaryComul_iff`.

## Formalization Notes

- **Nearly coassociative operator equation (`main.tex:1625, 1863, 2031`)**: printed using `ξ`
  (`(TensorProduct.cyclicPermRight R A).symm`, captured by `PrintedCoboundaryNearlyCoassoc`) instead
  of `ξ⁻¹`; repaired in `isNearlyCoassociative_coboundaryComul_iff`,
  `isNearlyAssociativeBialgebra_coboundaryComul_iff`, and
  `IsLRYBESolution.isNearlyAssociativeBialgebra_coboundaryComul_iff` (Prop 7.1, Thm 7.10, and
  Cor 7.17).
- **Missing `NAL`-algebra hypothesis (`main.tex:2021`)**:
  `IsLRYBESolution.isLRCoalgebra_coboundaryComul` (Cor 7.16) adds `[IsNALAlgebra A]`.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

section TensorModuleHelpers

variable {R A P : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma eq_of_bilin_tmul [AddCommMonoid P] [Module R P]
    (B₁ B₂ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] P)
    (h : ∀ a b c d : A, B₁ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = B₂ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d))
    (s t : A ⊗[R] A) : B₁ s t = B₂ s t :=
  LinearMap.congr_fun (LinearMap.congr_fun
    (TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun c d ↦ h a b c d) s) t

private lemma bilin_four_eq [AddCommMonoid P] [Module R P]
    (L : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] P) (M : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) →ₗ[R] P)
    (h : ∀ a b c d : A, L (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = M ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)))
    (r s : A ⊗[R] A) : L r s = M (r ⊗ₜ[R] s) :=
  eq_of_bilin_tmul L (TensorProduct.curry M) h r s

private lemma bilin_comm_left [AddCommGroup P] [Module R P]
    (B : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] P) {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (s : A ⊗[R] A) :
    B (TensorProduct.comm R A A r) s = -B r s := by
  rw [eq_neg_of_add_eq_zero_right hr, map_neg, LinearMap.neg_apply]

private lemma bilin_comm_right [AddCommGroup P] [Module R P]
    (B : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] P) (r : A ⊗[R] A) {s : A ⊗[R] A}
    (hs : s + TensorProduct.comm R A A s = 0) : B r (TensorProduct.comm R A A s) = -B r s := by
  rw [eq_neg_of_add_eq_zero_right hs, map_neg]

private lemma leftComm_leftComm (t : A ⊗[R] (A ⊗[R] A)) :
    TensorProduct.leftComm R A A A (TensorProduct.leftComm R A A A t) = t :=
  LinearMap.congr_fun (show (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ
    (TensorProduct.leftComm R A A A).toLinearMap = LinearMap.id from
      TensorProduct.ext_threefold' fun _ _ _ ↦ rfl) t

private lemma lTensor_comm_lTensor_comm (t : A ⊗[R] (A ⊗[R] A)) :
    (TensorProduct.comm R A A).toLinearMap.lTensor A
      ((TensorProduct.comm R A A).toLinearMap.lTensor A t) = t :=
  LinearMap.congr_fun (show (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
    (TensorProduct.comm R A A).toLinearMap.lTensor A = LinearMap.id from
      TensorProduct.ext_threefold' fun _ _ _ ↦ by simp) t

private lemma inv_two_smul_eq_zero [Invertible (2 : R)] {w : A ⊗[R] A} (h : (2 : R) • w = 0) :
    w = 0 := by
  have h' := congrArg (⅟(2 : R) • ·) h
  rwa [smul_smul, invOf_mul_self, one_smul, smul_zero] at h'

end TensorModuleHelpers

/-! ### Coboundary coalgebra and bialgebra criteria -/

section CoboundaryCriteria

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private def iterAssocRight (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.mk₂ R (fun s t ↦ TensorProduct.assoc R A A A ((coboundaryComul s).rTensor A
    (coboundaryComul t x))) (fun _ _ _ ↦ by simp [coboundaryComul_add, LinearMap.rTensor_add])
    (fun _ _ _ ↦ by simp [coboundaryComul_smul, LinearMap.rTensor_smul])
    (fun _ _ _ ↦ by simp [coboundaryComul_add]) (fun _ _ _ ↦ by simp [coboundaryComul_smul])

private def iterLeft (x : A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.mk₂ R (fun s t ↦ (coboundaryComul s).lTensor A (coboundaryComul t x))
    (fun _ _ _ ↦ by simp [coboundaryComul_add, LinearMap.lTensor_add])
    (fun _ _ _ ↦ by simp [coboundaryComul_smul, LinearMap.lTensor_smul])
    (fun _ _ _ ↦ by simp [coboundaryComul_add]) (fun _ _ _ ↦ by simp [coboundaryComul_smul])

private def coboundaryLinear : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A where
  toFun := coboundaryComul; map_add' := coboundaryComul_add; map_smul' := coboundaryComul_smul

/-- **Proposition 7.1** (`pro: nearly coass coalg`, `main.tex:1622`, repaired with `ξ⁻¹`):
`(A, coboundaryComul r)` is nearly coassociative iff the repaired `ξ⁻¹` operator equation on
`r ⊗ₜ[R] r` holds for all `x : A`. -/
theorem isNearlyCoassociative_coboundaryComul_iff (r : A ⊗[R] A) :
    IsNearlyCoassociative (coboundaryComul r) ↔
      ∀ x : A, (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A).rTensor (A ⊗[R] A) -
            TensorProduct.map (LinearMap.mul' R A) ((LinearMap.mulRight R x).lTensor A))
            (fourIdShift R A (r ⊗ₜ[R] r)) -
          (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).lTensor A).rTensor A).lTensor A -
            (TensorProduct.map (LinearMap.mul' R A) (LinearMap.mulRight R x)).lTensor A)
            (fourMidAssoc R A (r ⊗ₜ[R] r))) =
        TensorProduct.cyclicPermRight R A
          (((TensorProduct.map (LinearMap.mulLeft R x) ((LinearMap.mul' R A).rTensor A) -
              ((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).rTensor A).rTensor A).lTensor A)
                (fourMidAssoc R A (r ⊗ₜ[R] r))) -
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              (TensorProduct.map ((LinearMap.mulLeft R x).rTensor A) (LinearMap.mul' R A) -
                (LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).lTensor A).lTensor (A ⊗[R] A)))
                (fourIdShift R A (r ⊗ₜ[R] r))) := by
  rw [isNearlyCoassociative_iff, LinearMap.ext_iff]; refine forall_congr' fun x ↦ ?_
  let M₁ : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    ((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A).rTensor (A ⊗[R] A) -
      TensorProduct.map (LinearMap.mul' R A) ((LinearMap.mulRight R x).lTensor A)) ∘ₗ
        fourIdShift R A - (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).lTensor A).rTensor
      A).lTensor A - (TensorProduct.map (LinearMap.mul' R A) (LinearMap.mulRight R x)).lTensor A)
        ∘ₗ fourMidAssoc R A ∘ₗ (TensorProduct.comm R (A ⊗[R] A) (A ⊗[R] A)).toLinearMap
  let M₂ : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    (TensorProduct.map (LinearMap.mulLeft R x) ((LinearMap.mul' R A).rTensor A) -
      ((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).rTensor A).rTensor A).lTensor A) ∘ₗ
        fourMidAssoc R A - (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (TensorProduct.map
      ((LinearMap.mulLeft R x).rTensor A) (LinearMap.mul' R A) - (LinearMap.mul' R A ∘ₗ
      (LinearMap.mulRight R x).lTensor A).lTensor (A ⊗[R] A)) ∘ₗ fourIdShift R A
  have hL := bilin_four_eq (iterAssocRight x).flip M₁ (fun a b c d ↦ by
    simp only [iterAssocRight, M₁, LinearMap.flip_apply, LinearMap.mk₂_apply, coboundaryComul_tmul,
      map_sub, LinearMap.rTensor_tmul, TensorProduct.sub_tmul, TensorProduct.assoc_tmul,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, fourIdShift_tmul, fourMidAssoc_tmul, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply]; abel) r r
  have hR := bilin_four_eq (iterLeft x).flip M₂ (fun a b c d ↦ by
    simp only [iterLeft, M₂, LinearMap.flip_apply, LinearMap.mk₂_apply, coboundaryComul_tmul,
      map_sub, LinearMap.lTensor_tmul, TensorProduct.tmul_sub, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fourMidAssoc_tmul, fourIdShift_tmul,
      TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.rTensor_tmul,
      LinearMap.mulRight_apply, LinearMap.mul'_apply, TensorProduct.assoc_tmul]; abel) r r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change iterAssocRight x r r = TensorProduct.cyclicPermRight R A (iterLeft x r r) ↔ _
  change (iterAssocRight x).flip r r = M₁ (r ⊗ₜ[R] r) at hL
  change (iterLeft x).flip r r = M₂ (r ⊗ₜ[R] r) at hR
  simp only [LinearMap.flip_apply] at hL hR; rw [hL, hR]
  simp only [M₁, M₂, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul]

/-- Cancellation lemma (`pro: nearly coass coalg`) when `A` is nearly associative and `r` is
skew-symmetric: the `((x * aᵢ) * aⱼ) ⊗ₜ bⱼ ⊗ₜ bᵢ` and `(bⱼ * (bᵢ * x)) ⊗ₜ aᵢ ⊗ₜ aⱼ` terms
cancel identically. -/
theorem coboundaryComul_nearlyAssoc_cancel [IsNearlyAssociative A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x : A) :
    ((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A).rTensor (A ⊗[R] A))
        (fourIdShift R A (r ⊗ₜ[R] r)) =
      TensorProduct.cyclicPermRight R A ((TensorProduct.assoc R A A A)
        (((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).lTensor A).lTensor (A ⊗[R] A))
          (fourIdShift R A (r ⊗ₜ[R] r)))) := by
  let T₁ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := TensorProduct.curry
    (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A).rTensor (A ⊗[R] A)) ∘ₗ
      fourIdShift R A)
  let T₂ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := TensorProduct.curry
    ((TensorProduct.cyclicPermRight R A).toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
      ((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).lTensor A).lTensor (A ⊗[R] A)) ∘ₗ
      fourIdShift R A)
  have hswap : T₂ (TensorProduct.comm R A A r) (TensorProduct.comm R A A r) = T₁ r r :=
    eq_of_bilin_tmul ((T₂.comp (TensorProduct.comm R A A).toLinearMap).compl₂
      (TensorProduct.comm R A A).toLinearMap) T₁.flip (fun a b c d ↦ by
      simp only [T₁, T₂, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.flip_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.curry_apply,
        fourIdShift_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, LinearMap.mul'_apply, TensorProduct.assoc_tmul,
        TensorProduct.cyclicPermRight_tmul]
      rw [IsNearlyAssociative.nearly_assoc x c a]) r r
  rw [bilin_comm_left T₂ hr, bilin_comm_right T₂ r hr, neg_neg] at hswap
  exact hswap.symm

/-- Reduced coboundary nearly coassociativity criterion when `A` is nearly associative and `r` is
skew-symmetric. -/
theorem isNearlyCoassociative_coboundaryComul_iff_of_isNearlyAssociative [IsNearlyAssociative A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsNearlyCoassociative (coboundaryComul r) ↔
      ∀ x : A, (-TensorProduct.map (LinearMap.mul' R A) ((LinearMap.mulRight R x).lTensor A)
            (fourIdShift R A (r ⊗ₜ[R] r)) -
          (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).lTensor A).rTensor A).lTensor A -
            (TensorProduct.map (LinearMap.mul' R A) (LinearMap.mulRight R x)).lTensor A)
            (fourMidAssoc R A (r ⊗ₜ[R] r))) =
        TensorProduct.cyclicPermRight R A
          (((TensorProduct.map (LinearMap.mulLeft R x) ((LinearMap.mul' R A).rTensor A) -
              ((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).rTensor A).rTensor A).lTensor A)
                (fourMidAssoc R A (r ⊗ₜ[R] r))) -
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              TensorProduct.map ((LinearMap.mulLeft R x).rTensor A) (LinearMap.mul' R A))
                (fourIdShift R A (r ⊗ₜ[R] r))) := by
  rw [isNearlyCoassociative_coboundaryComul_iff]
  refine forall_congr' fun x ↦ ?_
  have hcan := coboundaryComul_nearlyAssoc_cancel hr x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    map_sub] at hcan ⊢
  set t1 := ((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A).rTensor (A ⊗[R] A))
    (fourIdShift R A (r ⊗ₜ[R] r))
  set t2 := TensorProduct.map (LinearMap.mul' R A) ((LinearMap.mulRight R x).lTensor A)
    (fourIdShift R A (r ⊗ₜ[R] r))
  set t3 := ((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).lTensor A).rTensor A).lTensor A
    (fourMidAssoc R A (r ⊗ₜ[R] r))
  set t4 := (TensorProduct.map (LinearMap.mul' R A) (LinearMap.mulRight R x)).lTensor A
    (fourMidAssoc R A (r ⊗ₜ[R] r))
  set s1 := TensorProduct.cyclicPermRight R A
    (TensorProduct.map (LinearMap.mulLeft R x) ((LinearMap.mul' R A).rTensor A)
      (fourMidAssoc R A (r ⊗ₜ[R] r)))
  set s2 := TensorProduct.cyclicPermRight R A
    (((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).rTensor A).rTensor A).lTensor A
      (fourMidAssoc R A (r ⊗ₜ[R] r)))
  set s3 := TensorProduct.cyclicPermRight R A
    ((TensorProduct.assoc R A A A)
      (TensorProduct.map ((LinearMap.mulLeft R x).rTensor A) (LinearMap.mul' R A)
        (fourIdShift R A (r ⊗ₜ[R] r))))
  set s4 := TensorProduct.cyclicPermRight R A
    ((TensorProduct.assoc R A A A)
      (((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).lTensor A).lTensor (A ⊗[R] A))
        (fourIdShift R A (r ⊗ₜ[R] r))))
  change t1 - t2 - (t3 - t4) = s1 - s2 - (s3 - s4) ↔ -t2 - (t3 - t4) = s1 - s2 - s3
  change t1 = s4 at hcan
  rw [hcan]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> (rw [← sub_eq_zero] at h ⊢; rw [← h]; abel)

/-- Expansion of the unrepaired difference `(assoc ∘ (Δ_r ⊗ id) ∘ Δ_r - ξ ∘ (id ⊗ Δ_r) ∘ Δ_r)(x)`
for skew-symmetric `r` in terms of `adLinear R x` on `r ⊗ₜ[R] r` (`main.tex:1652–1680`). -/
theorem coboundaryComul_assoc_rTensor_sub_cyclicPermRight_symm_lTensor
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x : A) :
    (TensorProduct.assoc R A A A) ((coboundaryComul r).rTensor A (coboundaryComul r x)) -
        (TensorProduct.cyclicPermRight R A).symm ((coboundaryComul r).lTensor A
          (coboundaryComul r x)) =
      ((LinearMap.mul' R A ∘ₗ (adLinear R x).rTensor A).rTensor (A ⊗[R] A) +
          TensorProduct.map (LinearMap.mul' R A) ((adLinear R x).lTensor A))
          (fourIdShift R A (r ⊗ₜ[R] r)) -
        (((LinearMap.mul' R A ∘ₗ (adLinear R x).lTensor A).rTensor A).lTensor A +
          (TensorProduct.map (LinearMap.mul' R A) (adLinear R x)).lTensor A)
          (fourMidAssoc R A (r ⊗ₜ[R] r)) := by
  let L : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := (iterAssocRight x).flip +
    ((iterLeft x).flip.comp (TensorProduct.comm R A A).toLinearMap).compr₂
      (TensorProduct.cyclicPermRight R A).symm
  let M : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    ((LinearMap.mul' R A ∘ₗ (adLinear R x).rTensor A).rTensor (A ⊗[R] A) +
      TensorProduct.map (LinearMap.mul' R A) ((adLinear R x).lTensor A)) ∘ₗ fourIdShift R A -
    (((LinearMap.mul' R A ∘ₗ (adLinear R x).lTensor A).rTensor A).lTensor A +
      (TensorProduct.map (LinearMap.mul' R A) (adLinear R x)).lTensor A) ∘ₗ fourMidAssoc R A ∘ₗ
        (TensorProduct.comm R (A ⊗[R] A) (A ⊗[R] A)).toLinearMap
  have hspec := bilin_four_eq L M (fun a b c d ↦ by
    simp only [L, M, iterAssocRight, iterLeft, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.mk₂_apply,
      LinearEquiv.coe_toLinearMap, coboundaryComul_tmul, TensorProduct.comm_tmul, map_sub,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.cyclicPermRight_symm_tmul, fourIdShift_tmul, fourMidAssoc_tmul,
      TensorProduct.map_tmul, adLinear_apply, LinearMap.mul'_apply, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]; abel) r r
  simpa only [L, M, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.mk₂_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul, eq_neg_of_add_eq_zero_right hr, coboundaryComul_neg,
    LinearMap.neg_apply, map_neg, ← sub_eq_add_neg, iterAssocRight, iterLeft] using hspec

/-- For skew-symmetric `r`, `PrintedCoboundaryNearlyCoassoc r` coincides with
`UnrepairedNearlyCoassoc (coboundaryComul r)`. -/
theorem printedCoboundaryNearlyCoassoc_iff_unrepaired
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    PrintedCoboundaryNearlyCoassoc r ↔ UnrepairedNearlyCoassoc (coboundaryComul r) := by
  rw [printedCoboundaryNearlyCoassoc_iff, unrepairedNearlyCoassoc_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  conv_rhs =>
    rw [← sub_eq_zero, coboundaryComul_assoc_rTensor_sub_cyclicPermRight_symm_lTensor hr x]

private lemma coboundaryComul_lTensor_sub_leftComm_eq [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x : A) :
    (coboundaryComul r).lTensor A (coboundaryComul r x) -
        TensorProduct.leftComm R A A A ((coboundaryComul r).lTensor A (coboundaryComul r x)) =
      ((LinearMap.mulLeft R x).rTensor (A ⊗[R] A) - (TensorProduct.leftComm R A A A).toLinearMap
        ∘ₗ (LinearMap.mulLeft R x).rTensor (A ⊗[R] A)) (lrYBETensor R A r) := by
  let L₁₂ := (leg12Mul23 R A).flip.compr₂ ((LinearMap.mulLeft R x).rTensor (A ⊗[R] A))
  let L₂₃ := (leg23Mul13 R A).compr₂ ((LinearMap.mulLeft R x).rTensor (A ⊗[R] A))
  let L₁₃ := (leg13Mul12 R A).compr₂ ((LinearMap.mulLeft R x).rTensor (A ⊗[R] A))
  let T₄ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := TensorProduct.curry
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ TensorProduct.map
      (TensorProduct.comm R A A).toLinearMap (LinearMap.mul' R A ∘ₗ
        (LinearMap.mulRight R x).lTensor A) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)
  have hT₄ : TensorProduct.leftComm R A A A (T₄ r r) = T₄ r r := eq_of_bilin_tmul
    (T₄.compr₂ (TensorProduct.leftComm R A A A).toLinearMap) T₄.flip (fun a b c d ↦ by
      simp only [T₄, LinearMap.compr₂_apply, LinearMap.flip_apply, TensorProduct.curry_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        LinearMap.mulRight_apply, LinearMap.mul'_apply, TensorProduct.assoc_tmul,
        TensorProduct.leftComm_tmul]; rw [IsLAlgebra.left_comm_mul b d x]) r r
  have hL : (coboundaryComul r).lTensor A (coboundaryComul r x) = L₁₂ r r - L₂₃ r r -
      TensorProduct.leftComm R A A A (L₁₃ r (TensorProduct.comm R A A r)) + T₄ r r :=
    eq_of_bilin_tmul (iterLeft x) (L₁₂ - L₂₃ - (L₁₃.compl₂
      (TensorProduct.comm R A A).toLinearMap).compr₂ (TensorProduct.leftComm R A A A).toLinearMap +
      T₄) (fun a b c d ↦ by
      simp only [iterLeft, L₁₂, L₂₃, L₁₃, T₄, coboundaryComul_tmul, map_sub, LinearMap.lTensor_tmul,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
        LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mk₂_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, leg12Mul23_tmul, leg23Mul13_tmul,
        leg13Mul12_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
        TensorProduct.leftComm_tmul, TensorProduct.curry_apply, TensorProduct.map_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mulRight_apply, LinearMap.mul'_apply,
        TensorProduct.assoc_tmul, TensorProduct.tmul_sub]
      rw [IsNearlyAssociative.nearly_assoc d x a]; abel) r r
  rw [hL, bilin_comm_right L₁₃ r hr, map_neg, sub_neg_eq_add]
  simp only [L₁₂, L₂₃, L₁₃, LinearMap.compr₂_apply, LinearMap.flip_apply, map_add, map_sub,
    lrYBETensor_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    leftComm_leftComm, hT₄]; abel

private lemma coboundaryComul_assoc_rTensor_sub_lTensor_comm_eq [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x : A) :
    (TensorProduct.assoc R A A A) ((coboundaryComul r).rTensor A (coboundaryComul r x)) -
        (TensorProduct.comm R A A).toLinearMap.lTensor A
          ((TensorProduct.assoc R A A A) ((coboundaryComul r).rTensor A (coboundaryComul r x))) =
      (((LinearMap.mulRight R x).lTensor A).lTensor A -
        (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
          ((LinearMap.mulRight R x).lTensor A).lTensor A) (lrYBETensor R A r) := by
  let R₁₂ := (leg12Mul23 R A).compr₂ (((LinearMap.mulRight R x).lTensor A).lTensor A)
  let R₁₃ := (leg13Mul12 R A).flip.compr₂ (((LinearMap.mulRight R x).lTensor A).lTensor A)
  let R₂₃ := (leg23Mul13 R A).flip.compr₂ (((LinearMap.mulRight R x).lTensor A).lTensor A)
  let S₁ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := TensorProduct.curry
    (TensorProduct.map (LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A ∘ₗ
      (TensorProduct.comm R A A).toLinearMap) LinearMap.id ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)
  have hS₁ : (TensorProduct.comm R A A).toLinearMap.lTensor A (S₁ r r) = S₁ r r := eq_of_bilin_tmul
    (S₁.compr₂ ((TensorProduct.comm R A A).toLinearMap.lTensor A)) S₁.flip (fun a b c d ↦ by
      simp only [S₁, LinearMap.compr₂_apply, LinearMap.flip_apply, TensorProduct.curry_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, LinearMap.mul'_apply, LinearMap.id_apply]
      have hr_alg : IsRAlgebra A := IsNALAlgebra.toIsRAlgebra
      rw [hr_alg.right_comm_mul x c a]) r r
  have hR : (TensorProduct.assoc R A A A) ((coboundaryComul r).rTensor A (coboundaryComul r x)) =
      S₁ r r - (TensorProduct.comm R A A).toLinearMap.lTensor A (R₂₃ r (TensorProduct.comm R A A r))
        - R₁₃ r r + R₁₂ r r := eq_of_bilin_tmul (iterAssocRight x) (S₁ - (R₂₃.compl₂
      (TensorProduct.comm R A A).toLinearMap).compr₂ ((TensorProduct.comm R A A).toLinearMap.lTensor
      A) - R₁₃ + R₁₂) (fun a b c d ↦ by
      simp only [iterAssocRight, S₁, R₂₃, R₁₃, R₁₂, coboundaryComul_tmul, map_sub,
        LinearMap.rTensor_tmul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compr₂_apply,
        LinearMap.compl₂_apply, LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mk₂_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, leg12Mul23_tmul, leg13Mul12_tmul,
        leg23Mul13_tmul, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
        TensorProduct.curry_apply, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.mul'_apply, LinearMap.id_apply,
        TensorProduct.sub_tmul, TensorProduct.assoc_tmul]
      rw [IsNearlyAssociative.nearly_assoc c b x]; abel) r r
  rw [hR, bilin_comm_right R₂₃ r hr, map_neg, sub_neg_eq_add]
  simp only [R₁₂, R₁₃, R₂₃, LinearMap.compr₂_apply, LinearMap.flip_apply, map_add, map_sub,
    lrYBETensor_def, LinearMap.sub_apply, LinearMap.comp_apply, lTensor_comm_lTensor_comm, hS₁]
  abel

/-- **Proposition 7.3(1)** (`pro: L-coalg, R-coalg r-matrices`, `main.tex:1717`): when `A` is an
`NAL`-algebra and `r` is skew-symmetric, `(A, coboundaryComul r)` is an `L`-coalgebra iff
`((L_x ⊗ id ⊗ id) - (τ ⊗ id)(L_x ⊗ id ⊗ id)) (lrYBETensor R A r) = 0` for all `x : A`. -/
theorem isLCoalgebra_coboundaryComul_iff [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsLCoalgebra (coboundaryComul r) ↔
      ∀ x : A, ((LinearMap.mulLeft R x).rTensor (A ⊗[R] A) -
        (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ
          (LinearMap.mulLeft R x).rTensor (A ⊗[R] A)) (lrYBETensor R A r) = 0 := by
  rw [isLCoalgebra_iff, LinearMap.ext_iff]; refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← sub_eq_zero, coboundaryComul_lTensor_sub_leftComm_eq hr x]

/-- **Proposition 7.3(2)** (`pro: L-coalg, R-coalg r-matrices`, `main.tex:1719`): when `A` is an
`NAL`-algebra and `r` is skew-symmetric, `(A, coboundaryComul r)` is an `R`-coalgebra iff
`((id ⊗ id ⊗ R_x) - (id ⊗ τ)(id ⊗ id ⊗ R_x)) (lrYBETensor R A r) = 0` for all `x : A`. -/
theorem isRCoalgebra_coboundaryComul_iff [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsRCoalgebra (coboundaryComul r) ↔
      ∀ x : A, (((LinearMap.mulRight R x).lTensor A).lTensor A -
        (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
          ((LinearMap.mulRight R x).lTensor A).lTensor A) (lrYBETensor R A r) = 0 := by
  rw [isRCoalgebra_iff, LinearMap.ext_iff]; refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← sub_eq_zero, coboundaryComul_assoc_rTensor_sub_lTensor_comm_eq hr x]

private lemma compat_skew_sub {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0)
    (G : (A →ₗ[R] A ⊗[R] A) →ₗ[R] A ⊗[R] A) :
    TensorProduct.comm R A A (G (coboundaryComul r)) =
      -TensorProduct.comm R A A (G (coboundaryComul (TensorProduct.comm R A A r))) := by
  conv_lhs => rw [eq_neg_of_add_eq_zero_left hr, coboundaryComul_neg, map_neg, map_neg]

private lemma coboundaryComul_compat1_diff [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x y : A) :
    ((LinearMap.mulRight R y).lTensor A (coboundaryComul r x) +
        TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (coboundaryComul r y))) -
      (TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (coboundaryComul r x)) +
        (LinearMap.mulLeft R x).rTensor A (coboundaryComul r y)) =
      (2 : R) • (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight R y) -
        TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) r := by
  have h1 := compat_skew_sub hr ((LinearMap.mulRight R x).lTensor A ∘ₗ LinearMap.applyₗ y)
  have h2 := compat_skew_sub hr ((LinearMap.mulLeft R y).rTensor A ∘ₗ LinearMap.applyₗ x)
  simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at h1 h2
  rw [h1, h2, ← sub_eq_add_neg]
  exact LinearMap.congr_fun (show ((LinearMap.mulRight R y).lTensor A ∘ₗ LinearMap.applyₗ x ∘ₗ
      (coboundaryLinear (R := R) (A := A)) - (TensorProduct.comm R A A).toLinearMap ∘ₗ
      (LinearMap.mulRight R x).lTensor A ∘ₗ LinearMap.applyₗ y ∘ₗ coboundaryLinear ∘ₗ
      (TensorProduct.comm R A A).toLinearMap) - (-(TensorProduct.comm R A A).toLinearMap ∘ₗ
      (LinearMap.mulLeft R y).rTensor A ∘ₗ LinearMap.applyₗ x ∘ₗ coboundaryLinear ∘ₗ
      (TensorProduct.comm R A A).toLinearMap + (LinearMap.mulLeft R x).rTensor A ∘ₗ
      LinearMap.applyₗ y ∘ₗ coboundaryLinear) = (2 : R) • (TensorProduct.map (LinearMap.mulLeft R x)
      (LinearMap.mulRight R y) - TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y))
    from TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, coboundaryLinear, LinearMap.coe_mk,
        AddHom.coe_mk, coboundaryComul_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
        map_sub, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, TensorProduct.map_tmul, two_smul]
      rw [IsNALAlgebra.quasi_comm b x y, IsNALAlgebra.quasi_comm a y x]; abel) r

private lemma coboundaryComul_compat1_main [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x y : A) :
    coboundaryComul r (x * y) -
        ((LinearMap.mulRight R y).lTensor A (coboundaryComul r x) +
          TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (coboundaryComul r y))) =
      ((adLinear R y ∘ₗ LinearMap.mulRight R x).rTensor A -
          (LinearMap.mulRight R x ∘ₗ adLinear R y).lTensor A) r -
        (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight R y) -
          TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) r := by
  have h1 := compat_skew_sub hr ((LinearMap.mulRight R x).lTensor A ∘ₗ LinearMap.applyₗ y)
  simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at h1; rw [h1, ← sub_eq_add_neg]
  exact LinearMap.congr_fun (show LinearMap.applyₗ (x * y) ∘ₗ (coboundaryLinear (R := R) (A := A))
      - ((LinearMap.mulRight R y).lTensor A ∘ₗ LinearMap.applyₗ x ∘ₗ coboundaryLinear -
        (TensorProduct.comm R A A).toLinearMap ∘ₗ (LinearMap.mulRight R x).lTensor A ∘ₗ
          LinearMap.applyₗ y ∘ₗ coboundaryLinear ∘ₗ (TensorProduct.comm R A A).toLinearMap) =
      ((adLinear R y ∘ₗ LinearMap.mulRight R x).rTensor A - (LinearMap.mulRight R x ∘ₗ
        adLinear R y).lTensor A) - (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight
        R y) - TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) from
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        coboundaryLinear, LinearMap.coe_mk, AddHom.coe_mk, coboundaryComul_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_sub, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, adLinear_apply,
        TensorProduct.map_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      have hr_alg : IsRAlgebra A := IsNALAlgebra.toIsRAlgebra
      rw [IsNearlyAssociative.nearly_assoc x y a, IsNearlyAssociative.nearly_assoc y b x,
        hr_alg.right_comm_mul a y x, hr_alg.right_comm_mul b x y]; abel) r

private lemma coboundaryComul_compat2_diff [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x y : A) :
    ((LinearMap.mulRight R y).rTensor A (coboundaryComul r x) +
        (LinearMap.mulLeft R x).lTensor A (coboundaryComul r y)) -
      TensorProduct.comm R A A ((LinearMap.mulLeft R y).lTensor A (coboundaryComul r x) +
        (LinearMap.mulRight R x).rTensor A (coboundaryComul r y)) =
      (2 : R) • (TensorProduct.map (LinearMap.mulLeft R y) (LinearMap.mulLeft R x) -
        TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x)) r := by
  have hcomm := compat_skew_sub hr ((LinearMap.mulLeft R y).lTensor A ∘ₗ LinearMap.applyₗ x +
    (LinearMap.mulRight R x).rTensor A ∘ₗ LinearMap.applyₗ y)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at hcomm
  rw [hcomm, sub_neg_eq_add]
  exact LinearMap.congr_fun (show ((LinearMap.mulRight R y).rTensor A ∘ₗ LinearMap.applyₗ x ∘ₗ
        (coboundaryLinear (R := R) (A := A)) + (LinearMap.mulLeft R x).lTensor A ∘ₗ
        LinearMap.applyₗ y ∘ₗ coboundaryLinear) + (TensorProduct.comm R A A).toLinearMap ∘ₗ
      ((LinearMap.mulLeft R y).lTensor A ∘ₗ LinearMap.applyₗ x ∘ₗ coboundaryLinear +
        (LinearMap.mulRight R x).rTensor A ∘ₗ LinearMap.applyₗ y ∘ₗ coboundaryLinear) ∘ₗ
      (TensorProduct.comm R A A).toLinearMap = (2 : R) • (TensorProduct.map (LinearMap.mulLeft R y)
      (LinearMap.mulLeft R x) - TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x))
    from TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, coboundaryLinear, LinearMap.coe_mk, AddHom.coe_mk,
        coboundaryComul_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_add,
        map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, TensorProduct.map_tmul, two_smul]
      rw [IsNALAlgebra.quasi_comm x a y, IsNALAlgebra.quasi_comm y b x]; abel) r

private lemma coboundaryComul_compat2_symm [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) (x y : A) :
    TensorProduct.comm R A A ((LinearMap.mulLeft R y).lTensor A (coboundaryComul r x) +
        (LinearMap.mulRight R x).rTensor A (coboundaryComul r y)) -
      ((LinearMap.mulLeft R y).lTensor A (coboundaryComul r x) +
        (LinearMap.mulRight R x).rTensor A (coboundaryComul r y)) =
      (LinearMap.id - (TensorProduct.comm R A A).toLinearMap : A ⊗[R] A →ₗ[R] A ⊗[R] A)
          ((adLinear R (x * y)).rTensor A r) -
        (TensorProduct.map (LinearMap.mulLeft R y) (LinearMap.mulLeft R x) -
          TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x)) r -
        (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulLeft R y) -
          TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulRight R y)) r := by
  have hcomm := compat_skew_sub hr ((LinearMap.mulLeft R y).lTensor A ∘ₗ LinearMap.applyₗ x +
    (LinearMap.mulRight R x).rTensor A ∘ₗ LinearMap.applyₗ y)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at hcomm
  have had_comm : (adLinear R (x * y)).lTensor A r =
      -(TensorProduct.comm R A A ((adLinear R (x * y)).rTensor A r)) := by
    have h2 := LinearMap.congr_fun (show (TensorProduct.comm R A A).toLinearMap ∘ₗ
      (adLinear R (x * y)).rTensor A = (adLinear R (x * y)).lTensor A ∘ₗ
        (TensorProduct.comm R A A).toLinearMap from TensorProduct.ext' fun _ _ ↦ rfl) r
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
    rw [h2, eq_neg_of_add_eq_zero_right hr, map_neg, neg_neg]
  have hlin := LinearMap.congr_fun (show -(TensorProduct.comm R A A).toLinearMap ∘ₗ
      ((LinearMap.mulLeft R y).lTensor A ∘ₗ LinearMap.applyₗ x ∘ₗ
          (coboundaryLinear (R := R) (A := A)) + (LinearMap.mulRight R x).rTensor A ∘ₗ
        LinearMap.applyₗ y ∘ₗ coboundaryLinear) ∘ₗ (TensorProduct.comm R A A).toLinearMap -
      ((LinearMap.mulLeft R y).lTensor A ∘ₗ LinearMap.applyₗ x ∘ₗ coboundaryLinear +
        (LinearMap.mulRight R x).rTensor A ∘ₗ LinearMap.applyₗ y ∘ₗ coboundaryLinear) =
    ((adLinear R (x * y)).rTensor A + (adLinear R (x * y)).lTensor A) -
      (TensorProduct.map (LinearMap.mulLeft R y) (LinearMap.mulLeft R x) -
        TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x)) -
      (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulLeft R y) -
        TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulRight R y)) from
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, coboundaryLinear, LinearMap.coe_mk,
        AddHom.coe_mk, coboundaryComul_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
        map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, adLinear_apply, TensorProduct.map_tmul, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub]
      rw [IsNearlyAssociative.nearly_assoc x y a, IsNearlyAssociative.nearly_assoc y a x,
        IsNearlyAssociative.nearly_assoc x y b, IsNearlyAssociative.nearly_assoc y b x]; abel) r
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.applyₗ_apply_apply, coboundaryLinear, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_toLinearMap] at hlin
  rw [hcomm, hlin, had_comm]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]; abel

private lemma coboundaryComul_compat1_iff [Invertible (2 : R)] [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    (∀ x y : A, coboundaryComul r (x * y) =
        (LinearMap.mulRight R y).lTensor A (coboundaryComul r x) +
          TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (coboundaryComul r y))) ∧
      (∀ x y : A, coboundaryComul r (x * y) =
        TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (coboundaryComul r x)) +
          (LinearMap.mulLeft R x).rTensor A (coboundaryComul r y)) ↔
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight R y) -
          TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) r = 0) ∧
      (∀ x y : A, ((adLinear R y ∘ₗ LinearMap.mulRight R x).rTensor A -
          (LinearMap.mulRight R x ∘ₗ adLinear R y).lTensor A) r = 0) := by
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨fun x y ↦ inv_two_smul_eq_zero <| by
      rw [← coboundaryComul_compat1_diff hr x y, ← ha x y, ← hb x y, sub_self], fun x y ↦ ?_⟩,
    fun ⟨h3, h4⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hc3 : (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight R y) -
        TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) r = 0 :=
      inv_two_smul_eq_zero <| by
        rw [← coboundaryComul_compat1_diff hr x y, ← ha x y, ← hb x y, sub_self]
    have hm := coboundaryComul_compat1_main hr x y; rw [ha x y, sub_self, hc3, sub_zero] at hm
    exact hm.symm
  · have hm := coboundaryComul_compat1_main hr x y; rw [h3 x y, h4 x y, sub_self] at hm
    exact sub_eq_zero.mp hm
  · have hc := coboundaryComul_compat1_diff hr x y; rw [h3 x y, smul_zero, sub_eq_zero] at hc
    have hm := coboundaryComul_compat1_main hr x y
    rw [h3 x y, h4 x y, sub_self, sub_eq_zero] at hm; exact hm.trans hc

private lemma coboundaryComul_compat2_iff [Invertible (2 : R)] [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    (∀ x y : A, (LinearMap.mulRight R y).rTensor A (coboundaryComul r x) +
        (LinearMap.mulLeft R x).lTensor A (coboundaryComul r y) =
        (LinearMap.mulLeft R y).lTensor A (coboundaryComul r x) +
          (LinearMap.mulRight R x).rTensor A (coboundaryComul r y)) ∧
      (∀ x y : A, (LinearMap.mulLeft R y).lTensor A (coboundaryComul r x) +
        (LinearMap.mulRight R x).rTensor A (coboundaryComul r y) =
        TensorProduct.comm R A A ((LinearMap.mulLeft R y).lTensor A (coboundaryComul r x) +
          (LinearMap.mulRight R x).rTensor A (coboundaryComul r y))) ↔
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R y) (LinearMap.mulLeft R x) -
          TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x)) r = 0) ∧
      (∀ x y : A, (LinearMap.id - (TensorProduct.comm R A A).toLinearMap :
        A ⊗[R] A →ₗ[R] A ⊗[R] A) ((adLinear R (x * y)).rTensor A r) = 0) := by
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨fun x y ↦ inv_two_smul_eq_zero <| by
      rw [← coboundaryComul_compat2_diff hr x y, ha x y, ← hb x y, sub_self], fun x y ↦ ?_⟩,
    fun ⟨h5, h6⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · have h5 : ∀ u v : A, (TensorProduct.map (LinearMap.mulLeft R v) (LinearMap.mulLeft R u) -
        TensorProduct.map (LinearMap.mulRight R v) (LinearMap.mulRight R u)) r = 0 := fun u v ↦
      inv_two_smul_eq_zero <| by
        rw [← coboundaryComul_compat2_diff hr u v, ha u v, ← hb u v, sub_self]
    have hs := coboundaryComul_compat2_symm hr x y
    rw [← hb x y, sub_self, h5 x y, h5 y x, sub_zero, sub_zero] at hs; exact hs.symm
  · have hd := coboundaryComul_compat2_diff hr x y; rw [h5 x y, smul_zero, sub_eq_zero] at hd
    have hs := coboundaryComul_compat2_symm hr x y
    rw [h5 x y, h5 y x, h6 x y, sub_zero, sub_zero, sub_eq_zero] at hs; exact hd.trans hs
  · have hs := coboundaryComul_compat2_symm hr x y
    rw [h5 x y, h5 y x, h6 x y, sub_zero, sub_zero, sub_eq_zero] at hs; exact hs.symm

/-- **Theorem 7.10 (nearly coassociative form)** (`teo: coboundary NALR-algebra`,
`main.tex:1857`): when `A` is a finite free `NAL`-algebra over `R` with `2` invertible and `r` is
skew-symmetric, `(A, *, coboundaryComul r)` is a nearly associative bialgebra iff condition `(1)`,
`IsNearlyCoassociative (coboundaryComul r)`, and conditions `(3)`–`(6)` hold. -/
theorem isNearlyAssociativeBialgebra_coboundaryComul_iff_nearlyCoassoc [Invertible (2 : R)]
    [Module.Free R A] [Module.Finite R A] [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsNearlyAssociativeBialgebra (coboundaryComul r) ↔
      (∀ x : A, ((LinearMap.mulLeft R x).rTensor (A ⊗[R] A) -
        (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ
          (LinearMap.mulLeft R x).rTensor (A ⊗[R] A)) (lrYBETensor R A r) = 0) ∧
      IsNearlyCoassociative (coboundaryComul r) ∧
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight R y) -
        TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) r = 0) ∧
      (∀ x y : A, ((adLinear R y ∘ₗ LinearMap.mulRight R x).rTensor A -
        (LinearMap.mulRight R x ∘ₗ adLinear R y).lTensor A) r = 0) ∧
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R y) (LinearMap.mulLeft R x) -
        TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x)) r = 0) ∧
      (∀ x y : A, (LinearMap.id - (TensorProduct.comm R A A).toLinearMap :
        A ⊗[R] A →ₗ[R] A ⊗[R] A) ((adLinear R (x * y)).rTensor A r) = 0) := by
  rw [isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat, isNALCoalgebra_iff,
    isLCoalgebra_coboundaryComul_iff hr, isBialgebraCompat_iff]
  simp only [forall_and]
  have h12 := coboundaryComul_compat1_iff hr
  have h34 := coboundaryComul_compat2_iff hr
  tauto

/-- **Theorem 7.10** (`teo: coboundary NALR-algebra`, `main.tex:1857`, repaired Cond `(2)` with
`ξ⁻¹`): when `A` is a finite free `NAL`-algebra over `R` with `2` invertible and `r` is
skew-symmetric, `(A, *, coboundaryComul r)` is a nearly associative bialgebra iff the six
repaired operator conditions hold for all `x, y : A`. -/
theorem isNearlyAssociativeBialgebra_coboundaryComul_iff [Invertible (2 : R)]
    [Module.Free R A] [Module.Finite R A] [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsNearlyAssociativeBialgebra (coboundaryComul r) ↔
      (∀ x : A, ((LinearMap.mulLeft R x).rTensor (A ⊗[R] A) -
        (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ
          (LinearMap.mulLeft R x).rTensor (A ⊗[R] A)) (lrYBETensor R A r) = 0) ∧
      (∀ x : A, (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A).rTensor (A ⊗[R] A) -
            TensorProduct.map (LinearMap.mul' R A) ((LinearMap.mulRight R x).lTensor A))
            (fourIdShift R A (r ⊗ₜ[R] r)) -
          (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).lTensor A).rTensor A).lTensor A -
            (TensorProduct.map (LinearMap.mul' R A) (LinearMap.mulRight R x)).lTensor A)
            (fourMidAssoc R A (r ⊗ₜ[R] r))) =
        TensorProduct.cyclicPermRight R A
          (((TensorProduct.map (LinearMap.mulLeft R x) ((LinearMap.mul' R A).rTensor A) -
              ((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).rTensor A).rTensor A).lTensor A)
                (fourMidAssoc R A (r ⊗ₜ[R] r))) -
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              (TensorProduct.map ((LinearMap.mulLeft R x).rTensor A) (LinearMap.mul' R A) -
                (LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).lTensor A).lTensor (A ⊗[R] A)))
                (fourIdShift R A (r ⊗ₜ[R] r)))) ∧
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight R y) -
        TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) r = 0) ∧
      (∀ x y : A, ((adLinear R y ∘ₗ LinearMap.mulRight R x).rTensor A -
        (LinearMap.mulRight R x ∘ₗ adLinear R y).lTensor A) r = 0) ∧
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R y) (LinearMap.mulLeft R x) -
        TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x)) r = 0) ∧
      (∀ x y : A, (LinearMap.id - (TensorProduct.comm R A A).toLinearMap :
        A ⊗[R] A →ₗ[R] A ⊗[R] A) ((adLinear R (x * y)).rTensor A r) = 0) := by
  rw [isNearlyAssociativeBialgebra_coboundaryComul_iff_nearlyCoassoc hr,
    isNearlyCoassociative_coboundaryComul_iff]

/-- **Corollary 7.16** (`main.tex:2021`, repaired with `[IsNALAlgebra A]`): every skew-symmetric
solution `r` of the `LRYBE` on an `NAL`-algebra `A` induces an `LR`-coalgebra
`(A, coboundaryComul r)`. -/
theorem IsLRYBESolution.isLRCoalgebra_coboundaryComul [IsNALAlgebra A]
    {r : A ⊗[R] A} (hsol : IsLRYBESolution R A r) (hr : r + TensorProduct.comm R A A r = 0) :
    IsLRCoalgebra (coboundaryComul r) := by
  rw [isLRCoalgebra_iff, isLCoalgebra_coboundaryComul_iff hr,
    isRCoalgebra_coboundaryComul_iff hr, (isLRYBESolution_iff R A r).mp hsol]
  exact ⟨fun x ↦ map_zero _, fun x ↦ map_zero _⟩

/-- **Corollary 7.17** (`main.tex:2027`, repaired Cond `(1)` with `ξ⁻¹`): for a skew-symmetric
solution `r` of the `LRYBE` on a finite free `NAL`-algebra `A` over `R` with `2` invertible,
`(A, *, coboundaryComul r)` is a coboundary nearly associative bialgebra iff conditions `(1)`–`(5)`
hold. -/
theorem IsLRYBESolution.isNearlyAssociativeBialgebra_coboundaryComul_iff [Invertible (2 : R)]
    [Module.Free R A] [Module.Finite R A] [IsNALAlgebra A]
    {r : A ⊗[R] A} (hsol : IsLRYBESolution R A r) (hr : r + TensorProduct.comm R A A r = 0) :
    IsNearlyAssociativeBialgebra (coboundaryComul r) ↔
      (∀ x : A, (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).rTensor A).rTensor (A ⊗[R] A) -
            TensorProduct.map (LinearMap.mul' R A) ((LinearMap.mulRight R x).lTensor A))
            (fourIdShift R A (r ⊗ₜ[R] r)) -
          (((LinearMap.mul' R A ∘ₗ (LinearMap.mulLeft R x).lTensor A).rTensor A).lTensor A -
            (TensorProduct.map (LinearMap.mul' R A) (LinearMap.mulRight R x)).lTensor A)
            (fourMidAssoc R A (r ⊗ₜ[R] r))) =
        TensorProduct.cyclicPermRight R A
          (((TensorProduct.map (LinearMap.mulLeft R x) ((LinearMap.mul' R A).rTensor A) -
              ((LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).rTensor A).rTensor A).lTensor A)
                (fourMidAssoc R A (r ⊗ₜ[R] r))) -
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              (TensorProduct.map ((LinearMap.mulLeft R x).rTensor A) (LinearMap.mul' R A) -
                (LinearMap.mul' R A ∘ₗ (LinearMap.mulRight R x).lTensor A).lTensor (A ⊗[R] A)))
                (fourIdShift R A (r ⊗ₜ[R] r)))) ∧
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R x) (LinearMap.mulRight R y) -
        TensorProduct.map (LinearMap.mulRight R x) (LinearMap.mulLeft R y)) r = 0) ∧
      (∀ x y : A, ((adLinear R y ∘ₗ LinearMap.mulRight R x).rTensor A -
        (LinearMap.mulRight R x ∘ₗ adLinear R y).lTensor A) r = 0) ∧
      (∀ x y : A, (TensorProduct.map (LinearMap.mulLeft R y) (LinearMap.mulLeft R x) -
        TensorProduct.map (LinearMap.mulRight R y) (LinearMap.mulRight R x)) r = 0) ∧
      (∀ x y : A, (LinearMap.id - (TensorProduct.comm R A A).toLinearMap :
        A ⊗[R] A →ₗ[R] A ⊗[R] A) ((adLinear R (x * y)).rTensor A r) = 0) := by
  rw [arxiv_2409_00390.isNearlyAssociativeBialgebra_coboundaryComul_iff hr,
    (isLRYBESolution_iff R A r).mp hsol]
  simp only [map_zero, implies_true, true_and]

end CoboundaryCriteria

end Papers.arxiv_2409_00390

end
