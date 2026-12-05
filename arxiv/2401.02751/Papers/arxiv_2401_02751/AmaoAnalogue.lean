module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_02751.AmaoTrivialExt
public import Papers.arxiv_2401_02751.LocalHilbertSerre

import PaperLib.RingTheory.ReesAlgebra.AssociatedGraded
import Papers.arxiv_2401_02751.AssociatedGradedDim
import Papers.arxiv_2401_02751.AssociatedPrimesRestrict
import Papers.arxiv_2401_02751.QuasiFinite

/-!
# Analogue of a Result by Amao (Section 5: Construction 5.3 Steps 4–6 & Theorem 5.2)

This module completes **Section 5** of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`),
under standard Lean axioms:

* **Construction 5.3 (`\label{const}`) Steps 4–6**: associated graded ring `G = gr_I(Stil)` singly
  graded by total degree `j`, its standard graded structure and Krull dimension `dim G = dim S`,
  and the second-component homogeneous ideal `L^* ◁ G` whose degree-`(k + 1)` piece decomposes as
  the product of the filtration quotients of `N'_k ⧸ (N'_k ∩ I^{k+1})`.
* **Theorem 5.2 (`\label{amao}`)**:
  1. `amao_associatedPrimes_finite`: `Ass_A(N ⧸ range ι)` is finite.
  2. `amao_hilbertPoly_of_finiteLength`: over local `A`, if `ℓ_A((N ⧸ range ι)_n) < ∞` for all `n`,
     then `n ↦ ℓ_A((N ⧸ range ι)_n)` is of polynomial type with dimension bound `ringKrullDim S`
     (`deg ≤ dim S - 1`).
* `InCatA1.associatedPrimes_finite` and `InCatA1.hilbertPoly_of_finiteLength`: direct corollaries
  for every `X ∈ 𝔄(ℛ)(1)`.

## Source correspondence

* `main.tex`:
  * Paragraph 5.1 (`\label{setup-amao}`, lines 539–543) & Theorem 5.2 (`\label{amao}`, lines
    544–550): `amao_associatedPrimes_finite`, `amao_hilbertPoly_of_finiteLength`.
  * Construction 5.3 (`\label{const}`, lines 578–598): `amao_construction_core`,
    `InCatA1.associatedPrimes_finite`, `InCatA1.hilbertPoly_of_finiteLength`.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Self-grading of a standard graded algebra and its homogeneous ideals -/

section SelfGraded

private def algSelfIntGrade {A G : Type u} [CommRing A] [CommRing G] [Algebra A G]
    (𝒢 : ℕ → Submodule A G) : ℤ → Submodule A G :=
  fun n ↦ if 0 ≤ n then 𝒢 n.toNat else ⊥

private lemma algSelfIntGrade_nat {A G : Type u} [CommRing A] [CommRing G] [Algebra A G]
    (𝒢 : ℕ → Submodule A G) (j : ℕ) :
    algSelfIntGrade 𝒢 (j : ℤ) = 𝒢 j := by
  simp [algSelfIntGrade]

private lemma isGradedMod_algSelfIntGrade {A G : Type u} [CommRing A] [CommRing G] [Algebra A G]
    (𝒢 : ℕ → Submodule A G) [GradedAlgebra 𝒢] :
    IsGradedMod 𝒢 (algSelfIntGrade 𝒢) := by
  refine (isGradedMod_iff 𝒢 (algSelfIntGrade 𝒢)).mpr ⟨⟨?_, ?_⟩, ⟨fun m n g x hg hx ↦ ?_⟩⟩
  · intro u v huv
    let toNatDS : (⨁ n : ℤ, algSelfIntGrade 𝒢 n) →+ (⨁ j : ℕ, 𝒢 j) :=
      DirectSum.toAddMonoid fun n ↦
        if hn : 0 ≤ n then
          (DirectSum.lof A ℕ (fun j ↦ 𝒢 j) n.toNat).toAddMonoidHom.comp
            { toFun := fun z ↦ ⟨z.1, by
                have hz := z.2; simp only [algSelfIntGrade, ite_eq_left hn] at hz; exact hz⟩
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
        else 0
    have hcoe : ∀ w : ⨁ n : ℤ, algSelfIntGrade 𝒢 n,
        DirectSum.coeAddMonoidHom 𝒢 (toNatDS w) =
          DirectSum.coeAddMonoidHom (algSelfIntGrade 𝒢) w := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | of n z =>
        simp only [toNatDS, DirectSum.toAddMonoid_of, DirectSum.coeAddMonoidHom_of]
        by_cases hn : 0 ≤ n
        · simp [hn, DirectSum.lof_eq_of]
        · have hz0 : z.1 = 0 := by
            have hz := z.2
            simp only [algSelfIntGrade, ite_eq_right hn, Submodule.mem_bot] at hz
            exact hz
          simp [hn, hz0]
      | add x y hx hy => simp [hx, hy]
    have hDS_eq : toNatDS u = toNatDS v :=
      (DirectSum.Decomposition.isInternal 𝒢).1 (by rw [hcoe, hcoe]; exact huv)
    ext n
    by_cases hn : 0 ≤ n
    · have eval_n : ∀ w : ⨁ k : ℤ, algSelfIntGrade 𝒢 k,
          ((toNatDS w) n.toNat : G) = (w n : G) := by
        intro w
        induction w using DirectSum.induction_on with
        | zero => simp
        | of k z =>
          simp only [toNatDS, DirectSum.toAddMonoid_of]
          by_cases hk : 0 ≤ k
          · simp only [hk, dite_true, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [LinearMap.toAddMonoidHom_coe, DirectSum.lof_eq_of]
            by_cases hkn : k = n
            · subst hkn; simp
            · have hne_nat : n.toNat ≠ k.toNat := by omega
              have hnk : n ≠ k := Ne.symm hkn
              rw [DirectSum.of_eq_of_ne _ _ _ hne_nat, DirectSum.of_eq_of_ne _ _ _ hnk]
              simp
          · have hnk : n ≠ k := by omega
            simp [hk, DirectSum.of_eq_of_ne _ _ _ hnk]
        | add x y hx hy => simp [hx, hy]
      have h1 := congrArg (fun z : ⨁ j : ℕ, 𝒢 j ↦ (z n.toNat : G)) hDS_eq
      rwa [eval_n, eval_n] at h1
    · have hu0 : (u n).1 = 0 := by
        have hz := (u n).2
        simp only [algSelfIntGrade, ite_eq_right hn, Submodule.mem_bot] at hz
        exact hz
      have hv0 : (v n).1 = 0 := by
        have hz := (v n).2
        simp only [algSelfIntGrade, ite_eq_right hn, Submodule.mem_bot] at hz
        exact hz
      exact hu0.trans hv0.symm
  · intro g
    let fromNatDS : (⨁ j : ℕ, 𝒢 j) →+ (⨁ n : ℤ, algSelfIntGrade 𝒢 n) :=
      DirectSum.toAddMonoid fun j ↦
        (DirectSum.lof A ℤ (fun k ↦ algSelfIntGrade 𝒢 k) (j : ℤ)).toAddMonoidHom.comp
          { toFun := fun z ↦ ⟨z.1, by rw [algSelfIntGrade_nat]; exact z.2⟩
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
    refine ⟨fromNatDS (DirectSum.decompose 𝒢 g), ?_⟩
    have hcoe : ∀ w : ⨁ j : ℕ, 𝒢 j,
        DirectSum.coeAddMonoidHom (algSelfIntGrade 𝒢) (fromNatDS w) =
          DirectSum.coeAddMonoidHom 𝒢 w := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | of j z => simp [fromNatDS, DirectSum.lof_eq_of]
      | add x y hx hy => simp [hx, hy]
    rw [hcoe]
    exact (DirectSum.decompose 𝒢).left_inv g
  · by_cases hn : 0 ≤ n
    · have hmn : 0 ≤ (m : ℤ) + n := by omega
      have htoNat : ((m : ℤ) + n).toNat = m + n.toNat := by omega
      simp only [algSelfIntGrade, ite_eq_left hn] at hx
      change g * x ∈ algSelfIntGrade 𝒢 ((m : ℤ) + n)
      simp only [algSelfIntGrade, ite_eq_left hmn, htoNat]
      exact SetLike.GradedMul.mul_mem hg hx
    · simp only [algSelfIntGrade, ite_eq_right hn, Submodule.mem_bot] at hx
      rw [hx, smul_zero]
      exact Submodule.zero_mem _

private lemma homogeneousIdeal_inGMod {A G : Type u} [CommRing A] [CommRing G] [Algebra A G]
    [IsNoetherianRing A] (𝒢 : ℕ → Submodule A G) [GradedAlgebra 𝒢] [IsStandardGraded A 𝒢]
    (L : Ideal G) (hL : L.IsHomogeneous 𝒢) :
    let _ := isGradedMod_algSelfIntGrade 𝒢
    InGMod 𝒢 (submoduleGrade (algSelfIntGrade 𝒢) L) := by
  classical
  let _ := isGradedMod_algSelfIntGrade 𝒢
  let _ := (isGradedMod_algSelfIntGrade 𝒢).decomposition
  have hG_gmod : InGMod 𝒢 (algSelfIntGrade 𝒢) := InGMod.mk inferInstance inferInstance
  have hL_hom : IsHomogeneousSubmodule (algSelfIntGrade 𝒢) L := by
    rw [isHomogeneousSubmodule_iff]
    intro x hx n
    by_cases hn : 0 ≤ n
    · have h_eq : (DirectSum.decompose (algSelfIntGrade 𝒢) x n : G) =
          (DirectSum.decompose 𝒢 x n.toNat : G) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒢 x]
        rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
        by_cases hmem : n.toNat ∈ (DirectSum.decompose 𝒢 x).support
        · rw [Finset.sum_eq_single n.toNat]
          · have hj : (DirectSum.decompose 𝒢 x n.toNat : G) ∈ algSelfIntGrade 𝒢 n := by
              simp only [algSelfIntGrade, ite_eq_left hn]
              exact (DirectSum.decompose 𝒢 x n.toNat).2
            exact DirectSum.decompose_of_mem_same (algSelfIntGrade 𝒢) hj
          · intro j _ hjn
            have hj : (DirectSum.decompose 𝒢 x j : G) ∈ algSelfIntGrade 𝒢 (j : ℤ) := by
              rw [algSelfIntGrade_nat]; exact (DirectSum.decompose 𝒢 x j).2
            exact DirectSum.decompose_of_mem_ne (algSelfIntGrade 𝒢) hj (by omega)
          · intro hnot; exact absurd hmem hnot
        · rw [DFinsupp.notMem_support_iff.mp hmem, Submodule.coe_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjn : j ≠ n.toNat := fun h ↦ hmem (h ▸ hj)
          have hj_mem : (DirectSum.decompose 𝒢 x j : G) ∈ algSelfIntGrade 𝒢 (j : ℤ) := by
            rw [algSelfIntGrade_nat]; exact (DirectSum.decompose 𝒢 x j).2
          exact DirectSum.decompose_of_mem_ne (algSelfIntGrade 𝒢) hj_mem (by omega)
      rw [h_eq]
      exact hL n.toNat hx
    · have h0 : (DirectSum.decompose (algSelfIntGrade 𝒢) x n : G) = 0 := by
        have hz := (DirectSum.decompose (algSelfIntGrade 𝒢) x n).2
        simp only [algSelfIntGrade, ite_eq_right hn, Submodule.mem_bot] at hz
        exact hz
      rw [h0]
      exact L.zero_mem
  exact InGMod.of_submodule hG_gmod hL_hom

end SelfGraded

/-! ### Associated graded wrapper avoiding `Module A` diamonds -/

section AssocGradedWrapper

@[ext]
private structure AssocGradedCarrier {R : Type u} [CommRing R] (I : Ideal R) where
  raw : I.AssociatedGraded

section AssocGradedInstances

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (I : Ideal R)

private noncomputable instance : CommRing (AssocGradedCarrier I) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.raw + y.raw⟩
  neg x := ⟨-x.raw⟩
  sub x y := ⟨x.raw - y.raw⟩
  nsmul k x := ⟨k • x.raw⟩
  zsmul k x := ⟨k • x.raw⟩
  mul x y := ⟨x.raw * y.raw⟩
  natCast k := ⟨k⟩
  intCast z := ⟨z⟩
  add_assoc _ _ _ := AssocGradedCarrier.ext (add_assoc _ _ _)
  zero_add _ := AssocGradedCarrier.ext (zero_add _)
  add_zero _ := AssocGradedCarrier.ext (add_zero _)
  nsmul_zero _ := AssocGradedCarrier.ext (zero_smul ℕ _)
  nsmul_succ _ _ := AssocGradedCarrier.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := AssocGradedCarrier.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := AssocGradedCarrier.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := AssocGradedCarrier.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AssocGradedCarrier.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := AssocGradedCarrier.ext (neg_add_cancel _)
  add_comm _ _ := AssocGradedCarrier.ext (add_comm _ _)
  left_distrib _ _ _ := AssocGradedCarrier.ext (mul_add _ _ _)
  right_distrib _ _ _ := AssocGradedCarrier.ext (add_mul _ _ _)
  zero_mul _ := AssocGradedCarrier.ext (zero_mul _)
  mul_zero _ := AssocGradedCarrier.ext (mul_zero _)
  mul_assoc _ _ _ := AssocGradedCarrier.ext (mul_assoc _ _ _)
  one_mul _ := AssocGradedCarrier.ext (one_mul _)
  mul_one _ := AssocGradedCarrier.ext (mul_one _)
  natCast_zero := AssocGradedCarrier.ext Nat.cast_zero
  natCast_succ n := AssocGradedCarrier.ext (Nat.cast_succ n)
  intCast_ofNat n := AssocGradedCarrier.ext (Int.cast_natCast n)
  intCast_negSucc n := AssocGradedCarrier.ext (Int.cast_negSucc n)
  mul_comm _ _ := AssocGradedCarrier.ext (mul_comm _ _)

private noncomputable def assocGradedRawRingEquiv :
    AssocGradedCarrier I ≃+* I.AssociatedGraded where
  toFun := AssocGradedCarrier.raw
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable instance : Algebra A (AssocGradedCarrier I) :=
  RingHom.toAlgebra
    ((assocGradedRawRingEquiv I).symm.toRingHom.comp
      ((algebraMap R I.AssociatedGraded).comp (algebraMap A R)))

private noncomputable def mkG (i : ℕ) : ↥(I ^ i) →ₗ[A] AssocGradedCarrier I where
  toFun x := ⟨Ideal.AssociatedGraded.mk I i x⟩
  map_add' x y := AssocGradedCarrier.ext (map_add (Ideal.AssociatedGraded.mk I i) x y)
  map_smul' a x := AssocGradedCarrier.ext (by
    rw [RingHom.id_apply, Algebra.smul_def]
    change Ideal.AssociatedGraded.mk I i (a • x) =
      algebraMap R I.AssociatedGraded (algebraMap A R a) * Ideal.AssociatedGraded.mk I i x
    rw [← algebraMap_smul R a x, map_smul, Algebra.smul_def])

private lemma mkG_raw (i : ℕ) (x : ↥(I ^ i)) :
    (mkG (A := A) I i x).raw = DirectSum.of I.GradedPiece i (Submodule.Quotient.mk x) :=
  Ideal.AssociatedGraded.mk_apply i x

private lemma of_gradedPiece_eq_mkG (i : ℕ) (x : ↥(I ^ i)) :
    (⟨DirectSum.of I.GradedPiece i (Submodule.Quotient.mk x)⟩ : AssocGradedCarrier I) =
      mkG (A := A) I i x :=
  AssocGradedCarrier.ext (Ideal.AssociatedGraded.mk_apply i x).symm

private lemma mkG_mul_mkG {m n : ℕ} (x : ↥(I ^ m)) (y : ↥(I ^ n)) :
    mkG (A := A) I m x * mkG (A := A) I n y =
      mkG (A := A) I (m + n) ⟨x.1 * y.1, SetLike.GradedMul.mul_mem x.2 y.2⟩ :=
  AssocGradedCarrier.ext (Ideal.AssociatedGraded.mk_mul_mk x y)

private lemma mkG_congr {m n : ℕ} (h : m = n) {x : R} (hx : x ∈ I ^ m) (hx' : x ∈ I ^ n) :
    mkG (A := A) I m ⟨x, hx⟩ = mkG (A := A) I n ⟨x, hx'⟩ := by
  subst h; rfl

private lemma mkG_eq_zero_iff {n : ℕ} (x : ↥(I ^ n)) :
    mkG (A := A) I n x = 0 ↔ x.1 ∈ I ^ (n + 1) := by
  rw [AssocGradedCarrier.ext_iff]
  exact Ideal.AssociatedGraded.mk_eq_zero_iff x

end AssocGradedInstances

end AssocGradedWrapper

/-! ### Submodule lattice helpers and Construction 5.3 Steps 4–6 -/

section AmaoTheorem

private lemma submodule_iSup_ind {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : ι → Submodule R M) {x : M} (hx : x ∈ ⨆ i, S i) (p : M → Prop)
    (hmem : ∀ i y, y ∈ S i → p y) (hzero : p 0)
    (hadd : ∀ y z, p y → p z → p (y + z)) (hsmul : ∀ (r : R) y, p y → p (r • y)) :
    p x := by
  let P : Submodule R M :=
    { carrier := { y | p y }
      add_mem' := @hadd
      zero_mem' := hzero
      smul_mem' := fun r {y} hy ↦ hsmul r y hy }
  have hle : (⨆ i, S i) ≤ P := iSup_le fun i y hy ↦ hmem i y hy
  exact hle hx

private lemma submodule_sum_le {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {s : Finset ι} {F : ι → Submodule R M} {P : Submodule R M}
    (h : ∀ i ∈ s, F i ≤ P) : (∑ i ∈ s, F i) ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bot_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma submodule_mem_sum_of_mem {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {s : Finset ι} {F : ι → Submodule R M} {i : ι} (hi : i ∈ s) {x : M} (hx : x ∈ F i) :
    x ∈ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i hi)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Submodule.mem_sup_left hx
    · exact Submodule.mem_sup_right (ih his)

private lemma ideal_sub_coe_smul {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    (J : Ideal T) (a : A) (x : ↥J) : (a • x).1 = a • x.1 := by
  rw [← algebraMap_smul T a x, SetLike.val_smul, algebraMap_smul]

private noncomputable def assocGradedTotPiece {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    (𝒯 : ℕ → Submodule A T) (I : Ideal T) (i j : ℕ) : Submodule A (AssocGradedCarrier I) :=
  Submodule.map (mkG (A := A) I i)
    { carrier := { x : ↥(I ^ i) | x.1 ∈ 𝒯 j }
      add_mem' := fun hx hy ↦ (𝒯 j).add_mem hx hy
      zero_mem' := (𝒯 j).zero_mem
      smul_mem' := fun a {x} hx ↦ by
        change (a • x).1 ∈ 𝒯 j
        rw [ideal_sub_coe_smul]
        exact (𝒯 j).smul_mem a hx }

private noncomputable def assocGradedTotGrade {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    (𝒯 : ℕ → Submodule A T) (I : Ideal T) (j : ℕ) : Submodule A (AssocGradedCarrier I) :=
  ⨆ i : ℕ, assocGradedTotPiece 𝒯 I i j

private lemma assocGraded_total_standardGraded {A T : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing T] [Algebra A T] {𝒯 : ℕ → Submodule A T} [GradedAlgebra 𝒯]
    [hSG_T : IsStandardGraded A 𝒯] {Gen₁ : Set T} (hGen₁_deg1 : Gen₁ ⊆ 𝒯 1)
    (hpow_lt : ∀ (i : ℕ) {z : T}, z ∈ Ideal.span Gen₁ ^ i → ∀ j < i,
      (DirectSum.decompose 𝒯 z j : T) = 0) :
    ∃ (inst : GradedAlgebra (assocGradedTotGrade 𝒯 (Ideal.span Gen₁))),
      @IsStandardGraded A (AssocGradedCarrier (Ideal.span Gen₁)) _ _ _
        (assocGradedTotGrade 𝒯 (Ideal.span Gen₁)) inst := by
  classical
  let I : Ideal T := Ideal.span Gen₁
  have hI_hom : I.IsHomogeneous 𝒯 :=
    Ideal.homogeneous_span _ _ fun x hx ↦ ⟨1, hGen₁_deg1 hx⟩
  have hPow_hom : ∀ i : ℕ, (I ^ i).IsHomogeneous 𝒯 := fun i ↦ by
    induction i with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top 𝒯
    | succ i ih => rw [pow_succ]; exact Ideal.IsHomogeneous.mul ih hI_hom
  let G := AssocGradedCarrier I
  let G_ij := assocGradedTotPiece 𝒯 I
  let 𝒢_tot := assocGradedTotGrade 𝒯 I
  let _ : SetLike.GradedMonoid 𝒢_tot :=
    { one_mem := by
        refine Submodule.mem_iSup_of_mem 0 ?_
        refine ⟨⟨1, I.mem_pow_zero 1⟩, SetLike.GradedOne.one_mem, ?_⟩
        exact AssocGradedCarrier.ext Ideal.AssociatedGraded.mk_zero_one
      mul_mem := fun j₁ j₂ g₁ g₂ hg₁ hg₂ ↦ by
        refine submodule_iSup_ind (fun i ↦ G_ij i j₁) hg₁
          (fun u ↦ u * g₂ ∈ 𝒢_tot (j₁ + j₂))
          (fun i₁ u₁ hu₁ ↦ ?_)
          (by rw [zero_mul]; exact (𝒢_tot _).zero_mem)
          (fun u₁ u₂ h₁ h₂ ↦ by rw [add_mul]; exact (𝒢_tot _).add_mem h₁ h₂)
          (fun a u hu ↦ by rw [smul_mul_assoc]; exact (𝒢_tot _).smul_mem a hu)
        rcases hu₁ with ⟨x₁, hx₁, rfl⟩
        refine submodule_iSup_ind (fun i ↦ G_ij i j₂) hg₂
          (fun v ↦ mkG (A := A) I i₁ x₁ * v ∈ 𝒢_tot (j₁ + j₂))
          (fun i₂ u₂ hu₂ ↦ ?_)
          (by rw [mul_zero]; exact (𝒢_tot _).zero_mem)
          (fun v₁ v₂ h₁ h₂ ↦ by rw [mul_add]; exact (𝒢_tot _).add_mem h₁ h₂)
          (fun a v hv ↦ by rw [mul_smul_comm]; exact (𝒢_tot _).smul_mem a hv)
        rcases hu₂ with ⟨x₂, hx₂, rfl⟩
        rw [mkG_mul_mkG]
        exact Submodule.mem_iSup_of_mem (i₁ + i₂)
          ⟨⟨x₁.1 * x₂.1, SetLike.GradedMul.mul_mem x₁.2 x₂.2⟩,
            SetLike.GradedMul.mul_mem hx₁ hx₂, rfl⟩ }
  let projPow : ∀ (i j : ℕ), ↥(I ^ i) →ₗ[A] ↥(I ^ i) := fun i j ↦
    { toFun x := ⟨(DirectSum.decompose 𝒯 x.1 j : T), hPow_hom i j x.2⟩
      map_add' x y := Subtype.ext (by
        change (DirectSum.decompose 𝒯 (x + y).1 j : T) =
          (DirectSum.decompose 𝒯 x.1 j : T) + (DirectSum.decompose 𝒯 y.1 j : T)
        rw [Submodule.coe_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add])
      map_smul' a x := Subtype.ext (by
        change (DirectSum.decompose 𝒯 (a • x).1 j : T) = a • (DirectSum.decompose 𝒯 x.1 j : T)
        rw [ideal_sub_coe_smul]
        have hlin :=
          map_smul (DirectSum.decomposeLinearEquiv 𝒯 : T ≃ₗ[A] ⨁ m, 𝒯 m) a x.1
        exact congrArg (fun w : ⨁ m, 𝒯 m ↦ (w j : T)) hlin) }
  let projPiece_ij : ∀ (i j : ℕ), I.GradedPiece i →ₗ[A] 𝒢_tot j := fun i j ↦
    let pre : ↥(I ^ i) →ₗ[A] 𝒢_tot j :=
      { toFun x := ⟨mkG (A := A) I i (projPow i j x),
          Submodule.mem_iSup_of_mem i ⟨projPow i j x, SetLike.coe_mem _, rfl⟩⟩
        map_add' x y := Subtype.ext (by
          change mkG I i (projPow i j (x + y)) =
            mkG I i (projPow i j x) + mkG I i (projPow i j y)
          rw [map_add, map_add])
        map_smul' a x := Subtype.ext (by
          change mkG I i (projPow i j (a • x)) = a • mkG I i (projPow i j x)
          rw [map_smul, map_smul]) }
    let K_T : Submodule T ↥(I ^ i) := Submodule.comap (I ^ i).subtype (I ^ (i + 1))
    have hker : ∀ z ∈ K_T, pre z = 0 := fun z hz ↦ by
      apply Subtype.ext
      change mkG (A := A) I i (projPow i j z) = 0
      rw [mkG_eq_zero_iff]
      exact hPow_hom (i + 1) j hz
    { toFun q := Quotient.liftOn' q pre fun x y hrel ↦ by
        have hdiff : x - y ∈ K_T := (Submodule.quotientRel_def K_T).mp hrel
        rw [← sub_eq_zero, ← map_sub]
        exact hker (x - y) hdiff
      map_add' q₁ q₂ := by
        obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        exact map_add pre x₁ x₂
      map_smul' a q := by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hsm : a • (Submodule.Quotient.mk x : I.GradedPiece i) =
            Submodule.Quotient.mk (a • x) := by
          rw [← algebraMap_smul T a (Submodule.Quotient.mk x : I.GradedPiece i),
            ← Submodule.Quotient.mk_smul, algebraMap_smul]
        rw [RingHom.id_apply, hsm]
        exact map_smul pre a x }
  let rawALin : G ≃ₗ[A] ⨁ i : ℕ, I.GradedPiece i :=
    { toFun g := g.raw
      invFun d := ⟨d⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' a g := by
        change (algebraMap T I.AssociatedGraded (algebraMap A T a)) * g.raw = a • g.raw
        rw [← algebraMap_smul T a g.raw, Algebra.smul_def] }
  let projTot : ∀ j : ℕ, G →ₗ[A] 𝒢_tot j := fun j ↦
    (DirectSum.toModule A ℕ (𝒢_tot j) fun i ↦ projPiece_ij i j).comp rawALin.toLinearMap
  have hprojTot_mkG : ∀ (j i : ℕ) (x : ↥(I ^ i)),
      (projTot j (mkG (A := A) I i x) : G) = mkG (A := A) I i (projPow i j x) := by
    intro j i x
    change ((DirectSum.toModule A ℕ (𝒢_tot j) fun m ↦ projPiece_ij m j)
      ((mkG (A := A) I i x).raw) : G) = _
    have hlof : DirectSum.of I.GradedPiece i (Submodule.Quotient.mk x) =
        DirectSum.lof A ℕ (fun m ↦ I.GradedPiece m) i (Submodule.Quotient.mk x) := rfl
    rw [mkG_raw, hlof, DirectSum.toModule_lof]
    rfl
  have hprojTot_mem : ∀ (j m : ℕ) (z : 𝒢_tot m),
      (projTot j z.1 : G) = if m = j then z.1 else 0 := by
    intro j m z
    refine submodule_iSup_ind (fun i ↦ G_ij i m) z.2
      (fun u ↦ (projTot j u : G) = if m = j then u else 0)
      (fun i u hu ↦ ?_)
      (by rw [map_zero, Submodule.coe_zero]; split_ifs <;> rfl)
      (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add, Submodule.coe_add, h₁, h₂]; split_ifs <;> simp)
      (fun a u hu ↦ by rw [map_smul, SetLike.val_smul, hu]; split_ifs <;> simp)
    rcases hu with ⟨x, hx, rfl⟩
    rw [hprojTot_mkG]
    by_cases hmj : m = j
    · subst hmj; rw [ite_eq_left rfl]
      exact congrArg (mkG I i) (Subtype.ext (DirectSum.decompose_of_mem_same 𝒯 hx))
    · rw [ite_eq_right hmj]
      have h0 : projPow i j x = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne 𝒯 hx hmj)
      rw [h0, map_zero]
  have hInt_𝒢_tot : DirectSum.IsInternal 𝒢_tot := by
    refine ⟨fun u v huv ↦ ?_, fun g ↦ ?_⟩
    · refine DFinsupp.ext fun j ↦ Subtype.ext ?_
      have hj := congrArg (fun z : G ↦ (projTot j z : G)) huv
      have heval : ∀ w : ⨁ m, 𝒢_tot m,
          (projTot j (DirectSum.coeAddMonoidHom 𝒢_tot w) : G) = (w j : G) := by
        intro w
        induction w using DirectSum.induction_on with
        | zero => simp
        | of m z =>
          rw [DirectSum.coeAddMonoidHom_of, hprojTot_mem]
          by_cases hmj : m = j
          · subst hmj; simp
          · simp [hmj, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmj)]
        | add w₁ w₂ h₁ h₂ =>
          rw [map_add, map_add, Submodule.coe_add, h₁, h₂, DirectSum.add_apply, Submodule.coe_add]
      rwa [heval, heval] at hj
    · rcases g with ⟨d⟩
      induction d using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | of i q =>
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        refine ⟨∑ j ∈ (DirectSum.decompose 𝒯 x.1).support,
          DirectSum.lof A ℕ (fun m ↦ 𝒢_tot m) j (projTot j (mkG (A := A) I i x)), ?_⟩
        rw [map_sum]
        simp only [DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
        have hsum_x : x = ∑ j ∈ (DirectSum.decompose 𝒯 x.1).support, projPow i j x :=
          Subtype.ext (by
            rw [Submodule.coe_sum]
            exact (DirectSum.sum_support_decompose 𝒯 x.1).symm)
        rw [of_gradedPiece_eq_mkG (A := A)]
        conv_rhs => rw [hsum_x, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hprojTot_mkG j i x
      | add d₁ d₂ ih₁ ih₂ =>
        obtain ⟨u₁, hu₁⟩ := ih₁
        obtain ⟨u₂, hu₂⟩ := ih₂
        exact ⟨u₁ + u₂, by rw [map_add]; exact congrArg₂ (· + ·) hu₁ hu₂⟩
  let instGA : GradedAlgebra 𝒢_tot := DirectSum.IsInternal.gradedAlgebra hInt_𝒢_tot
  refine ⟨instGA, (isStandardGraded_iff 𝒢_tot).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · change 𝒢_tot 0 ≤ (⊥ : Subalgebra A G).toSubmodule
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, hx0, rfl⟩
    cases i with
    | zero =>
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hSG_T.grade_zero_le x.1 hx0)
      refine Algebra.mem_bot.mpr ⟨a, AssocGradedCarrier.ext ?_⟩
      have hx_eq : x = ⟨algebraMap A T a, I.mem_pow_zero _⟩ := Subtype.ext ha.symm
      rw [hx_eq]
      exact (Ideal.AssociatedGraded.mk_zero ⟨algebraMap A T a, I.mem_pow_zero _⟩).symm
    | succ k =>
      have hx_zero : x = 0 := Subtype.ext (by
        rw [← DirectSum.decompose_of_mem_same 𝒯 hx0]
        exact hpow_lt (k + 1) x.2 0 (Nat.zero_lt_succ k))
      rw [hx_zero, map_zero]
      exact zero_mem _
  · intro a b hab
    have hraw :
        algebraMap T I.AssociatedGraded (algebraMap A T a - algebraMap A T b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg AssocGradedCarrier.raw hab
    have hmem_I : algebraMap A T (a - b) ∈ I := by
      rw [map_sub, ← Ideal.AssociatedGraded.algebraMap_eq_zero_iff]
      exact hraw
    have h0 : algebraMap A T (a - b) = 0 := by
      have hm0 : algebraMap A T (a - b) ∈ 𝒯 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
      rw [← DirectSum.decompose_of_mem_same 𝒯 hm0]
      exact hpow_lt 1 (pow_one I ▸ hmem_I) 0 Nat.zero_lt_one
    rw [← map_zero (algebraMap A T)] at h0
    exact sub_eq_zero.mp (hSG_T.injective_algebraMap h0)
  · rw [eq_top_iff]
    have hmk0_mem : ∀ s : T, mkG (A := A) I 0 ⟨s, I.mem_pow_zero s⟩ ∈
        Algebra.adjoin A (𝒢_tot 1 : Set G) := by
      let φ₀ : T →ₐ[A] G :=
        { toFun s := ⟨algebraMap T I.AssociatedGraded s⟩
          map_one' := AssocGradedCarrier.ext (map_one _)
          map_mul' s₁ s₂ := AssocGradedCarrier.ext (map_mul _ s₁ s₂)
          map_zero' := AssocGradedCarrier.ext (map_zero _)
          map_add' s₁ s₂ := AssocGradedCarrier.ext (map_add _ s₁ s₂)
          commutes' _ := rfl }
      intro s
      have hs_top : s ∈ Algebra.adjoin A (𝒯 1 : Set T) :=
        hSG_T.adjoin_grade_one ▸ Algebra.mem_top
      have hmk_eq : ∀ u : T, mkG (A := A) I 0 ⟨u, I.mem_pow_zero u⟩ = φ₀ u :=
        fun _ ↦ AssocGradedCarrier.ext (Ideal.AssociatedGraded.mk_zero _)
      rw [hmk_eq]
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs_top
      · intro y hy
        rw [← hmk_eq y]
        exact Algebra.subset_adjoin
          (Submodule.mem_iSup_of_mem 0 ⟨⟨y, I.mem_pow_zero y⟩, hy, rfl⟩)
      · intro a; exact Subalgebra.algebraMap_mem _ a
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_mul]; exact mul_mem h₁ h₂
    have hmk_pow_mem : ∀ (i : ℕ) (x : ↥(I ^ i)),
        mkG (A := A) I i x ∈ Algebra.adjoin A (𝒢_tot 1 : Set G) := by
      intro i
      induction i with
      | zero => exact fun x ↦ hmk0_mem x.1
      | succ i ih =>
        intro ⟨z, hz⟩
        have hz' : z ∈ I * I ^ i := by rwa [← pow_succ']
        have hmem' : ∀ (w : T), w ∈ I * I ^ i → ∀ (hw' : w ∈ I ^ (i + 1)),
            mkG (A := A) I (i + 1) ⟨w, hw'⟩ ∈ Algebra.adjoin A (𝒢_tot 1 : Set G) := by
          intro w hw
          induction hw using Submodule.mul_induction_on' with
          | mem_mul_mem u hu v hv =>
            change u ∈ Ideal.span Gen₁ at hu
            induction hu using Submodule.span_induction with
            | mem g hg =>
              intro hw'
              have hgI1 : g ∈ I ^ 1 := by rw [pow_one]; exact Ideal.subset_span hg
              have hprod : mkG (A := A) I (i + 1) ⟨g * v, hw'⟩ =
                  mkG (A := A) I 1 ⟨g, hgI1⟩ * mkG (A := A) I i ⟨v, hv⟩ := by
                rw [mkG_mul_mkG]
                exact mkG_congr (A := A) I (Nat.add_comm i 1) hw'
                  (SetLike.GradedMul.mul_mem hgI1 hv)
              rw [hprod]
              refine mul_mem (Algebra.subset_adjoin ?_) (ih ⟨v, hv⟩)
              exact Submodule.mem_iSup_of_mem 1 ⟨⟨g, hgI1⟩, hGen₁_deg1 hg, rfl⟩
            | zero =>
              intro hw'
              have h0 : (⟨0 * v, hw'⟩ : ↥(I ^ (i + 1))) = 0 := Subtype.ext (zero_mul v)
              rw [h0, map_zero]; exact zero_mem _
            | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
              intro hw'
              have h₁ : u₁ * v ∈ I ^ (i + 1) := pow_succ' I i ▸ Submodule.mul_mem_mul hu₁ hv
              have h₂ : u₂ * v ∈ I ^ (i + 1) := pow_succ' I i ▸ Submodule.mul_mem_mul hu₂ hv
              have hadd : (⟨(u₁ + u₂) * v, hw'⟩ : ↥(I ^ (i + 1))) = ⟨u₁ * v, h₁⟩ + ⟨u₂ * v, h₂⟩ :=
                Subtype.ext (add_mul u₁ u₂ v)
              rw [hadd, map_add]; exact add_mem (ih₁ h₁) (ih₂ h₂)
            | smul s u' hu' ih' =>
              intro hw'
              have hu'v : u' * v ∈ I ^ (i + 1) := pow_succ' I i ▸ Submodule.mul_mem_mul hu' hv
              have hmul_eq : (s • u') * v = s * (u' * v) := mul_assoc s u' v
              have hs_uv : s * (u' * v) ∈ I ^ (i + 1) := hmul_eq ▸ hw'
              have hsm : mkG (A := A) I (i + 1) ⟨(s • u') * v, hw'⟩ =
                  mkG (A := A) I 0 ⟨s, I.mem_pow_zero s⟩ *
                    mkG (A := A) I (i + 1) ⟨u' * v, hu'v⟩ := by
                rw [mkG_mul_mkG]
                have heq1 : mkG (A := A) I (i + 1) ⟨(s • u') * v, hw'⟩ =
                    mkG (A := A) I (i + 1) ⟨s * (u' * v), hs_uv⟩ :=
                  congrArg (mkG (A := A) I (i + 1)) (Subtype.ext hmul_eq)
                exact heq1.trans (mkG_congr (A := A) I (Nat.zero_add (i + 1)).symm hs_uv
                  (SetLike.GradedMul.mul_mem (I.mem_pow_zero s) hu'v))
              rw [hsm]
              exact mul_mem (hmk0_mem s) (ih' hu'v)
          | add w₁ hw₁ w₂ hw₂ ih₁ ih₂ =>
            intro hw'
            have h₁ : w₁ ∈ I ^ (i + 1) := pow_succ' I i ▸ hw₁
            have h₂ : w₂ ∈ I ^ (i + 1) := pow_succ' I i ▸ hw₂
            have hadd : (⟨w₁ + w₂, hw'⟩ : ↥(I ^ (i + 1))) = ⟨w₁, h₁⟩ + ⟨w₂, h₂⟩ := rfl
            rw [hadd, map_add]; exact add_mem (ih₁ h₁) (ih₂ h₂)
        exact hmem' z hz' hz
    rintro ⟨d⟩ -
    induction d using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i q =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [of_gradedPiece_eq_mkG (A := A)]
      exact hmk_pow_mem i x
    | add d₁ d₂ h₁ h₂ =>
      change (⟨d₁⟩ : G) + ⟨d₂⟩ ∈ _
      exact add_mem h₁ h₂
  · have hG1_eq : 𝒢_tot 1 = G_ij 0 1 ⊔ G_ij 1 1 := by
      apply le_antisymm
      · refine iSup_le fun i ↦ ?_
        match i with
        | 0 => exact le_sup_left
        | 1 => exact le_sup_right
        | k + 2 =>
          rintro _ ⟨x, hx1, rfl⟩
          have hx0 : x = 0 := Subtype.ext (by
            rw [← DirectSum.decompose_of_mem_same 𝒯 hx1]
            exact hpow_lt (k + 2) x.2 1 (by omega))
          rw [hx0, map_zero]
          exact Submodule.zero_mem _
      · exact sup_le (le_iSup (fun i ↦ G_ij i 1) 0) (le_iSup (fun i ↦ G_ij i 1) 1)
    have := hSG_T.finite_grade_one
    let V₀ : Submodule A ↥(I ^ 0) :=
      { carrier := { x : ↥(I ^ 0) | x.1 ∈ 𝒯 1 }
        add_mem' := fun hx hy ↦ (𝒯 1).add_mem hx hy
        zero_mem' := (𝒯 1).zero_mem
        smul_mem' := fun a {x} hx ↦ by
          change (a • x).1 ∈ 𝒯 1; rw [ideal_sub_coe_smul]; exact (𝒯 1).smul_mem a hx }
    let V₁ : Submodule A ↥(I ^ 1) :=
      { carrier := { x : ↥(I ^ 1) | x.1 ∈ 𝒯 1 }
        add_mem' := fun hx hy ↦ (𝒯 1).add_mem hx hy
        zero_mem' := (𝒯 1).zero_mem
        smul_mem' := fun a {x} hx ↦ by
          change (a • x).1 ∈ 𝒯 1; rw [ideal_sub_coe_smul]; exact (𝒯 1).smul_mem a hx }
    let emb₀ : ↥V₀ →ₗ[A] ↥(𝒯 1) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite A ↥V₀ :=
      Module.Finite.of_injective emb₀ fun x₁ x₂ h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(𝒯 1) → T) h))
    let emb₁ : ↥V₁ →ₗ[A] ↥(𝒯 1) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite A ↥V₁ :=
      Module.Finite.of_injective emb₁ fun x₁ x₂ h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(𝒯 1) → T) h))
    let map1 : (↥V₀ × ↥V₁) →ₗ[A] ↥(𝒢_tot 1) :=
      { toFun := fun (p : ↥V₀ × ↥V₁) ↦
          ⟨mkG I 0 p.1.1 + mkG I 1 p.2.1, by
            rw [hG1_eq]
            exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨p.1.1, p.1.2, rfl⟩)
              (Submodule.mem_sup_right ⟨p.2.1, p.2.2, rfl⟩)⟩
        map_add' := fun (p q : ↥V₀ × ↥V₁) ↦ Subtype.ext (by
          change mkG I 0 (p.1.1 + q.1.1) + mkG I 1 (p.2.1 + q.2.1) =
            (mkG I 0 p.1.1 + mkG I 1 p.2.1) + (mkG I 0 q.1.1 + mkG I 1 q.2.1)
          rw [map_add, map_add]; abel)
        map_smul' := fun a (p : ↥V₀ × ↥V₁) ↦ Subtype.ext (by
          change mkG I 0 (a • p.1.1) + mkG I 1 (a • p.2.1) =
            a • (mkG I 0 p.1.1 + mkG I 1 p.2.1)
          rw [map_smul, map_smul, smul_add]) }
    refine Module.Finite.of_surjective map1 fun z ↦ ?_
    have hz : z.1 ∈ G_ij 0 1 ⊔ G_ij 1 1 := hG1_eq ▸ z.2
    rcases Submodule.mem_sup.mp hz with ⟨u₀, ⟨x₀, hx₀, rfl⟩, u₁, ⟨x₁, hx₁, rfl⟩, hsum⟩
    exact ⟨(⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩), Subtype.ext hsum⟩

private lemma amao_construction_core {A R S M N : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮] [hSG : IsStandardGraded A 𝒮]
    (φ : R →ₐ[A] S) (hφ_gr : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module S N] [Module A N] [IsScalarTower A S N]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N}
    (hM : InGMod ℛ ℳ) (hN : InGMod 𝒮 𝒩)
    (ι : let _ : Module R N := Module.compHom N φ.toRingHom; M →ₗ[R] N)
    (hι_gr : let _ : Module R N := Module.compHom N φ.toRingHom; IsGradedHom ℳ 𝒩 ι) :
    let _ : Module R N := Module.compHom N φ.toRingHom
    let _ : IsScalarTower A R N :=
      ⟨fun a r y ↦ by
        change φ (a • r) • y = a • (φ r • y)
        rw [map_smul, smul_assoc]⟩
    ∃ (r₀ : ℕ) (G : Type u) (_ : CommRing G) (_ : Algebra A G)
      (𝒢_tot : ℕ → Submodule A G) (_ : GradedAlgebra 𝒢_tot) (_ : IsStandardGraded A 𝒢_tot)
      (L_star : Ideal G),
      L_star.IsHomogeneous 𝒢_tot ∧
      (IsLocalRing A → ringKrullDim G = ringKrullDim S) ∧
      (submoduleGrade (algSelfIntGrade 𝒢_tot) L_star 0 = ⊥) ∧
      (∀ k : ℕ,
        associatedPrimes A (quotientGrade 𝒩 (LinearMap.range ι) ((r₀ : ℤ) + (k : ℤ))) ⊆
          associatedPrimes A L_star) ∧
      (∀ k : ℕ,
        Module.length A (submoduleGrade (algSelfIntGrade 𝒢_tot) L_star ((k + 1 : ℕ) : ℤ)) =
        Module.length A (quotientGrade 𝒩 (LinearMap.range ι) ((r₀ : ℤ) + (k : ℤ)))) := by
  classical
  dsimp only
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N :=
    ⟨fun a r y ↦ by
      change φ (a • r) • y = a • (φ r • y)
      rw [map_smul, smul_assoc]⟩
  obtain ⟨r₀, N', _, _, _, _, 𝒩', hSMul_𝒩', _, hSG_𝒮til, M'_sub, Gen₁,
    hGen₁_deg1, hpow_lt, hpow_snd_iff, hquot_equiv⟩ :=
    amao_trivialExt_step φ hφ_gr hM hN ι hι_gr
  let 𝒮til : ℕ → Submodule A (TrivialExt S N') := trivialExtGrade 𝒮 𝒩'
  have : IsNoetherianRing (TrivialExt S N') := IsStandardGraded.isNoetherianRing 𝒮til
  let I : Ideal (TrivialExt S N') := Ideal.span Gen₁
  have hI_hom : I.IsHomogeneous 𝒮til :=
    Ideal.homogeneous_span _ _ fun x hx ↦ ⟨1, hGen₁_deg1 hx⟩
  have hI_irr : I ≤ (HomogeneousIdeal.irrelevant 𝒮til).toIdeal := by
    rw [Ideal.span_le]
    intro x hx
    exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒮til Nat.one_pos (hGen₁_deg1 hx)
  obtain ⟨instGA_tot, hSG_𝒢_tot⟩ := assocGraded_total_standardGraded hGen₁_deg1 hpow_lt
  let G := AssocGradedCarrier I
  let 𝒢_tot := assocGradedTotGrade 𝒮til I
  have : IsNoetherianRing G := IsStandardGraded.isNoetherianRing 𝒢_tot
  -- Step 5: Second-component homogeneous ideal `L^* ◁ G` and filtration of `𝒩' k ⧸ M'_sub k`
  let L_piece : ℕ → ℕ → Submodule A G := fun i j ↦
    match j with
    | 0 => ⊥
    | k + 1 =>
      if i < k + 1 then
        Submodule.map (mkG (A := A) I i)
          { carrier := { x : ↥(I ^ i) | x.1.fst = 0 ∧ x.1.snd ∈ 𝒩' k }
            add_mem' := fun {x y} ⟨f₁, s₁⟩ ⟨f₂, s₂⟩ ↦
              ⟨by change (x + y).1.fst = 0
                  rw [Submodule.coe_add, TrivialExt.fst_add, f₁, f₂, add_zero],
                (𝒩' k).add_mem s₁ s₂⟩
            zero_mem' := ⟨TrivialExt.fst_zero,
              TrivialExt.snd_zero (S := S) (W := N') ▸ (𝒩' k).zero_mem⟩
            smul_mem' := fun a {x} ⟨f₁, s₁⟩ ↦
              ⟨by change (a • x).1.fst = 0
                  rw [ideal_sub_coe_smul, TrivialExt.fst_smul, f₁, smul_zero],
                by change (a • x).1.snd ∈ 𝒩' k
                   rw [ideal_sub_coe_smul, TrivialExt.snd_smul]
                   exact (𝒩' k).smul_mem a s₁⟩ }
      else ⊥
  let ℒ_star : ℕ → Submodule A G := fun j ↦ ∑ i ∈ Finset.range j, L_piece i j
  have hL_piece_le : ∀ i j : ℕ, L_piece i j ≤ 𝒢_tot j := by
    intro i j
    cases j with
    | zero => exact bot_le
    | succ k =>
      dsimp only [L_piece]
      split_ifs with hik
      · rintro _ ⟨x, ⟨hf0, hs⟩, rfl⟩
        refine Submodule.mem_iSup_of_mem i ⟨x, ?_, rfl⟩
        change x.1 ∈ trivialExtGrade 𝒮 𝒩' (k + 1)
        rw [mem_trivialExtGrade_succ]
        exact ⟨hf0.symm ▸ (𝒮 (k + 1)).zero_mem, hs⟩
      · exact bot_le
  have hℒ_star_le : ∀ j : ℕ, ℒ_star j ≤ 𝒢_tot j :=
    fun j ↦ submodule_sum_le fun i _ ↦ hL_piece_le i j
  let L_star_A : Submodule A G := ⨆ j : ℕ, ℒ_star j
  have hmul_L_piece : ∀ (m d : ℕ) (y : ↥(I ^ m)), y.1 ∈ 𝒮til d →
      ∀ (i j : ℕ) {z : G}, z ∈ L_piece i j → mkG (A := A) I m y * z ∈ L_star_A := by
    intro m d y hyd i j z hz
    cases j with
    | zero =>
      rw [Submodule.mem_bot] at hz
      rw [hz, mul_zero]; exact L_star_A.zero_mem
    | succ k =>
      dsimp only [L_piece] at hz
      split_ifs at hz with hik
      · rcases hz with ⟨x, ⟨hxf, hxs⟩, rfl⟩
        rw [mkG_mul_mkG]
        rcases lt_or_ge d m with hdm_lt | hdm_ge
        · have hy0_val : y.1 = 0 := by
            rw [← DirectSum.decompose_of_mem_same 𝒮til hyd]
            exact hpow_lt m y.2 d hdm_lt
          have hprod0 : (⟨y.1 * x.1, SetLike.GradedMul.mul_mem y.2 x.2⟩ : ↥(I ^ (m + i))) = 0 :=
            Subtype.ext (by change y.1 * x.1 = 0; rw [hy0_val, zero_mul])
          rw [hprod0, map_zero]
          exact L_star_A.zero_mem
        · cases d with
          | zero =>
            have hm0 : m = 0 := by omega
            subst hm0
            have hyd0 := (mem_trivialExtGrade_zero 𝒮 𝒩' y.1).mp hyd
            obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hSG.grade_zero_le y.1.fst hyd0.1)
            refine Submodule.mem_iSup_of_mem (k + 1) ?_
            have hi_mem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr hik
            refine submodule_mem_sum_of_mem hi_mem ?_
            dsimp only [L_piece]
            rw [ite_eq_left hik]
            have hmem_yx : y.1 * x.1 ∈ I ^ i := (I ^ i).mul_mem_left y.1 x.2
            have hmem_yx0 : y.1 * x.1 ∈ I ^ (0 + i) := SetLike.GradedMul.mul_mem y.2 x.2
            have hcongr : mkG (A := A) I (0 + i) ⟨y.1 * x.1, hmem_yx0⟩ =
                mkG (A := A) I i ⟨y.1 * x.1, hmem_yx⟩ :=
              mkG_congr (A := A) I (Nat.zero_add i) hmem_yx0 hmem_yx
            rw [hcongr]
            refine ⟨⟨y.1 * x.1, hmem_yx⟩, ⟨?_, ?_⟩, rfl⟩
            · change (y.1 * x.1).fst = 0
              rw [TrivialExt.fst_mul, hxf, mul_zero]
            · change (y.1 * x.1).snd ∈ 𝒩' k
              rw [TrivialExt.snd_mul, hxf, zero_smul, add_zero, ← ha, algebraMap_smul]
              exact (𝒩' k).smul_mem a hxs
          | succ d' =>
            have hyd' := (mem_trivialExtGrade_succ 𝒮 𝒩' d' y.1).mp hyd
            have hmi_lt : m + i < (d' + 1 + k) + 1 := by omega
            refine Submodule.mem_iSup_of_mem ((d' + 1 + k) + 1) ?_
            have hmi_mem : m + i ∈ Finset.range ((d' + 1 + k) + 1) := Finset.mem_range.mpr hmi_lt
            refine submodule_mem_sum_of_mem hmi_mem ?_
            dsimp only [L_piece]
            rw [ite_eq_left hmi_lt]
            refine ⟨⟨y.1 * x.1, _⟩, ⟨?_, ?_⟩, rfl⟩
            · change (y.1 * x.1).fst = 0
              rw [TrivialExt.fst_mul, hxf, mul_zero]
            · change (y.1 * x.1).snd ∈ 𝒩' (d' + 1 + k)
              rw [TrivialExt.snd_mul, hxf, zero_smul, add_zero]
              exact @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩'
                hSMul_𝒩' (d' + 1) k y.1.fst x.1.snd hyd'.1 hxs
      · rw [Submodule.mem_bot] at hz
        rw [hz, mul_zero]; exact L_star_A.zero_mem
  let L_star : Ideal G :=
    { carrier := (L_star_A : Set G)
      add_mem' := L_star_A.add_mem
      zero_mem' := L_star_A.zero_mem
      smul_mem' := fun g {z} hz ↦ by
        rw [smul_eq_mul]
        have hg_sum : g = ∑ d ∈ (DirectSum.decompose 𝒢_tot g).support,
            (DirectSum.decompose 𝒢_tot g d : G) := (DirectSum.sum_support_decompose 𝒢_tot g).symm
        rw [hg_sum, Finset.sum_mul]
        refine L_star_A.sum_mem fun d _ ↦ ?_
        refine submodule_iSup_ind (fun m ↦ assocGradedTotPiece 𝒮til I m d) (SetLike.coe_mem _)
          (fun u ↦ u * z ∈ L_star_A)
          (fun m u hu ↦ ?_)
          (by rw [zero_mul]; exact L_star_A.zero_mem)
          (fun u₁ u₂ h₁ h₂ ↦ by rw [add_mul]; exact L_star_A.add_mem h₁ h₂)
          (fun a u hu ↦ by rw [smul_mul_assoc]; exact L_star_A.smul_mem a hu)
        rcases hu with ⟨y, hyd, rfl⟩
        refine submodule_iSup_ind ℒ_star hz
          (fun v ↦ mkG (A := A) I m y * v ∈ L_star_A)
          (fun j v hv ↦ ?_)
          (by rw [mul_zero]; exact L_star_A.zero_mem)
          (fun v₁ v₂ h₁ h₂ ↦ by rw [mul_add]; exact L_star_A.add_mem h₁ h₂)
          (fun a v hv ↦ by rw [mul_smul_comm]; exact L_star_A.smul_mem a hv)
        have hsum_le : ℒ_star j ≤
            (L_star_A.comap (LinearMap.mulLeft A (mkG (A := A) I m y))) :=
          submodule_sum_le fun i _ _ hv ↦ hmul_L_piece m d y hyd i j hv
        exact hsum_le hv }
  have hL_star_proj : ∀ (j : ℕ) {z : G}, z ∈ L_star →
      (DirectSum.decompose 𝒢_tot z j : G) ∈ ℒ_star j := by
    intro j z hz
    let π_j : G →ₗ[A] G :=
      (𝒢_tot j).subtype.comp
        ((DirectSum.component A ℕ (fun m ↦ 𝒢_tot m) j).comp
          (DirectSum.decomposeLinearEquiv 𝒢_tot).toLinearMap)
    change π_j z ∈ ℒ_star j
    refine submodule_iSup_ind ℒ_star hz
      (fun u ↦ π_j u ∈ ℒ_star j)
      (fun m u hu ↦ ?_)
      (by rw [map_zero]; exact (ℒ_star j).zero_mem)
      (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add]; exact (ℒ_star j).add_mem h₁ h₂)
      (fun a u hu ↦ by rw [map_smul]; exact (ℒ_star j).smul_mem a hu)
    have hu_deg : u ∈ 𝒢_tot m := hℒ_star_le m hu
    change (DirectSum.decompose 𝒢_tot u j : G) ∈ ℒ_star j
    by_cases hmj : m = j
    · subst hmj
      rw [DirectSum.decompose_of_mem_same 𝒢_tot hu_deg]
      exact hu
    · rw [DirectSum.decompose_of_mem_ne 𝒢_tot hu_deg hmj]
      exact (ℒ_star j).zero_mem
  have hL_star_hom : L_star.IsHomogeneous 𝒢_tot :=
    fun j _ hz ↦ Submodule.mem_iSup_of_mem j (hL_star_proj j hz)
  have hL_star_piece_equiv : ∀ j : ℕ,
      Nonempty (submoduleGrade (algSelfIntGrade 𝒢_tot) L_star (j : ℤ) ≃ₗ[A] ℒ_star j) := by
    intro j
    refine ⟨{
      toFun x := ⟨x.1.1, by
        have hx' : x.1.1 ∈ algSelfIntGrade 𝒢_tot (j : ℤ) := mem_submoduleGrade.mp x.2
        rw [algSelfIntGrade_nat] at hx'
        rw [← DirectSum.decompose_of_mem_same 𝒢_tot hx']
        exact hL_star_proj j x.1.2⟩
      invFun y := ⟨⟨y.1, Submodule.mem_iSup_of_mem j y.2⟩, by
        rw [mem_submoduleGrade, algSelfIntGrade_nat]
        exact hℒ_star_le j y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }⟩
  -- Step 6: Filtration `F_filt k` on `𝒩' k` and product isomorphism with `ℒ_star (k + 1)`
  let F_filt : ∀ k : ℕ, ℕ → Submodule A (𝒩' k) := fun k i ↦
    { carrier := { n : 𝒩' k | (⟨0, n.1⟩ : TrivialExt S N') ∈ I ^ i }
      add_mem' := fun {n₁ n₂} h₁ h₂ ↦ by
        change (⟨0, (n₁ + n₂).1⟩ : TrivialExt S N') ∈ I ^ i
        have hadd : (⟨0, (n₁ + n₂).1⟩ : TrivialExt S N') = ⟨0, n₁.1⟩ + ⟨0, n₂.1⟩ :=
          TrivialExt.ext (by rw [TrivialExt.fst_add, add_zero]) rfl
        rw [hadd]; exact (I ^ i).add_mem h₁ h₂
      zero_mem' := by
        change (⟨0, (0 : 𝒩' k).1⟩ : TrivialExt S N') ∈ I ^ i
        have h0 : (⟨0, (0 : 𝒩' k).1⟩ : TrivialExt S N') = 0 :=
          TrivialExt.ext TrivialExt.fst_zero.symm TrivialExt.snd_zero.symm
        rw [h0]; exact (I ^ i).zero_mem
      smul_mem' := fun a {n} hn ↦ by
        change (⟨0, (a • n).1⟩ : TrivialExt S N') ∈ I ^ i
        have hsm : (⟨0, (a • n).1⟩ : TrivialExt S N') =
            algebraMap A (TrivialExt S N') a * ⟨0, n.1⟩ :=
          TrivialExt.ext (by rw [TrivialExt.fst_mul, mul_zero])
            (by rw [TrivialExt.snd_mul, TrivialExt.fst_algebraMap, zero_smul, add_zero,
                  SetLike.val_smul, algebraMap_smul])
        rw [hsm]; exact (I ^ i).mul_mem_left _ hn }
  have hF_zero : ∀ k : ℕ, F_filt k 0 = ⊤ := fun k ↦ by
    ext n; simp [F_filt, pow_zero]
  have hF_anti : ∀ (k i : ℕ), F_filt k (i + 1) ≤ F_filt k i :=
    fun _ i _ hn ↦ Ideal.pow_le_pow_right (Nat.le_succ i) hn
  have hF_last : ∀ k : ℕ, F_filt k (k + 1) = (M'_sub k).comap (𝒩' k).subtype := by
    intro k
    ext n
    exact hpow_snd_iff k n
  have hℒ_prod_equiv : ∀ k : ℕ,
      Nonempty ((∀ i : Fin (k + 1), filtrationStepQuot (F_filt k) i.1) ≃ₗ[A]
        ℒ_star (k + 1)) := by
    intro k
    let toI : ∀ i : Fin (k + 1), ↥(F_filt k i.1) →ₗ[A] ↥(I ^ i.1) := fun i ↦
      { toFun n := ⟨⟨0, n.1.1⟩, n.2⟩
        map_add' n₁ n₂ := Subtype.ext (by
          change (⟨0, (n₁ + n₂).1.1⟩ : TrivialExt S N') = ⟨0, n₁.1.1⟩ + ⟨0, n₂.1.1⟩
          exact TrivialExt.ext (by rw [TrivialExt.fst_add, add_zero]) rfl)
        map_smul' a n := Subtype.ext (by
          rw [RingHom.id_apply, ideal_sub_coe_smul]
          change (⟨0, (a • n).1.1⟩ : TrivialExt S N') = a • ⟨0, n.1.1⟩
          exact TrivialExt.ext (by rw [TrivialExt.fst_smul, smul_zero]) rfl) }
    let stepToG : ∀ i : Fin (k + 1), filtrationStepQuot (F_filt k) i.1 →ₗ[A] ℒ_star (k + 1) :=
      fun i ↦
        let pre : ↥(F_filt k i.1) →ₗ[A] ℒ_star (k + 1) :=
          { toFun n := ⟨mkG (A := A) I i.1 (toI i n), by
              refine submodule_mem_sum_of_mem (Finset.mem_range.mpr i.2) ?_
              dsimp only [L_piece]
              rw [ite_eq_left i.2]
              exact ⟨toI i n, ⟨rfl, n.1.2⟩, rfl⟩⟩
            map_add' n₁ n₂ := Subtype.ext (by
              change mkG I i.1 (toI i (n₁ + n₂)) =
                mkG I i.1 (toI i n₁) + mkG I i.1 (toI i n₂)
              rw [map_add, map_add])
            map_smul' a n := Subtype.ext (by
              change mkG I i.1 (toI i (a • n)) = a • mkG I i.1 (toI i n)
              rw [map_smul, map_smul]) }
        have hker : (F_filt k (i.1 + 1)).comap (F_filt k i.1).subtype ≤ LinearMap.ker pre := by
          intro n hn
          rw [LinearMap.mem_ker, Subtype.ext_iff]
          change mkG (A := A) I i.1 (toI i n) = 0
          rwa [mkG_eq_zero_iff]
        ((F_filt k (i.1 + 1)).comap (F_filt k i.1).subtype).liftQ pre hker
    let Φ : (∀ i : Fin (k + 1), filtrationStepQuot (F_filt k) i.1) →ₗ[A] ℒ_star (k + 1) :=
      { toFun f := ∑ i : Fin (k + 1), stepToG i (f i)
        map_add' f₁ f₂ := by simp [Finset.sum_add_distrib]
        map_smul' a f := by simp [Finset.smul_sum] }
    have hraw_coord_ne : ∀ (i m : Fin (k + 1)) (q : filtrationStepQuot (F_filt k) i.1),
        i ≠ m → (stepToG i q).1.raw m.1 = 0 := by
      intro i m q him
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ q
      change (mkG (A := A) I i.1 (toI i n)).raw m.1 = 0
      rw [mkG_raw]
      exact DirectSum.of_eq_of_ne _ _ _ (fun h ↦ him (Fin.ext h.symm))
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro f hf
      rw [Submodule.mem_bot]
      funext i
      have hcoord : ((Φ f).1).raw i.1 = 0 := by
        rw [LinearMap.mem_ker.mp hf]; rfl
      have hsum_raw : ((Φ f).1).raw i.1 = ∑ j : Fin (k + 1), (stepToG j (f j)).1.raw i.1 := by
        change ((∑ j : Fin (k + 1), stepToG j (f j) : ℒ_star (k + 1)).1).raw i.1 = _
        rw [Submodule.coe_sum]
        change (assocGradedRawRingEquiv I (∑ j : Fin (k + 1), (stepToG j (f j)).1)) i.1 = _
        rw [map_sum, DFinsupp.finsetSum_apply]
        rfl
      rw [hsum_raw, Finset.sum_eq_single i] at hcoord
      · obtain ⟨n, hfn⟩ := Submodule.mkQ_surjective _ (f i)
        rw [← hfn] at hcoord ⊢
        have hmk0 : mkG (A := A) I i.1 (toI i n) = 0 := by
          apply AssocGradedCarrier.ext
          ext m
          by_cases him : i.1 = m
          · subst him; exact hcoord
          · rw [mkG_raw]
            change (DirectSum.of I.GradedPiece i.1 _) m = (0 : I.AssociatedGraded) m
            rw [DirectSum.zero_apply]
            exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm him)
        rw [mkG_eq_zero_iff] at hmk0
        change Submodule.mkQ _ n = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hmk0
      · intro j _ hji
        exact hraw_coord_ne j i (f j) hji
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hΦ_surj : Function.Surjective Φ := by
      have hrange_eq : LinearMap.range (ℒ_star (k + 1) |>.subtype.comp Φ) = ℒ_star (k + 1) := by
        apply le_antisymm
        · rintro _ ⟨f, rfl⟩; exact (Φ f).2
        · refine submodule_sum_le fun i hi ↦ ?_
          have hi_lt : i < k + 1 := Finset.mem_range.mp hi
          dsimp only [L_piece]
          rw [ite_eq_left hi_lt]
          rintro _ ⟨x, ⟨hxf, hxs⟩, rfl⟩
          let idx : Fin (k + 1) := ⟨i, hi_lt⟩
          let n_elem : ↥(F_filt k idx.1) := ⟨⟨x.1.snd, hxs⟩, by
            change (⟨0, x.1.snd⟩ : TrivialExt S N') ∈ I ^ i
            have hx_eq : (⟨0, x.1.snd⟩ : TrivialExt S N') = x.1 :=
              TrivialExt.ext hxf.symm rfl
            rw [hx_eq]; exact x.2⟩
          let q_elem : filtrationStepQuot (F_filt k) idx.1 := Submodule.Quotient.mk n_elem
          let f_elem : ∀ j : Fin (k + 1), filtrationStepQuot (F_filt k) j.1 :=
            Pi.single idx q_elem
          refine ⟨f_elem, ?_⟩
          change (∑ j : Fin (k + 1), stepToG j (f_elem j) : ℒ_star (k + 1)).1 = mkG (A := A) I i x
          rw [Submodule.coe_sum, Finset.sum_eq_single idx]
          · simp only [f_elem, Pi.single_eq_same]
            change mkG (A := A) I i (toI idx n_elem) = mkG (A := A) I i x
            exact congrArg (mkG (A := A) I i) (Subtype.ext (TrivialExt.ext hxf.symm rfl))
          · intro j _ hj; simp only [f_elem, Pi.single_eq_of_ne hj, map_zero, Submodule.coe_zero]
          · intro hnot; exact absurd (Finset.mem_univ idx) hnot
      intro y
      obtain ⟨f, hf⟩ := hrange_eq.ge y.2
      exact ⟨f, Subtype.ext hf⟩
    exact ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩
  refine ⟨r₀, G, inferInstance, inferInstance, 𝒢_tot, instGA_tot, hSG_𝒢_tot, L_star,
    hL_star_hom, ?_, ?_, ?_, ?_⟩
  · intro _
    have hdim_G : ringKrullDim G = ringKrullDim I.AssociatedGraded :=
      ringKrullDim_eq_of_ringEquiv (assocGradedRawRingEquiv I)
    have hdim_AG : ringKrullDim I.AssociatedGraded = ringKrullDim (TrivialExt S N') :=
      ringKrullDim_associatedGraded_eq 𝒮til hSG_𝒮til.grade_zero_le hI_hom hI_irr
    rw [hdim_G, hdim_AG, ringKrullDim_trivialExt]
  · obtain ⟨e₀⟩ := hL_star_piece_equiv 0
    have hℒ0 : ℒ_star 0 = ⊥ := Finset.sum_range_zero _
    rw [eq_bot_iff]
    intro x hx
    let val_y : G := (e₀ ⟨x, hx⟩).1
    have hm : val_y ∈ ℒ_star 0 := (e₀ ⟨x, hx⟩).2
    rw [hℒ0, Submodule.mem_bot] at hm
    have hy : e₀ ⟨x, hx⟩ = 0 := Subtype.ext hm
    have hx0 : (⟨x, hx⟩ : submoduleGrade (algSelfIntGrade 𝒢_tot) L_star 0) = 0 :=
      e₀.injective (hy.trans (map_zero e₀).symm)
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val hx0
  · intro k
    obtain ⟨eqv_q⟩ := hquot_equiv k
    obtain ⟨eqv_prod⟩ := hℒ_prod_equiv k
    obtain ⟨eqv_piece⟩ := hL_star_piece_equiv (k + 1)
    rw [LinearEquiv.AssociatedPrimes.eq eqv_q, ← hF_last k]
    refine (associatedPrimes_filtration_subset (F_filt k) (hF_zero k) (hF_anti k) (k + 1)).trans ?_
    refine Set.iUnion_subset fun i ↦ ?_
    have hinj_coord : Function.Injective
        (LinearMap.single A (fun j : Fin (k + 1) ↦ filtrationStepQuot (F_filt k) j.1) i) :=
      fun u v huv ↦ by
        have h := congr_fun huv i
        simpa only [LinearMap.coe_single, Pi.single_eq_same] using h
    have hsub1 := associatedPrimes.subset_of_injective hinj_coord
    rw [LinearEquiv.AssociatedPrimes.eq eqv_prod,
      ← LinearEquiv.AssociatedPrimes.eq eqv_piece] at hsub1
    exact hsub1.trans (associatedPrimes.subset_of_injective (Submodule.injective_subtype _))
  · intro k
    obtain ⟨eqv_q⟩ := hquot_equiv k
    obtain ⟨eqv_prod⟩ := hℒ_prod_equiv k
    obtain ⟨eqv_piece⟩ := hL_star_piece_equiv (k + 1)
    rw [eqv_piece.length_eq, ← eqv_prod.length_eq, Module.length_pi_of_fintype,
      eqv_q.length_eq, ← hF_last k]
    exact (length_filtration_eq_sum (F_filt k) (hF_zero k) (hF_anti k) (k + 1)).symm

/-- **Theorem 5.2(1) (`\label{amao}`)**: Let `A` be a Noetherian ring, `ℛ → 𝒮` a graded morphism of
standard graded `A`-algebras, `M ∈ gmod(ℛ)`, `N ∈ gmod(𝒮)`, and `ι : M →ₗ[R] N` a graded `R`-linear
map (such as an inclusion `M ⊆ N`). Then `Ass_A(N ⧸ range ι)` is finite. -/
theorem amao_associatedPrimes_finite {A R S M N : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮] [IsStandardGraded A 𝒮]
    (φ : R →ₐ[A] S) (hφ_gr : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module S N] [Module A N] [IsScalarTower A S N]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N}
    (hM : InGMod ℛ ℳ) (hN : InGMod 𝒮 𝒩)
    (ι : let _ : Module R N := Module.compHom N φ.toRingHom; M →ₗ[R] N)
    (hι_gr : let _ : Module R N := Module.compHom N φ.toRingHom; IsGradedHom ℳ 𝒩 ι) :
    let _ : Module R N := Module.compHom N φ.toRingHom
    let _ : IsScalarTower A R N :=
      ⟨fun a r y ↦ by change φ (a • r) • y = a • (φ r • y); rw [map_smul, smul_assoc]⟩
    (associatedPrimes A (N ⧸ LinearMap.range ι)).Finite := by
  classical
  dsimp only
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N :=
    ⟨fun a r y ↦ by change φ (a • r) • y = a • (φ r • y); rw [map_smul, smul_assoc]⟩
  let _ := hM.isGradedMod
  let _ := hN.isGradedMod
  let _ := hN.isGradedMod.decomposition
  have hModN_R : IsGradedMod ℛ 𝒩 :=
    ⟨hN.isGradedMod.isInternal, ⟨fun m n r x hr hx ↦
      @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ N _ _ _ _ 𝒮 𝒩 hN.isGradedMod.graded_smul m n
        (φ r) x (hφ_gr m r hr) hx⟩⟩
  let 𝒬 := quotientGrade 𝒩 (LinearMap.range ι)
  have hModQ_R : IsGradedMod ℛ 𝒬 :=
    isGradedMod_quotientGrade (ℛ := ℛ) (IsHomogeneousSubmodule.range (ℛ := ℛ) hι_gr)
  have hcore := amao_construction_core φ hφ_gr hM hN ι hι_gr
  dsimp only at hcore
  obtain ⟨r₀, G, _, _, 𝒢_tot, _, _, L_star, _, _, _, hass_ge, _⟩ := hcore
  have : IsNoetherianRing G := IsStandardGraded.isNoetherianRing 𝒢_tot
  have hL_fin : (associatedPrimes A L_star).Finite :=
    associatedPrimes_restrictScalars_finite (R := A) (S := G) (M := L_star)
  obtain ⟨n_neg, hn_neg⟩ := hN.eventually_bot_neg
  have hQ_neg : ∀ n < n_neg, 𝒬 n = ⊥ := by
    intro n hn
    rw [eq_bot_iff]
    intro q hq
    rcases mem_quotientGrade.mp hq with ⟨y, hy, rfl⟩
    rw [hn_neg n hn, Submodule.mem_bot] at hy
    rw [hy, map_zero, Submodule.mem_bot]
  have hQ_fin_piece : ∀ n : ℤ, (associatedPrimes A (𝒬 n)).Finite := by
    intro n
    have := hN.moduleFinite_grade n
    have : Module.Finite A (𝒬 n) :=
      Module.Finite.of_surjective
        (gradedPieceLinearMap (isGradedHom_mkQ 𝒩 (LinearMap.range ι)) n)
        (surjective_gradedPieceLinearMap (ℛ := ℛ) (isGradedHom_mkQ 𝒩 (LinearMap.range ι))
          (Submodule.mkQ_surjective _) n)
    exact associatedPrimes.finite A (𝒬 n)
  let S_idx : Finset ℤ :=
    (Finset.range ((r₀ : ℤ) - n_neg).toNat).image fun k : ℕ ↦ n_neg + (k : ℤ)
  let S_low : Set (Ideal A) := ⋃ n ∈ S_idx, associatedPrimes A (𝒬 n)
  have hlow_fin : S_low.Finite :=
    S_idx.finite_toSet.biUnion fun n _ ↦ hQ_fin_piece n
  refine (hlow_fin.union hL_fin).subset ?_
  rw [associatedPrimes_graded_eq_iUnion ℛ 𝒬]
  refine Set.iUnion_subset fun n ↦ ?_
  rcases lt_or_ge n n_neg with hn_lt | hn_ge
  · have : Subsingleton (𝒬 n) := by rw [hQ_neg n hn_lt]; infer_instance
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.empty_subset _
  · rcases lt_or_ge n (r₀ : ℤ) with hr_lt | hr_ge
    · refine fun P hP ↦ Or.inl (Set.mem_biUnion ?_ hP)
      exact Finset.mem_image.mpr ⟨(n - n_neg).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · let k : ℕ := (n - (r₀ : ℤ)).toNat
      have hnk : n = (r₀ : ℤ) + (k : ℤ) := by omega
      rw [hnk]
      exact fun P hP ↦ Or.inr (hass_ge k hP)

/-- **Theorem 5.2(2) (`\label{amao}`)**: Under the hypotheses of Theorem 5.2, if `(A, 𝔪)` is local
and `ℓ_A((N ⧸ range ι)_n) < ∞` for all `n ∈ ℤ`, then `n ↦ ℓ_A((N ⧸ range ι)_n)` is of polynomial
type with dimension bound `ringKrullDim S` (`deg ≤ dim S - 1`). -/
theorem amao_hilbertPoly_of_finiteLength {A R S M N : Type u}
    [CommRing A] [IsLocalRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮] [IsStandardGraded A 𝒮]
    (φ : R →ₐ[A] S) (hφ_gr : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module S N] [Module A N] [IsScalarTower A S N]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N}
    (hM : InGMod ℛ ℳ) (hN : InGMod 𝒮 𝒩)
    (ι : let _ : Module R N := Module.compHom N φ.toRingHom; M →ₗ[R] N)
    (hι_gr : let _ : Module R N := Module.compHom N φ.toRingHom; IsGradedHom ℳ 𝒩 ι)
    (hfl : let _ : Module R N := Module.compHom N φ.toRingHom
      let _ : IsScalarTower A R N :=
        ⟨fun a r y ↦ by change φ (a • r) • y = a • (φ r • y); rw [map_smul, smul_assoc]⟩
      ∀ n : ℤ, IsFiniteLength A (quotientGrade 𝒩 (LinearMap.range ι) n)) :
    let _ : Module R N := Module.compHom N φ.toRingHom
    let _ : IsScalarTower A R N :=
      ⟨fun a r y ↦ by change φ (a • r) • y = a • (φ r • y); rw [map_smul, smul_assoc]⟩
    IsPolynomialTypeOfDimBound (ringKrullDim S)
      (fun n : ℕ ↦ (Module.length A (quotientGrade 𝒩 (LinearMap.range ι) (n : ℤ))).toNat) := by
  dsimp only
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N :=
    ⟨fun a r y ↦ by change φ (a • r) • y = a • (φ r • y); rw [map_smul, smul_assoc]⟩
  have hcore := amao_construction_core φ hφ_gr hM hN ι hι_gr
  dsimp only at hcore
  obtain ⟨r₀, G, _, _, 𝒢_tot, _, _, L_star, hL_hom, hdim_eq, hL0_bot, _, hlen_eq⟩ := hcore
  let _ := isGradedMod_algSelfIntGrade 𝒢_tot
  let ℒ_int := submoduleGrade (algSelfIntGrade 𝒢_tot) L_star
  have hL_gmod : InGMod 𝒢_tot ℒ_int := homogeneousIdeal_inGMod 𝒢_tot L_star hL_hom
  have hℒ_fl : ∀ n : ℤ, IsFiniteLength A (ℒ_int n) := by
    intro n
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      cases n with
      | zero =>
        change IsFiniteLength A (submoduleGrade (algSelfIntGrade 𝒢_tot) L_star 0)
        rw [hL0_bot]
        exact Module.length_ne_top_iff.mp (by simp [Module.length_eq_zero])
      | succ k =>
        apply Module.length_ne_top_iff.mp
        change Module.length A (submoduleGrade (algSelfIntGrade 𝒢_tot) L_star ((k + 1 : ℕ) : ℤ)) ≠ ⊤
        rw [hlen_eq k]
        exact Module.length_ne_top_iff.mpr (hfl ((r₀ : ℤ) + (k : ℤ)))
    · have hbot : ℒ_int n = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hx' := mem_submoduleGrade.mp hx
        simp only [algSelfIntGrade, ite_eq_right hn, Submodule.mem_bot] at hx'
        rw [Submodule.mem_bot]
        exact Subtype.ext hx'
      rw [hbot]
      exact Module.length_ne_top_iff.mp (by simp [Module.length_eq_zero])
  have hpoly_L := hilbertPoly_inGMod_of_finiteLength hL_gmod hℒ_fl
  rw [hdim_eq inferInstance] at hpoly_L
  have hshift1 := hpoly_L.shift_add 1
  have hshift_eq : IsPolynomialTypeOfDimBound (ringKrullDim S)
      (fun k : ℕ ↦ (Module.length A
        (quotientGrade 𝒩 (LinearMap.range ι) ((k + r₀ : ℕ) : ℤ))).toNat) := by
    refine hshift1.of_eventually_eq ⟨0, fun k _ ↦ ?_⟩
    have hdeg : ((k + r₀ : ℕ) : ℤ) = (r₀ : ℤ) + (k : ℤ) := by omega
    rw [hdeg, ← hlen_eq k]
  exact IsPolynomialTypeOfDimBound.shift r₀ hshift_eq

/-- Every `X ∈ 𝔄(ℛ)(1)` has finite `Ass_A(X)` (Corollary of Theorem 5.2(1)). -/
theorem InCatA1.associatedPrimes_finite {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA1 ℛ 𝒳) :
    (associatedPrimes A X).Finite := by
  rcases inCatA1_iff.mp hX with
    ⟨_, S, _, _, 𝒮, _, _, φ, _, hφ_gr, M, _, _, _, _, ℳ, N, _, _, _, _, 𝒩,
      hM, hN, ι, _, hι_gr, e, _⟩
  let _ : Module R N := Module.compHom N φ.toRingHom
  have : IsScalarTower A R N :=
    ⟨fun a r y ↦ by change φ (a • r) • y = a • (φ r • y); rw [map_smul, smul_assoc]⟩
  rw [← LinearEquiv.AssociatedPrimes.eq (e.restrictScalars A)]
  exact amao_associatedPrimes_finite φ hφ_gr hM hN ι hι_gr

/-- Over a local Noetherian ring `A`, if `X ∈ 𝔄(ℛ)(1)` has finite-length graded pieces, then
`n ↦ ℓ_A(𝒳 n)` is of polynomial type (Corollary of Theorem 5.2(2)). -/
theorem InCatA1.hilbertPoly_of_finiteLength {A R X : Type u}
    [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA1 ℛ 𝒳)
    (hfl : ∀ n : ℤ, IsFiniteLength A (𝒳 n)) :
    IsPolynomialType (fun n : ℕ ↦ (Module.length A (𝒳 (n : ℤ))).toNat) := by
  rcases inCatA1_iff.mp hX with
    ⟨_, S, _, _, 𝒮, _, _, φ, _, hφ_gr, M, _, _, _, _, ℳ, N, _, _, _, _, 𝒩,
      hM, hN, ι, _, hι_gr, e, he⟩
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N :=
    ⟨fun a r y ↦ by change φ (a • r) • y = a • (φ r • y); rw [map_smul, smul_assoc]⟩
  have heqv_n : ∀ n : ℤ, Nonempty (quotientGrade 𝒩 (LinearMap.range ι) n ≃ₗ[A] 𝒳 n) :=
    fun n ↦ ⟨gradedPieceLinearEquiv he n⟩
  have hfl_Q : ∀ n : ℤ, IsFiniteLength A (quotientGrade 𝒩 (LinearMap.range ι) n) := by
    intro n
    obtain ⟨eqv⟩ := heqv_n n
    apply Module.length_ne_top_iff.mp
    rw [eqv.length_eq]
    exact Module.length_ne_top_iff.mpr (hfl n)
  have hpoly := (amao_hilbertPoly_of_finiteLength φ hφ_gr hM hN ι hι_gr hfl_Q).isPolynomialType
  obtain ⟨P, n₀, hP⟩ := (isPolynomialType_iff _).mp hpoly
  refine (isPolynomialType_iff _).mpr ⟨P, n₀, fun n hn ↦ ?_⟩
  obtain ⟨eqv⟩ := heqv_n (n : ℤ)
  rw [← eqv.length_eq]
  exact hP n hn

end AmaoTheorem

end Papers.arxiv_2401_02751
