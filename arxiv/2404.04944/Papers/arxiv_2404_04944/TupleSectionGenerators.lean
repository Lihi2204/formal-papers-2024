module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Panov, "Fields of $U$-invariants of
   matrix tuples", arXiv:2404.04944, https://arxiv.org/abs/2404.04944. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04944.SingleSectionGenerators
public import Papers.arxiv_2404_04944.TupleSectionStep

import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Matrix-Tuple Section Generators (`arXiv:2404.04944`)

This module defines the restriction `π(B)` of the matrix-tuple `U`-invariant generating family `B`
to the anti-triangular section `S_H` (`piTupleGenerators`) and proves by induction on the tuple
length `m` that `π(B)` freely generates the rational function field `K(S_H)` over any base field
`K` (`piTupleGenerators_isFreeGeneratingFamily`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_04944

/-! ## Section-Restricted Tuple Generating Family -/

/-- The restriction `π(B)` of the matrix-tuple generating family `B` to the section `S_H`,
viewed as a family of elements in the rational function field `K(S_H)`. -/
noncomputable def piTupleGenerators (K : Type*) [Field K] (m n : ℕ) :
    TupleGenIdx m n → TupleSectionRat K m n
  | Sum.inl (⟨l, _⟩, ⟨(i, k), _⟩) =>
    toTupleSectionRat K m n
      (piSectionAlgHom K m n
        (invPolyP (genericMatrix K m n ⟨0, by omega⟩) (genericMatrix K m n l) i k))
  | Sum.inr (Sum.inl (l, ⟨(i, k), _⟩)) =>
    toTupleSectionRat K m n
      (piSectionAlgHom K m n (invPolyP₁ (genericMatrix K m n l) i k))
  | Sum.inr (Sum.inr (l, k)) =>
    toTupleSectionRat K m n
      (piSectionAlgHom K m n (cornerMinor (genericMatrix K m n l) k))

/-- Evaluation of `piTupleGenerators` on the `P_{ik}(X_0, X_l)` summand. -/
@[simp]
lemma piTupleGenerators_inl (K : Type*) [Field K] (m n : ℕ)
    (l : {l : Fin m // 0 < l.val}) (p : AntiStrictLowerIdx n) :
    piTupleGenerators K m n (Sum.inl (l, p)) =
      toTupleSectionRat K m n
        (piSectionAlgHom K m n
          (invPolyP (genericMatrix K m n ⟨0,
            by omega⟩) (genericMatrix K m n l.1) p.1.1 p.1.2)) := by
  unfold piTupleGenerators
  rfl

/-- Evaluation of `piTupleGenerators` on the `P_{ik}(X_l)` summand. -/
@[simp]
lemma piTupleGenerators_inr_inl (K : Type*) [Field K] (m n : ℕ)
    (l : Fin m) (p : AntiStrictLowerIdx n) :
    piTupleGenerators K m n (Sum.inr (Sum.inl (l, p))) =
      toTupleSectionRat K m n
        (piSectionAlgHom K m n (invPolyP₁ (genericMatrix K m n l) p.1.1 p.1.2)) := by
  unfold piTupleGenerators
  rfl

/-- Evaluation of `piTupleGenerators` on the `D_k(X_l)` summand. -/
@[simp]
lemma piTupleGenerators_inr_inr (K : Type*) [Field K] (m n : ℕ) (l : Fin m) (k : Fin n) :
    piTupleGenerators K m n (Sum.inr (Sum.inr (l, k))) =
      toTupleSectionRat K m n
        (piSectionAlgHom K m n (cornerMinor (genericMatrix K m n l) k)) := by
  unfold piTupleGenerators
  rfl

/-! ## Base Cases `m = 0` and `m = 1` -/

private lemma piTupleGenerators_isFreeGeneratingFamily_zero (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (piTupleGenerators K 0 n) := by
  have : IsEmpty (TupleSectionIdx 0 n) := ⟨fun ⟨⟨l, _, _⟩, _⟩ ↦ Fin.elim0 l⟩
  have : IsEmpty (TupleGenIdx 0 n) :=
    ⟨fun x ↦ by rcases x with ⟨⟨l, _⟩, _⟩ | (⟨l, _⟩ | ⟨l, _⟩) <;> exact Fin.elim0 l⟩
  let e : TupleGenIdx 0 n ≃ TupleSectionIdx 0 n := Equiv.equivOfIsEmpty _ _
  have heq : piTupleGenerators K 0 n =
      (fun i : TupleSectionIdx 0 n ↦
        algebraMap (TupleSectionPoly K 0 n) (TupleSectionRat K 0 n) (MvPolynomial.X i)) ∘ e := by
    ext x
    exact isEmptyElim x
  rw [heq]
  exact (Algebra.isFreeGeneratingFamily_equiv e).mpr
    (isFreeGeneratingFamily_fractionRing_X K (TupleSectionIdx 0 n))

private def tupleGenIdxOneEquiv (n : ℕ) : TupleGenIdx 1 n ≃ SingleGenIdx n where
  toFun
    | Sum.inl (⟨l, hl⟩, _) => absurd l.isLt (by omega)
    | Sum.inr (Sum.inl (_, p)) => Sum.inl p
    | Sum.inr (Sum.inr (_, k)) => Sum.inr k
  invFun
    | Sum.inl p => Sum.inr (Sum.inl (0, p))
    | Sum.inr k => Sum.inr (Sum.inr (0, k))
  left_inv x := by
    rcases x with ⟨⟨l, hl⟩, _⟩ | (⟨l, p⟩ | ⟨l, k⟩)
    · exact absurd l.isLt (by omega)
    · simp [Subsingleton.elim l 0]
    · simp [Subsingleton.elim l 0]
  right_inv x := by
    rcases x with p | k <;> rfl

private lemma piTupleGenerators_isFreeGeneratingFamily_one (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (piTupleGenerators K 1 n) := by
  have heq : piTupleGenerators K 1 n = piSingleGenerators K n ∘ tupleGenIdxOneEquiv n := by
    ext x
    rcases x with ⟨⟨l, hl⟩, _⟩ | (⟨l, p⟩ | ⟨l, k⟩)
    · exact absurd l.isLt (by omega)
    · simp [Subsingleton.elim l 0, tupleGenIdxOneEquiv]
    · simp [Subsingleton.elim l 0, tupleGenIdxOneEquiv]
  rw [heq]
  exact (Algebra.isFreeGeneratingFamily_equiv (tupleGenIdxOneEquiv n)).mpr
    (piSingleGenerators_isFreeGeneratingFamily K n)

/-! ## Inductive Step `m₁ → m₁ + 1` for `0 < m₁` -/

private lemma map_genericMatrix_eq_sectionTupleMatrix (K : Type*) [Field K] (m n : ℕ) (l : Fin m) :
    (genericMatrix K m n l).map (piSectionAlgHom K m n).toRingHom =
      sectionTupleMatrix K m n l := by
  ext i j
  simp [Matrix.map_apply, genericMatrix_apply, piSectionAlgHom_X, sectionTupleMatrix_apply]

private def secInl (m₁ n : ℕ) : TupleSectionIdx m₁ n → TupleSectionIdx (m₁ + 1) n :=
  fun ⟨(l, i, j), h⟩ ↦ ⟨(l.castSucc, i, j), fun hl ↦ h (by simpa using hl)⟩

private lemma secInl_injective (m₁ n : ℕ) : Function.Injective (secInl m₁ n) := by
  rintro ⟨⟨l₁, i₁, j₁⟩, _⟩ ⟨⟨l₂, i₂, j₂⟩, _⟩ h
  have h' := congrArg Subtype.val h
  simp only [secInl, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (Fin.castSucc_injective m₁ h'.1) (Prod.ext h'.2.1 h'.2.2))

private def secInr (m₁ n : ℕ) (hm₁ : 0 < m₁) : Fin n × Fin n → TupleSectionIdx (m₁ + 1) n :=
  fun (i, j) ↦ ⟨(Fin.last m₁, i, j), fun hl ↦ by simp only [Fin.val_last] at hl; omega⟩

private def tupleSectionIdxSuccEquiv (m₁ n : ℕ) (hm₁ : 0 < m₁) :
    TupleSectionIdx m₁ n ⊕ (Fin n × Fin n) ≃ TupleSectionIdx (m₁ + 1) n where
  toFun := Sum.elim (secInl m₁ n) (secInr m₁ n hm₁)
  invFun := fun ⟨(l, i, j), h⟩ ↦
    if hlt : l.val < m₁ then Sum.inl ⟨(⟨l.val, hlt⟩, i, j), fun hl ↦ h hl⟩
    else Sum.inr (i, j)
  left_inv x := by
    rcases x with ⟨⟨l, i, j⟩, h⟩ | ⟨i, j⟩
    · simp only [Sum.elim_inl, secInl, Fin.val_castSucc, l.isLt, ↓reduceDIte, Fin.eta]
    · simp only [Sum.elim_inr, secInr, Fin.val_last, lt_irrefl, ↓reduceDIte]
  right_inv x := by
    rcases x with ⟨⟨l, i, j⟩, h⟩
    by_cases hlt : l.val < m₁
    · simp only [hlt, ↓reduceDIte, Sum.elim_inl, secInl]
      exact Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
    · simp only [hlt, ↓reduceDIte, Sum.elim_inr, secInr]
      exact Subtype.ext (Prod.ext (Fin.ext (by simp only [Fin.val_last]; omega)) rfl)

private noncomputable def embedPrevPolyHom (K : Type*) [Field K] (m₁ n : ℕ) :
    TupleSectionPoly K m₁ n →ₐ[K] TupleSectionRat K (m₁ + 1) n :=
  (toTupleSectionRat K (m₁ + 1) n).comp (MvPolynomial.rename (secInl m₁ n))

private lemma embedPrevPolyHom_injective (K : Type*) [Field K] (m₁ n : ℕ) :
    Function.Injective (embedPrevPolyHom K m₁ n).toRingHom :=
  (toTupleSectionRat_injective K (m₁ + 1) n).comp
    (MvPolynomial.rename_injective (secInl m₁ n) (secInl_injective m₁ n))

private noncomputable def embedPrevAlgHom (K : Type*) [Field K] (m₁ n : ℕ) :
    TupleSectionRat K m₁ n →ₐ[K] TupleSectionRat K (m₁ + 1) n where
  toRingHom := IsFractionRing.lift (embedPrevPolyHom_injective K m₁ n)
  commutes' c := by
    change IsFractionRing.lift (embedPrevPolyHom_injective K m₁ n)
      (algebraMap K (TupleSectionRat K m₁ n) c) = _
    rw [IsScalarTower.algebraMap_apply K (TupleSectionPoly K m₁ n) (TupleSectionRat K m₁ n) c,
      IsFractionRing.lift_algebraMap]
    exact (embedPrevPolyHom K m₁ n).commutes c

private lemma embedPrevAlgHom_toTupleSectionRat (K : Type*) [Field K] (m₁ n : ℕ)
    (p : TupleSectionPoly K m₁ n) :
    embedPrevAlgHom K m₁ n (toTupleSectionRat K m₁ n p) =
      toTupleSectionRat K (m₁ + 1) n (MvPolynomial.rename (secInl m₁ n) p) := by
  have hp : toTupleSectionRat K m₁ n p =
      algebraMap (TupleSectionPoly K m₁ n) (TupleSectionRat K m₁ n) p := by
    rw [toTupleSectionRat_def]; rfl
  rw [hp]
  change IsFractionRing.lift (embedPrevPolyHom_injective K m₁ n)
    (algebraMap (TupleSectionPoly K m₁ n) (TupleSectionRat K m₁ n) p) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

private lemma map_rename_sectionTupleMatrix (K : Type*) [Field K] (m₁ n : ℕ) (l : Fin m₁) :
    (sectionTupleMatrix K m₁ n l).map (MvPolynomial.rename (secInl m₁ n)).toRingHom =
      sectionTupleMatrix K (m₁ + 1) n l.castSucc := by
  funext i j
  simp only [Matrix.map_apply, sectionTupleMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Fin.val_castSucc]
  split_ifs with h
  · rw [MvPolynomial.rename_X]; rfl
  · exact map_zero (MvPolynomial.rename (R := K) (secInl m₁ n))

private lemma embedPrevAlgHom_section_invPolyP (K : Type*) [Field K] {m₁ n : ℕ} (hm₁ : 0 < m₁)
    (l : Fin m₁) (i k : Fin n) :
    embedPrevAlgHom K m₁ n
        (toTupleSectionRat K m₁ n
          (piSectionAlgHom K m₁ n
            (invPolyP (genericMatrix K m₁ n ⟨0, hm₁⟩) (genericMatrix K m₁ n l) i k))) =
      toTupleSectionRat K (m₁ + 1) n
        (piSectionAlgHom K (m₁ + 1) n
          (invPolyP (genericMatrix K (m₁ + 1) n ⟨0, by omega⟩)
            (genericMatrix K (m₁ + 1) n l.castSucc) i k)) := by
  rw [embedPrevAlgHom_toTupleSectionRat]
  congr 1
  change (MvPolynomial.rename (secInl m₁ n)).toRingHom
      ((piSectionAlgHom K m₁ n).toRingHom
        (invPolyP (genericMatrix K m₁ n ⟨0, hm₁⟩) (genericMatrix K m₁ n l) i k)) =
    (piSectionAlgHom K (m₁ + 1) n).toRingHom
      (invPolyP (genericMatrix K (m₁ + 1) n ⟨0, by omega⟩)
        (genericMatrix K (m₁ + 1) n l.castSucc) i k)
  rw [ringHom_map_invPolyP, ringHom_map_invPolyP, ringHom_map_invPolyP,
    map_genericMatrix_eq_sectionTupleMatrix, map_genericMatrix_eq_sectionTupleMatrix,
    map_genericMatrix_eq_sectionTupleMatrix, map_genericMatrix_eq_sectionTupleMatrix,
    map_rename_sectionTupleMatrix, map_rename_sectionTupleMatrix]
  rfl

private lemma embedPrevAlgHom_section_invPolyP₁ (K : Type*) [Field K] (m₁ n : ℕ)
    (l : Fin m₁) (i k : Fin n) :
    embedPrevAlgHom K m₁ n
        (toTupleSectionRat K m₁ n
          (piSectionAlgHom K m₁ n (invPolyP₁ (genericMatrix K m₁ n l) i k))) =
      toTupleSectionRat K (m₁ + 1) n
        (piSectionAlgHom K (m₁ + 1) n (invPolyP₁ (genericMatrix K (m₁ + 1) n l.castSucc) i k)) := by
  rw [embedPrevAlgHom_toTupleSectionRat]
  congr 1
  rw [invPolyP₁_def, invPolyP₁_def]
  change (MvPolynomial.rename (secInl m₁ n)).toRingHom
      ((piSectionAlgHom K m₁ n).toRingHom
        (invPolyP (genericMatrix K m₁ n l) (genericMatrix K m₁ n l) i k)) =
    (piSectionAlgHom K (m₁ + 1) n).toRingHom
      (invPolyP (genericMatrix K (m₁ + 1) n l.castSucc)
        (genericMatrix K (m₁ + 1) n l.castSucc) i k)
  rw [ringHom_map_invPolyP, ringHom_map_invPolyP, ringHom_map_invPolyP,
    map_genericMatrix_eq_sectionTupleMatrix, map_genericMatrix_eq_sectionTupleMatrix,
    map_rename_sectionTupleMatrix]

private lemma embedPrevAlgHom_section_cornerMinor (K : Type*) [Field K] (m₁ n : ℕ)
    (l : Fin m₁) (k : Fin n) :
    embedPrevAlgHom K m₁ n
        (toTupleSectionRat K m₁ n
          (piSectionAlgHom K m₁ n (cornerMinor (genericMatrix K m₁ n l) k))) =
      toTupleSectionRat K (m₁ + 1) n
        (piSectionAlgHom K (m₁ + 1) n (cornerMinor (genericMatrix K (m₁ + 1) n l.castSucc) k)) := by
  rw [embedPrevAlgHom_toTupleSectionRat]
  congr 1
  change (MvPolynomial.rename (secInl m₁ n)).toRingHom
      ((piSectionAlgHom K m₁ n).toRingHom (cornerMinor (genericMatrix K m₁ n l) k)) =
    (piSectionAlgHom K (m₁ + 1) n).toRingHom (cornerMinor (genericMatrix K (m₁ + 1) n l.castSucc) k)
  rw [ringHom_map_cornerMinor, ringHom_map_cornerMinor, ringHom_map_cornerMinor,
    map_genericMatrix_eq_sectionTupleMatrix, map_genericMatrix_eq_sectionTupleMatrix,
    map_rename_sectionTupleMatrix]

private lemma isFreeGeneratingFamily_split_right {K F α β : Type*}
    [Field K] [Field F] [Algebra K F] {f : α → F} {g : β → F}
    (h : Algebra.IsFreeGeneratingFamily K (Sum.elim f g)) :
    Algebra.IsFreeGeneratingFamily ↥(IntermediateField.adjoin K (Set.range f)) g := by
  obtain ⟨hind, htop⟩ := (Algebra.isFreeGeneratingFamily_iff K).mp h
  refine (Algebra.isFreeGeneratingFamily_iff _).mpr ⟨?_, ?_⟩
  · set s : Set (α ⊕ β) := Set.range Sum.inl
    have himg : Sum.elim f g '' s = Set.range f := by ext x; simp [s]
    have hcomp := IntermediateField.algebraicIndependent_adjoin_iff.mpr
      ((AlgebraicIndependent.iff_adjoin_image s).mp hind).2
    have htrans : ∀ {t : Set F}, t = Set.range f →
        AlgebraicIndependent ↥(IntermediateField.adjoin K t) (fun x : ↥sᶜ ↦ Sum.elim f g x.1) →
        AlgebraicIndependent ↥(IntermediateField.adjoin K (Set.range f))
          (fun x : ↥sᶜ ↦ Sum.elim f g x.1) := by
      rintro _ rfl h'; exact h'
    exact (htrans himg hcomp).comp
      (fun b : β ↦ ⟨Sum.inr b, by rintro ⟨a, ha⟩; cases ha⟩)
      (fun _ _ hb ↦ Sum.inr.inj (congrArg Subtype.val hb))
  · rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin K (Set.range (Sum.elim f g)) ≤
        (IntermediateField.adjoin ↥(IntermediateField.adjoin K (Set.range f))
          (Set.range g)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a | b, rfl⟩
      · exact IntermediateField.algebraMap_mem _
          (⟨f a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ :
            ↥(IntermediateField.adjoin K (Set.range f)))
      · exact IntermediateField.subset_adjoin _ (Set.range g) ⟨b, rfl⟩
    exact hle (htop ▸ trivial)

private def tupleGenIdxSuccEquiv (m₁ n : ℕ) (hm₁ : 0 < m₁) :
    TupleGenIdx (m₁ + 1) n ≃ TupleGenIdx m₁ n ⊕ StepGenIdx n where
  toFun
    | Sum.inl (⟨l, hl⟩, p) =>
      if hlt : l.val < m₁ then Sum.inl (Sum.inl (⟨⟨l.val, hlt⟩, hl⟩, p))
      else Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inl (l, p)) =>
      if hlt : l.val < m₁ then Sum.inl (Sum.inr (Sum.inl (⟨l.val, hlt⟩, p)))
      else Sum.inr (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (l, k)) =>
      if hlt : l.val < m₁ then Sum.inl (Sum.inr (Sum.inr (⟨l.val, hlt⟩, k)))
      else Sum.inr (Sum.inr (Sum.inr k))
  invFun
    | Sum.inl (Sum.inl (⟨l, hl⟩, p)) => Sum.inl (⟨l.castSucc, hl⟩, p)
    | Sum.inl (Sum.inr (Sum.inl (l, p))) => Sum.inr (Sum.inl (l.castSucc, p))
    | Sum.inl (Sum.inr (Sum.inr (l, k))) => Sum.inr (Sum.inr (l.castSucc, k))
    | Sum.inr (Sum.inl p) => Sum.inl (⟨Fin.last m₁, hm₁⟩, p)
    | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inl (Fin.last m₁, p))
    | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr (Fin.last m₁, k))
  left_inv x := by
    rcases x with ⟨⟨l, hl⟩, p⟩ | (⟨l, p⟩ | ⟨l, k⟩)
    · by_cases hlt : l.val < m₁
      · simp only [hlt, ↓reduceDIte]
        exact congrArg Sum.inl (Prod.ext (Subtype.ext (Fin.ext rfl)) rfl)
      · simp only [hlt, ↓reduceDIte]
        exact congrArg Sum.inl
          (Prod.ext (Subtype.ext (Fin.ext (by simp only [Fin.val_last]; omega))) rfl)
    · by_cases hlt : l.val < m₁
      · simp only [hlt, ↓reduceDIte]
        exact congrArg (fun q ↦ Sum.inr (Sum.inl q)) (Prod.ext (Fin.ext rfl) rfl)
      · simp only [hlt, ↓reduceDIte]
        exact congrArg (fun q ↦ Sum.inr (Sum.inl q))
          (Prod.ext (Fin.ext (by simp only [Fin.val_last]; omega)) rfl)
    · by_cases hlt : l.val < m₁
      · simp only [hlt, ↓reduceDIte]
        exact congrArg (fun q ↦ Sum.inr (Sum.inr q)) (Prod.ext (Fin.ext rfl) rfl)
      · simp only [hlt, ↓reduceDIte]
        exact congrArg (fun q ↦ Sum.inr (Sum.inr q))
          (Prod.ext (Fin.ext (by simp only [Fin.val_last]; omega)) rfl)
  right_inv x := by
    rcases x with (⟨⟨l, hl⟩, p⟩ | (⟨l, p⟩ | ⟨l, k⟩)) | (p | (p | k))
    · simp only [Fin.val_castSucc, l.isLt, ↓reduceDIte, Fin.eta]
    · simp only [Fin.val_castSucc, l.isLt, ↓reduceDIte, Fin.eta]
    · simp only [Fin.val_castSucc, l.isLt, ↓reduceDIte, Fin.eta]
    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]

private lemma piTupleGenerators_isFreeGeneratingFamily_succ (K : Type*) [Field K]
    (m₁ n : ℕ) (hm₁ : 0 < m₁)
    (ih : Algebra.IsFreeGeneratingFamily K (piTupleGenerators K m₁ n)) :
    Algebra.IsFreeGeneratingFamily K (piTupleGenerators K (m₁ + 1) n) := by
  let F := TupleSectionRat K (m₁ + 1) n
  let prevVar : TupleSectionIdx m₁ n → F :=
    fun i ↦ toTupleSectionRat K (m₁ + 1) n (MvPolynomial.X (secInl m₁ n i))
  let lastVar : Fin n × Fin n → F :=
    fun p ↦ toTupleSectionRat K (m₁ + 1) n (MvPolynomial.X (secInr m₁ n hm₁ p))
  have hSplitAll : Algebra.IsFreeGeneratingFamily K (Sum.elim prevVar lastVar) := by
    have hX := (Algebra.isFreeGeneratingFamily_equiv
      (tupleSectionIdxSuccEquiv m₁ n hm₁)).mpr
      (isFreeGeneratingFamily_fractionRing_X K (TupleSectionIdx (m₁ + 1) n))
    convert hX using 1
    ext (i | p) <;>
      simp [prevVar, lastVar, toTupleSectionRat_def, tupleSectionIdxSuccEquiv]
  let E' : IntermediateField K F := IntermediateField.adjoin K (Set.range prevVar)
  have hLast_free : Algebra.IsFreeGeneratingFamily ↥E' lastVar :=
    isFreeGeneratingFamily_split_right hSplitAll
  obtain ⟨hLast_ind, hLast_top⟩ := (Algebra.isFreeGeneratingFamily_iff ↥E').mp hLast_free
  let embed : TupleSectionRat K m₁ n →ₐ[K] F := embedPrevAlgHom K m₁ n
  have hRange : embed.fieldRange = E' := by
    have hE_top : IntermediateField.adjoin K
        (Set.range fun i : TupleSectionIdx m₁ n ↦
          toTupleSectionRat K m₁ n (MvPolynomial.X i)) = ⊤ := by
      simp only [toTupleSectionRat_def]
      exact ((Algebra.isFreeGeneratingFamily_iff K).mp
        (isFreeGeneratingFamily_fractionRing_X K (TupleSectionIdx m₁ n))).2
    have hmap : embed.fieldRange =
      (⊤ : IntermediateField K (TupleSectionRat K m₁ n)).map embed := by
      ext y
      simp only [AlgHom.mem_fieldRange, IntermediateField.mem_map, IntermediateField.mem_top,
        true_and]
    rw [hmap, ← hE_top, IntermediateField.adjoin_map, ← Set.range_comp]
    congr 1
    ext y
    simp only [Set.mem_range, Function.comp_apply]
    constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
    · dsimp only [embed, prevVar]
      rw [embedPrevAlgHom_toTupleSectionRat, MvPolynomial.rename_X]
    · dsimp only [embed, prevVar]
      rw [embedPrevAlgHom_toTupleSectionRat, MvPolynomial.rename_X]
  let ePrevHom : TupleSectionRat K m₁ n →ₐ[K] ↥E' :=
    { toFun := fun x ↦ ⟨embed x, hRange ▸ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one embed)
      map_mul' := fun x y ↦ Subtype.ext (map_mul embed x y)
      map_zero' := Subtype.ext (map_zero embed)
      map_add' := fun x y ↦ Subtype.ext (map_add embed x y)
      commutes' := fun c ↦ Subtype.ext (embed.commutes c) }
  have hePrev_bij : Function.Bijective ePrevHom :=
    ⟨fun _ _ h ↦ embed.injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       rw [← hRange] at hy
       obtain ⟨x, rfl⟩ := hy
       exact ⟨x, rfl⟩⟩
  let ePrev : TupleSectionRat K m₁ n ≃ₐ[K] ↥E' := AlgEquiv.ofBijective ePrevHom hePrev_bij
  let φPoly : YPoly ↥E' n →ₐ[↥E'] F := MvPolynomial.aeval lastVar
  have hφPoly_inj : Function.Injective φPoly :=
    algebraicIndependent_iff_injective_aeval.mp hLast_ind
  let φRat : YRat ↥E' n →ₐ[↥E'] F :=
    { toRingHom := IsFractionRing.lift hφPoly_inj
      commutes' := fun c ↦ by
        change IsFractionRing.lift hφPoly_inj (algebraMap ↥E' (YRat ↥E' n) c) = _
        rw [IsScalarTower.algebraMap_apply ↥E' (YPoly ↥E' n) (YRat ↥E' n) c,
          IsFractionRing.lift_algebraMap]
        exact φPoly.commutes c }
  have hφRat_toYRat : ∀ p : YPoly ↥E' n, φRat (toYRat ↥E' n p) = φPoly p := fun p ↦ by
    rw [toYRat_def]
    exact IsFractionRing.lift_algebraMap hφPoly_inj p
  have hφRat_surj : Function.Surjective φRat := by
    have hle : IntermediateField.adjoin ↥E' (Set.range lastVar) ≤ φRat.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      refine ⟨toYRat ↥E' n (MvPolynomial.X p), ?_⟩
      change φRat (toYRat ↥E' n (MvPolynomial.X p)) = lastVar p
      rw [hφRat_toYRat]
      exact MvPolynomial.aeval_X lastVar p
    intro y
    exact hle (hLast_top ▸ trivial)
  let φEquiv : YRat ↥E' n ≃ₐ[↥E'] F := AlgEquiv.ofBijective φRat ⟨φRat.injective, hφRat_surj⟩
  let S_E' : Matrix (Fin n) (Fin n) ↥E' :=
    (sectionTupleMatrix K m₁ n ⟨0, hm₁⟩).map
      (ePrev.toAlgHom.comp (toTupleSectionRat K m₁ n)).toRingHom
  have hS_E' : ∀ k : Fin n, cornerMinor S_E' k ≠ 0 := by
    intro k
    rw [show cornerMinor S_E' k =
        ePrev (toTupleSectionRat K m₁ n (cornerMinor (sectionTupleMatrix K m₁ n ⟨0, hm₁⟩) k)) from
      (ringHom_map_cornerMinor (ePrev.toAlgHom.comp (toTupleSectionRat K m₁ n)).toRingHom
        (sectionTupleMatrix K m₁ n ⟨0, hm₁⟩) k).symm]
    exact (map_ne_zero_iff ePrev ePrev.injective).mpr
      (toTupleSectionRat_cornerMinor_sectionTupleMatrix_ne_zero K hm₁ k)
  have hStep_F : Algebra.IsFreeGeneratingFamily ↥E' (φEquiv ∘ stepGenerators S_E') :=
    (stepGenerators_isFreeGeneratingFamily S_E' hS_E').map_algEquiv φEquiv
  have hPrev_E' : Algebra.IsFreeGeneratingFamily K (ePrev ∘ piTupleGenerators K m₁ n) :=
    ih.map_algEquiv ePrev
  have hComb : Algebra.IsFreeGeneratingFamily K
      (Sum.elim (algebraMap ↥E' F ∘ (ePrev ∘ piTupleGenerators K m₁ n))
        (φEquiv ∘ stepGenerators S_E')) :=
    hPrev_E'.sumElim_comp hStep_F
  have hSmat_map : (Smat S_E').map φPoly.toRingHom =
      (sectionTupleMatrix K (m₁ + 1) n ⟨0, by omega⟩).map
        (toTupleSectionRat K (m₁ + 1) n).toRingHom := by
    ext i j
    simp only [Matrix.map_apply, Smat_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      φPoly.commutes]
    change embed (toTupleSectionRat K m₁ n (sectionTupleMatrix K m₁ n ⟨0, hm₁⟩ i j)) = _
    rw [embedPrevAlgHom_toTupleSectionRat]
    congr 1
    exact congrFun (congrFun (map_rename_sectionTupleMatrix K m₁ n ⟨0, hm₁⟩) i) j
  have hYmat_map : (Ymat ↥E' n).map φPoly.toRingHom =
      (sectionTupleMatrix K (m₁ + 1) n (Fin.last m₁)).map
        (toTupleSectionRat K (m₁ + 1) n).toRingHom := by
    ext i j
    simp only [Matrix.map_apply, Ymat_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      sectionTupleMatrix_apply, Fin.val_last]
    split_ifs with h
    · exact MvPolynomial.aeval_X lastVar (i, j)
    · exact absurd (fun h0 ↦ absurd h0 (Nat.ne_of_gt hm₁)) h
  have hMatch : piTupleGenerators K (m₁ + 1) n =
      Sum.elim (algebraMap ↥E' F ∘ (ePrev ∘ piTupleGenerators K m₁ n))
        (φEquiv ∘ stepGenerators S_E') ∘ tupleGenIdxSuccEquiv m₁ n hm₁ := by
    ext x
    rcases x with ⟨⟨l, hl⟩, p⟩ | (⟨l, p⟩ | ⟨l, k⟩)
    · by_cases hlt : l.val < m₁
      · simp only [Function.comp_apply, tupleGenIdxSuccEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
          Sum.elim_inl, piTupleGenerators_inl]
        have hl_eq : (⟨l.val, hlt⟩ : Fin m₁).castSucc = l := Fin.ext rfl
        have hres := embedPrevAlgHom_section_invPolyP K hm₁ ⟨l.val, hlt⟩ p.1.1 p.1.2
        rw [hl_eq] at hres
        exact hres.symm
      · simp only [Function.comp_apply, tupleGenIdxSuccEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
          Sum.elim_inr, stepGenerators_inl, piTupleGenerators_inl]
        have hl_last : l = Fin.last m₁ := Fin.ext (by simp only [Fin.val_last]; omega)
        have hgen : genericMatrix K (m₁ + 1) n l =
            genericMatrix K (m₁ + 1) n (Fin.last m₁) := congrArg _ hl_last
        rw [hgen]
        change toTupleSectionRat K (m₁ + 1) n
            (piSectionAlgHom K (m₁ + 1) n
              (invPolyP (genericMatrix K (m₁ + 1) n ⟨0, by omega⟩)
                (genericMatrix K (m₁ + 1) n (Fin.last m₁)) p.1.1 p.1.2)) =
          φRat (toYRat ↥E' n (invPolyP (Smat S_E') (Ymat ↥E' n) p.1.1 p.1.2))
        rw [hφRat_toYRat]
        change (toTupleSectionRat K (m₁ + 1) n).toRingHom
            ((piSectionAlgHom K (m₁ + 1) n).toRingHom
              (invPolyP (genericMatrix K (m₁ + 1) n ⟨0, by omega⟩)
                (genericMatrix K (m₁ + 1) n (Fin.last m₁)) p.1.1 p.1.2)) =
          φPoly.toRingHom (invPolyP (Smat S_E') (Ymat ↥E' n) p.1.1 p.1.2)
        rw [ringHom_map_invPolyP, ringHom_map_invPolyP, ringHom_map_invPolyP,
          map_genericMatrix_eq_sectionTupleMatrix, map_genericMatrix_eq_sectionTupleMatrix,
          hSmat_map, hYmat_map]
    · by_cases hlt : l.val < m₁
      · simp only [Function.comp_apply, tupleGenIdxSuccEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
          Sum.elim_inl, piTupleGenerators_inr_inl]
        have hl_eq : (⟨l.val, hlt⟩ : Fin m₁).castSucc = l := Fin.ext rfl
        have hres := embedPrevAlgHom_section_invPolyP₁ K m₁ n ⟨l.val, hlt⟩ p.1.1 p.1.2
        rw [hl_eq] at hres
        exact hres.symm
      · simp only [Function.comp_apply, tupleGenIdxSuccEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
          Sum.elim_inr, stepGenerators_inr_inl, piTupleGenerators_inr_inl]
        have hl_last : l = Fin.last m₁ := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hl_last, invPolyP₁_def, invPolyP₁_def]
        change toTupleSectionRat K (m₁ + 1) n
            (piSectionAlgHom K (m₁ + 1) n
              (invPolyP (genericMatrix K (m₁ + 1) n (Fin.last m₁))
                (genericMatrix K (m₁ + 1) n (Fin.last m₁)) p.1.1 p.1.2)) =
          φRat (toYRat ↥E' n (invPolyP (Ymat ↥E' n) (Ymat ↥E' n) p.1.1 p.1.2))
        rw [hφRat_toYRat]
        change (toTupleSectionRat K (m₁ + 1) n).toRingHom
            ((piSectionAlgHom K (m₁ + 1) n).toRingHom
              (invPolyP (genericMatrix K (m₁ + 1) n (Fin.last m₁))
                (genericMatrix K (m₁ + 1) n (Fin.last m₁)) p.1.1 p.1.2)) =
          φPoly.toRingHom (invPolyP (Ymat ↥E' n) (Ymat ↥E' n) p.1.1 p.1.2)
        rw [ringHom_map_invPolyP, ringHom_map_invPolyP, ringHom_map_invPolyP,
          map_genericMatrix_eq_sectionTupleMatrix, hYmat_map]
    · by_cases hlt : l.val < m₁
      · simp only [Function.comp_apply, tupleGenIdxSuccEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
          Sum.elim_inl, piTupleGenerators_inr_inr]
        have hl_eq : (⟨l.val, hlt⟩ : Fin m₁).castSucc = l := Fin.ext rfl
        have hres := embedPrevAlgHom_section_cornerMinor K m₁ n ⟨l.val, hlt⟩ k
        rw [hl_eq] at hres
        exact hres.symm
      · simp only [Function.comp_apply, tupleGenIdxSuccEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
          Sum.elim_inr, stepGenerators_inr_inr, piTupleGenerators_inr_inr]
        have hl_last : l = Fin.last m₁ := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hl_last]
        change toTupleSectionRat K (m₁ + 1) n
            (piSectionAlgHom K (m₁ + 1) n
              (cornerMinor (genericMatrix K (m₁ + 1) n (Fin.last m₁)) k)) =
          φRat (toYRat ↥E' n (cornerMinor (Ymat ↥E' n) k))
        rw [hφRat_toYRat]
        change (toTupleSectionRat K (m₁ + 1) n).toRingHom
            ((piSectionAlgHom K (m₁ + 1) n).toRingHom
              (cornerMinor (genericMatrix K (m₁ + 1) n (Fin.last m₁)) k)) =
          φPoly.toRingHom (cornerMinor (Ymat ↥E' n) k)
        rw [ringHom_map_cornerMinor, ringHom_map_cornerMinor, ringHom_map_cornerMinor,
          map_genericMatrix_eq_sectionTupleMatrix, hYmat_map]
  rw [hMatch]
  exact (Algebra.isFreeGeneratingFamily_equiv (tupleGenIdxSuccEquiv m₁ n hm₁)).mpr hComb

/-! ## Main Theorem -/

/-- The restricted matrix-tuple generating family `π(B)` freely generates the rational function
field `K(S_H)` over any base field `K`. -/
theorem piTupleGenerators_isFreeGeneratingFamily (K : Type*) [Field K] (m n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (piTupleGenerators K m n) := by
  induction m with
  | zero => exact piTupleGenerators_isFreeGeneratingFamily_zero K n
  | succ m ih =>
    cases m with
    | zero => exact piTupleGenerators_isFreeGeneratingFamily_one K n
    | succ m =>
      exact piTupleGenerators_isFreeGeneratingFamily_succ K (m + 1) n (Nat.succ_pos m) ih

end Papers.arxiv_2404_04944
