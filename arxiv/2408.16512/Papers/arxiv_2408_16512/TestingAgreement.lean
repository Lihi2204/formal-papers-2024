module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Brinkmann, "Generating Maps on
   Oriented Surfaces Using the Homomorphism Principle", arXiv:2408.16512,
   https://arxiv.org/abs/2408.16512, DOI: https://doi.org/10.1007/s00454-025-00734-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16512.PrefixPruning

/-!
# Face-Count Homomorphism Principle, Section 6 Testing Agreement, and Witnesses

This module formalizes the prescribed-face-count homomorphism principle, the exact agreement of the
four testing methods (i)–(iv) of Section 6 of Gunnar Brinkmann, *Generating Maps on Oriented
Surfaces Using the Homomorphism Principle* (`arXiv:2408.16512`), and non-vacuity partial-embedding
witnesses on $K_5$, all proved under standard Lean axioms:

* **Prescribed-face-count homomorphism principle (Section 1, lines 170–171)**:
  `Papers.arxiv_2408_16512.familyMapFaceCount` and
  `Papers.arxiv_2408_16512.homomorphismPrincipleFaceCountEquiv` split global map-isomorphism
  classes with $f$ faces across pairwise non-isomorphic graphs into
  $\Sigma i, \{c : \mathrm{MapIsoClass}(\mathcal{F}_i) \mid c.\mathrm{faceCount} = f\}$.
* **Branch-and-prune testing agreement (Section 6, lines 668–684 and `\label{tab:test}`)**:
  `Papers.arxiv_2408_16512.RotationScheme.AcceptsViaPrefixPruning` coincides identically with
  `Papers.arxiv_2408_16512.RotationScheme.IsCanonicalRep`
  (`RotationScheme.acceptsViaPrefixPruning_iff_isCanonicalRep`), yielding complete set and
  cardinality agreement among Method (i) orderly generation, Method (ii) branch-and-prune
  (`branchAndPruneInvariantEquiv`), Method (iii) three-dart canonical-string deduplication
  (`threeDartCanonicalStringFinset`), and Method (iv) exhaustive canonical-string deduplication
  (`exhaustiveCanonicalStringFinset`) for both prescribed genus
  (`testing_methods_agreement_genus`) and prescribed face count
  (`testing_methods_agreement_faceCount`).
* **Non-vacuity witnesses on $K_5$**: `exists_strict_prefix_pruned_partial_embedding`,
  `exists_strict_aut_eliminated_partial_embedding_with_canonical`, and
  `exists_equal_prefix_offset_witness_top_fin5` realize all three prefix-comparison branches on
  partial embeddings of $K_5 \setminus \{s(2, 3)\}$.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2408_16512`:

* `familyMapFaceCount`, `homomorphismPrincipleFaceCountEquiv`,
  `RotationScheme.IsPrefixPruned`, `RotationScheme.AcceptsViaPrefixPruning`,
  `RotationScheme.acceptsViaPrefixPruning_iff_isCanonicalRep`,
  `branchAndPruneInvariantEquiv`, `threeDartCanonicalStringFinset`,
  `exhaustiveCanonicalStringFinset`, `testing_methods_agreement_genus`,
  `testing_methods_agreement_faceCount`,
  `exists_strict_prefix_pruned_partial_embedding`,
  `exists_strict_aut_eliminated_partial_embedding_with_canonical`,
  `exists_equal_prefix_offset_witness_top_fin5`.

## Source correspondence

* Section 1 (Introduction, lines 170–171): `familyMapFaceCount`,
  `homomorphismPrincipleFaceCountEquiv`.
* Section 6 (Testing, lines 668–684 and `\label{tab:test}`):
  `RotationScheme.AcceptsViaPrefixPruning`, `branchAndPruneInvariantEquiv`,
  `testing_methods_agreement_genus`, `testing_methods_agreement_faceCount`.

## Formalization Notes

None in this module (see `Papers.arxiv_2408_16512.PrefixPruning` for the Section 3 line 525
saturation erratum).
-/

@[expose] public section

namespace Papers.arxiv_2408_16512

open SimpleGraph
open scoped Iso

/-! ### 1. Prescribed-Face-Count Homomorphism Principle (Section 1, lines 170–171) -/

section FaceCountHomomorphism

variable {ι : Type*} {V : ι → Type*} (ℱ : ∀ i : ι, SimpleGraph (V i))

/-- Face count descended to global map-isomorphism classes `Quotient (FamilyMapSetoid ℱ)`. -/
noncomputable def familyMapFaceCount (q : Quotient (FamilyMapSetoid ℱ)) : ℕ :=
  Quotient.liftOn q (fun p ↦ p.2.faceCount) fun _ _ h ↦ h.faceCount_eq

lemma familyMapFaceCount_def (q : Quotient (FamilyMapSetoid ℱ)) :
    familyMapFaceCount ℱ q =
      Quotient.liftOn q (fun p ↦ p.2.faceCount) (fun _ _ h ↦ h.faceCount_eq) := rfl
@[simp, grind =] lemma familyMapFaceCount_mk (i : ι) (R : (ℱ i).RotationScheme) :
    familyMapFaceCount ℱ (Quotient.mk (FamilyMapSetoid ℱ) ⟨i, R⟩) = R.faceCount := rfl

section NonIso

variable (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j)

@[simp, grind =] lemma faceCount_homomorphismPrincipleEquiv_snd
    (q : Quotient (FamilyMapSetoid ℱ)) :
    MapIsoClass.faceCount (homomorphismPrincipleEquiv ℱ hNonIso q).2 = familyMapFaceCount ℱ q :=
  Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] lemma familyMapFaceCount_homomorphismPrincipleEquiv_symm
    (s : Σ i : ι, MapIsoClass (ℱ i)) :
    familyMapFaceCount ℱ ((homomorphismPrincipleEquiv ℱ hNonIso).symm s) =
      MapIsoClass.faceCount s.2 := by
  rcases s with ⟨i, c⟩; exact Quotient.inductionOn c fun _ ↦ rfl

/-- **Prescribed-face-count homomorphism principle**: for any family `ℱ` of pairwise
non-isomorphic graphs and any target face count `f : ℕ`, global map-isomorphism classes with `f`
faces across `ℱ` are in canonical bijection with
`Σ i, {c : MapIsoClass (ℱ i) // c.faceCount = f}`. -/
noncomputable def homomorphismPrincipleFaceCountEquiv (f : ℕ) :
    {q : Quotient (FamilyMapSetoid ℱ) // familyMapFaceCount ℱ q = f} ≃
      Σ i : ι, {c : MapIsoClass (ℱ i) // c.faceCount = f} where
  toFun q := ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).1,
    ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).2, by
      rw [faceCount_homomorphismPrincipleEquiv_snd, q.2]⟩⟩
  invFun s := ⟨(homomorphismPrincipleEquiv ℱ hNonIso).symm ⟨s.1, s.2.1⟩, by
    rw [familyMapFaceCount_homomorphismPrincipleEquiv_symm, s.2.2]⟩
  left_inv := fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun ⟨_, _⟩ _ ↦ rfl) hq
  right_inv := fun ⟨_, c, hc⟩ ↦ Quotient.inductionOn c (fun _ _ ↦ rfl) hc

lemma homomorphismPrincipleFaceCountEquiv_def (f : ℕ)
    (q : {q : Quotient (FamilyMapSetoid ℱ) // familyMapFaceCount ℱ q = f}) :
    homomorphismPrincipleFaceCountEquiv ℱ hNonIso f q =
      ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).1,
        ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).2, by
          rw [faceCount_homomorphismPrincipleEquiv_snd, q.2]⟩⟩ := rfl
@[simp, grind =] lemma homomorphismPrincipleFaceCountEquiv_fst (f : ℕ)
    (q : {q : Quotient (FamilyMapSetoid ℱ) // familyMapFaceCount ℱ q = f}) :
    (homomorphismPrincipleFaceCountEquiv ℱ hNonIso f q).1 =
      (homomorphismPrincipleEquiv ℱ hNonIso q.1).1 := rfl
@[simp, grind =] lemma homomorphismPrincipleFaceCountEquiv_symm_val (f : ℕ)
    (s : Σ i : ι, {c : MapIsoClass (ℱ i) // c.faceCount = f}) :
    ((homomorphismPrincipleFaceCountEquiv ℱ hNonIso f).symm s).1 =
      (homomorphismPrincipleEquiv ℱ hNonIso).symm ⟨s.1, s.2.1⟩ := rfl

end NonIso

end FaceCountHomomorphism

/-! ### 2. Testing Agreement (Section 6) -/

section TestingAgreement

variable {n : ℕ}

/-- A partial rotation system `R₀` on a graph `G₀` is *prefix-pruned at cutoff `k`* relative to
`G` if vertices `< k` are saturated in `G₀` and there exists a graph automorphism `φ : G ≃g G`
whose `φ.symm`-preimages of `< k` are saturated in `G₀` and satisfy
`RotationScheme.autPrefixMapString R₀ φ k hsatφ < RotationScheme.prefixMapString R₀ k`. -/
def RotationScheme.IsPrefixPruned {G₀ : SimpleGraph (Fin n)} (R₀ : G₀.RotationScheme)
    (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  (∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
    ∃ (φ : G ≃g G)
      (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
      RotationScheme.autPrefixMapString R₀ φ k hsatφ < RotationScheme.prefixMapString R₀ k

lemma RotationScheme.isPrefixPruned_def {G₀ : SimpleGraph (Fin n)} (R₀ : G₀.RotationScheme)
    (G : SimpleGraph (Fin n)) (k : ℕ) :
    RotationScheme.IsPrefixPruned R₀ G k ↔
      (∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
        ∃ (φ : G ≃g G)
          (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
          RotationScheme.autPrefixMapString R₀ φ k hsatφ <
            RotationScheme.prefixMapString R₀ k := Iff.rfl

/-- Branch-and-prune partial-embedding canonicity acceptance predicate relative to a base subgraph
`G₀ ≤ G` and cutoff `k`. -/
noncomputable def RotationScheme.AcceptsViaPrefixPruning {G₀ G : SimpleGraph (Fin n)}
    (hle : G₀ ≤ G) (R : G.RotationScheme) (k : ℕ) : Prop :=
  let _ := Classical.propDecidable
  ¬ RotationScheme.IsPrefixPruned (RotationScheme.restrictSubgraph hle R) G k ∧
    ∀ φ : G ≃g G,
      ¬ ((∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
          ∃ (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
            RotationScheme.prefixMapString (RotationScheme.restrictSubgraph hle R) k <
              RotationScheme.autPrefixMapString
                (RotationScheme.restrictSubgraph hle R) φ k hsatφ) →
      if ((∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
          ∃ (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
            RotationScheme.prefixMapString (RotationScheme.restrictSubgraph hle R) k =
              RotationScheme.autPrefixMapString
                (RotationScheme.restrictSubgraph hle R) φ k hsatφ) then
        RotationScheme.suffixMapString R k ≤
          RotationScheme.suffixMapString (φ.mapRotationScheme R) k
      else RotationScheme.mapString R ≤ RotationScheme.mapString (φ.mapRotationScheme R)

lemma RotationScheme.acceptsViaPrefixPruning_def {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G)
    (R : G.RotationScheme) (k : ℕ) :
    RotationScheme.AcceptsViaPrefixPruning hle R k ↔
      let _ := Classical.propDecidable
      ¬ RotationScheme.IsPrefixPruned (RotationScheme.restrictSubgraph hle R) G k ∧
        ∀ φ : G ≃g G,
          ¬ ((∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
              ∃ (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n,
                G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
                RotationScheme.prefixMapString (RotationScheme.restrictSubgraph hle R) k <
                  RotationScheme.autPrefixMapString
                    (RotationScheme.restrictSubgraph hle R) φ k hsatφ) →
          if ((∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
              ∃ (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n,
                G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
                RotationScheme.prefixMapString (RotationScheme.restrictSubgraph hle R) k =
                  RotationScheme.autPrefixMapString
                    (RotationScheme.restrictSubgraph hle R) φ k hsatφ) then
            RotationScheme.suffixMapString R k ≤
              RotationScheme.suffixMapString (φ.mapRotationScheme R) k
          else
            RotationScheme.mapString R ≤
              RotationScheme.mapString (φ.mapRotationScheme R) := Iff.rfl

/-- **Exact equivalence of branch-and-prune testing and canonical representation**:
partial-embedding branch-and-prune acceptance coincides identically with
`RotationScheme.IsCanonicalRep R`. -/
@[simp, grind =] theorem RotationScheme.acceptsViaPrefixPruning_iff_isCanonicalRep
    {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G) (R : G.RotationScheme) (k : ℕ) :
    RotationScheme.AcceptsViaPrefixPruning hle R k ↔ RotationScheme.IsCanonicalRep R := by
  classical
  rw [RotationScheme.acceptsViaPrefixPruning_def, RotationScheme.isCanonicalRep_iff_forall_le]
  constructor
  · rintro ⟨-, hrest⟩ φ
    by_cases hlt : (∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
        ∃ (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
          RotationScheme.prefixMapString (RotationScheme.restrictSubgraph hle R) k <
            RotationScheme.autPrefixMapString (RotationScheme.restrictSubgraph hle R) φ k hsatφ
    · obtain ⟨hsat₀, hsatφ, hstrict⟩ := hlt
      exact le_of_lt (RotationScheme.prefix_automorphism_elimination
        hsat₀ hsatφ hstrict rfl (Set.univ : Set (G ≃g G))).1
    · have hφ := hrest φ hlt
      by_cases heq : (∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
          ∃ (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
            RotationScheme.prefixMapString (RotationScheme.restrictSubgraph hle R) k =
              RotationScheme.autPrefixMapString (RotationScheme.restrictSubgraph hle R) φ k hsatφ
      · rw [ite_eq_left heq] at hφ
        obtain ⟨hsat₀, hsatφ, heq'⟩ := heq
        exact (RotationScheme.prefix_equal_suffix_le_iff hsat₀ hsatφ heq' rfl).mpr hφ
      · rw [ite_eq_right heq] at hφ; exact hφ
  · intro hcan
    refine ⟨?_, fun φ _ ↦ ?_⟩
    · rintro ⟨hsat₀, φ, hsatφ, hlt⟩
      exact (RotationScheme.prefix_pruning_not_isCanonicalRep hsat₀ hsatφ hlt rfl).2
        ((RotationScheme.isCanonicalRep_iff_forall_le R).mpr hcan)
    · by_cases heq : (∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) ∧
          ∃ (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
            RotationScheme.prefixMapString (RotationScheme.restrictSubgraph hle R) k =
              RotationScheme.autPrefixMapString (RotationScheme.restrictSubgraph hle R) φ k hsatφ
      · rw [ite_eq_left heq]
        obtain ⟨hsat₀, hsatφ, heq'⟩ := heq
        exact (RotationScheme.prefix_equal_suffix_le_iff hsat₀ hsatφ heq' rfl).mp (hcan φ)
      · rw [ite_eq_right heq]; exact hcan φ

/-- Branch-and-prune bijection onto invariant-filtered map-isomorphism classes. -/
noncomputable def branchAndPruneInvariantEquiv {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G)
    (k : ℕ) {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) {α : Type*}
    (invR : G.RotationScheme → α) (invC : MapIsoClass G → α)
    (hinv : ∀ R, invC (Quotient.mk (mapIsoSetoid G) R) = invR R) (a : α) :
    {R : G.RotationScheme //
        RotationScheme.AcceptsViaPrefixPruning hle R k ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} ≃
      {c : MapIsoClass G // invC c = a} :=
  (Equiv.subtypeEquivRight fun R ↦ by
    rw [RotationScheme.acceptsViaPrefixPruning_iff_isCanonicalRep hle R k]).trans
      (orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a)

lemma branchAndPruneInvariantEquiv_def {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G) (k : ℕ)
    {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) {α : Type*}
    (invR : G.RotationScheme → α) (invC : MapIsoClass G → α)
    (hinv : ∀ R, invC (Quotient.mk (mapIsoSetoid G) R) = invR R) (a : α) :
    branchAndPruneInvariantEquiv hle k h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a =
      (Equiv.subtypeEquivRight fun R ↦ by
        rw [RotationScheme.acceptsViaPrefixPruning_iff_isCanonicalRep hle R k]).trans
          (orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a) := rfl

@[simp, grind =] lemma branchAndPruneInvariantEquiv_apply_val {G₀ G : SimpleGraph (Fin n)}
    (hle : G₀ ≤ G) (k : ℕ) {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃)
    (h₂₃ : d₂ ≠ d₃) (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) {α : Type*}
    (invR : G.RotationScheme → α) (invC : MapIsoClass G → α)
    (hinv : ∀ R, invC (Quotient.mk (mapIsoSetoid G) R) = invR R) (a : α)
    (R : {R : G.RotationScheme //
      RotationScheme.AcceptsViaPrefixPruning hle R k ∧
        RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a}) :
    (branchAndPruneInvariantEquiv hle k h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a R).1 =
      Quotient.mk (mapIsoSetoid G) R.1 := rfl

@[simp, grind =] lemma branchAndPruneInvariantEquiv_symm_val {G₀ G : SimpleGraph (Fin n)}
    (hle : G₀ ≤ G) (k : ℕ) {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃)
    (h₂₃ : d₂ ≠ d₃) (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) {α : Type*}
    (invR : G.RotationScheme → α) (invC : MapIsoClass G → α)
    (hinv : ∀ R, invC (Quotient.mk (mapIsoSetoid G) R) = invR R) (a : α)
    (c : {c : MapIsoClass G // invC c = a}) :
    ((branchAndPruneInvariantEquiv hle k h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a).symm c).1 =
      ((orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).symm c.1).1 := rfl

/-- Canonical-string deduplication finset over three-dart-oriented embeddings matching an
invariant target `invR R = a`. -/
noncomputable def threeDartCanonicalStringFinset (G : SimpleGraph (Fin n))
    (d₁ d₂ d₃ : G.Dart) {α : Type*} (invR : G.RotationScheme → α) (a : α) :
    Finset (List (Fin n)) := by
  classical
  let _ : Fintype G.RotationScheme := Fintype.ofFinite G.RotationScheme
  exact (Finset.univ.filter fun R : G.RotationScheme ↦
    RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a).image
      RotationScheme.canonicalString

@[simp, grind =] lemma threeDartCanonicalStringFinset_mem_iff (G : SimpleGraph (Fin n))
    (d₁ d₂ d₃ : G.Dart) {α : Type*} (invR : G.RotationScheme → α) (a : α) (s : List (Fin n)) :
    s ∈ threeDartCanonicalStringFinset G d₁ d₂ d₃ invR a ↔
      ∃ R : G.RotationScheme, RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a ∧
        RotationScheme.canonicalString R = s := by
  classical
  simp only [threeDartCanonicalStringFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, and_assoc]

/-- Exhaustive canonical-string deduplication finset over all rotation systems on `G` matching
`invR R = a`. -/
noncomputable def exhaustiveCanonicalStringFinset (G : SimpleGraph (Fin n)) {α : Type*}
    (invR : G.RotationScheme → α) (a : α) : Finset (List (Fin n)) := by
  classical
  let _ : Fintype G.RotationScheme := Fintype.ofFinite G.RotationScheme
  exact (Finset.univ.filter fun R : G.RotationScheme ↦ invR R = a).image
    RotationScheme.canonicalString

@[simp, grind =] lemma exhaustiveCanonicalStringFinset_mem_iff (G : SimpleGraph (Fin n))
    {α : Type*} (invR : G.RotationScheme → α) (a : α) (s : List (Fin n)) :
    s ∈ exhaustiveCanonicalStringFinset G invR a ↔
      ∃ R : G.RotationScheme, invR R = a ∧ RotationScheme.canonicalString R = s := by
  classical
  simp only [exhaustiveCanonicalStringFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]

private lemma testing_methods_agreement_of_invariant {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G)
    (k : ℕ) {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) {α : Type*}
    (invR : G.RotationScheme → α) (invC : MapIsoClass G → α)
    (hinv : ∀ R, invC (Quotient.mk (mapIsoSetoid G) R) = invR R) (a : α) :
    ({R : G.RotationScheme |
        RotationScheme.AcceptsViaPrefixPruning hle R k ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} =
      {R : G.RotationScheme |
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a}) ∧
      threeDartCanonicalStringFinset G d₁ d₂ d₃ invR a =
        exhaustiveCanonicalStringFinset G invR a ∧
      Nat.card {R : G.RotationScheme //
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} =
        Nat.card {R : G.RotationScheme //
          RotationScheme.AcceptsViaPrefixPruning hle R k ∧
            RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} ∧
      Nat.card {R : G.RotationScheme //
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} =
        (threeDartCanonicalStringFinset G d₁ d₂ d₃ invR a).card ∧
      (threeDartCanonicalStringFinset G d₁ d₂ d₃ invR a).card =
        (exhaustiveCanonicalStringFinset G invR a).card ∧
      (exhaustiveCanonicalStringFinset G invR a).card =
        Nat.card {c : MapIsoClass G // invC c = a} := by
  classical
  have hset : {R : G.RotationScheme |
      RotationScheme.AcceptsViaPrefixPruning hle R k ∧
        RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} =
      {R : G.RotationScheme |
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} := by ext R; simp
  have hsetEq : threeDartCanonicalStringFinset G d₁ d₂ d₃ invR a =
      exhaustiveCanonicalStringFinset G invR a := by
    ext s; rw [threeDartCanonicalStringFinset_mem_iff, exhaustiveCanonicalStringFinset_mem_iff]
    refine ⟨fun ⟨R, _, hRa, hs⟩ ↦ ⟨R, hRa, hs⟩, fun ⟨R, hRa, hs⟩ ↦ ?_⟩
    obtain ⟨cR, hc⟩ :=
      (orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a).surjective
        ⟨Quotient.mk (mapIsoSetoid G) R, (hinv R).trans hRa⟩
    exact ⟨cR.1, cR.2.2.1, cR.2.2.2, ((RotationScheme.canonicalString_eq_iff_isMapIso cR.1 R).mpr
      (Quotient.exact (congrArg Subtype.val hc))).trans hs⟩
  let f : {c : MapIsoClass G // invC c = a} → exhaustiveCanonicalStringFinset G invR a :=
    fun ⟨c, hc⟩ ↦ ⟨Quotient.liftOn c RotationScheme.canonicalString
      (fun _ _ h ↦ (RotationScheme.canonicalString_eq_iff_isMapIso _ _).mpr h), by
        refine Quotient.inductionOn c (fun R hR ↦ ?_) hc
        exact (exhaustiveCanonicalStringFinset_mem_iff G invR a
          (RotationScheme.canonicalString R)).mpr ⟨R, (hinv R).symm.trans hR, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq ↦ Subtype.ext ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · refine Quotient.inductionOn₂ c₁ c₂ (fun R₁ R₂ _ _ h ↦ ?_) hc₁ hc₂ (congrArg Subtype.val heq)
      exact Quotient.sound ((RotationScheme.canonicalString_eq_iff_isMapIso R₁ R₂).mp h)
    · obtain ⟨R, hRa, rfl⟩ := (exhaustiveCanonicalStringFinset_mem_iff G invR a s).mp hs
      exact ⟨⟨Quotient.mk (mapIsoSetoid G) R, (hinv R).trans hRa⟩, rfl⟩
  have hcardE : (exhaustiveCanonicalStringFinset G invR a).card =
      Nat.card {c : MapIsoClass G // invC c = a} := by
    rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard1 := Nat.card_congr
    (orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a)
  have hcard2 := Nat.card_congr
    (branchAndPruneInvariantEquiv hle k h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a)
  exact ⟨hset, hsetEq, hcard1.trans hcard2.symm, hcard1.trans (hsetEq ▸ hcardE.symm),
    congrArg Finset.card hsetEq, hcardE⟩

/-- **Complete agreement of the four canonical-testing formulations for prescribed genus**: for
any `G : SimpleGraph (Fin n)`, spanning subgraph `G₀ ≤ G`, cutoff `k`, three distinct outgoing
darts `d₁, d₂, d₃` at a common vertex, and target genus `g : ℕ`, orderly generation,
branch-and-prune partial-embedding testing, three-dart canonical-string deduplication, and
exhaustive canonical-string deduplication agree identically in accepted set and exact
cardinality. -/
theorem testing_methods_agreement_genus {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G) (k : ℕ)
    {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (g : ℕ) :
    ({R : G.RotationScheme |
        RotationScheme.AcceptsViaPrefixPruning hle R k ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ RotationScheme.genus R = g} =
      {R : G.RotationScheme |
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ RotationScheme.genus R = g}) ∧
      threeDartCanonicalStringFinset G d₁ d₂ d₃ RotationScheme.genus g =
        exhaustiveCanonicalStringFinset G RotationScheme.genus g ∧
      Nat.card {R : G.RotationScheme //
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ RotationScheme.genus R = g} =
        Nat.card {R : G.RotationScheme //
          RotationScheme.AcceptsViaPrefixPruning hle R k ∧
            RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ RotationScheme.genus R = g} ∧
      Nat.card {R : G.RotationScheme //
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ RotationScheme.genus R = g} =
        (threeDartCanonicalStringFinset G d₁ d₂ d₃ RotationScheme.genus g).card ∧
      (threeDartCanonicalStringFinset G d₁ d₂ d₃ RotationScheme.genus g).card =
        (exhaustiveCanonicalStringFinset G RotationScheme.genus g).card ∧
      (exhaustiveCanonicalStringFinset G RotationScheme.genus g).card =
        Nat.card {c : MapIsoClass G // c.genus = g} :=
  testing_methods_agreement_of_invariant hle k h₁₂ h₁₃ h₂₃ hfst₂ hfst₃
    RotationScheme.genus MapIsoClass.genus MapIsoClass.genus_mk g

/-- **Complete agreement of the four canonical-testing formulations for prescribed face count**:
for any `G : SimpleGraph (Fin n)`, spanning subgraph `G₀ ≤ G`, cutoff `k`, three distinct
outgoing darts `d₁, d₂, d₃` at a common vertex, and target face count `f : ℕ`, orderly
generation, branch-and-prune partial-embedding testing, three-dart canonical-string
deduplication, and exhaustive canonical-string deduplication agree identically in accepted set
and exact cardinality. -/
theorem testing_methods_agreement_faceCount {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G) (k : ℕ)
    {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (f : ℕ) :
    ({R : G.RotationScheme |
        RotationScheme.AcceptsViaPrefixPruning hle R k ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ R.faceCount = f} =
      {R : G.RotationScheme |
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ R.faceCount = f}) ∧
      threeDartCanonicalStringFinset G d₁ d₂ d₃ SimpleGraph.RotationScheme.faceCount f =
        exhaustiveCanonicalStringFinset G SimpleGraph.RotationScheme.faceCount f ∧
      Nat.card {R : G.RotationScheme //
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ R.faceCount = f} =
        Nat.card {R : G.RotationScheme //
          RotationScheme.AcceptsViaPrefixPruning hle R k ∧
            RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ R.faceCount = f} ∧
      Nat.card {R : G.RotationScheme //
        RotationScheme.IsCanonicalRep R ∧
          RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ R.faceCount = f} =
        (threeDartCanonicalStringFinset G d₁ d₂ d₃ SimpleGraph.RotationScheme.faceCount f).card ∧
      (threeDartCanonicalStringFinset G d₁ d₂ d₃ SimpleGraph.RotationScheme.faceCount f).card =
        (exhaustiveCanonicalStringFinset G SimpleGraph.RotationScheme.faceCount f).card ∧
      (exhaustiveCanonicalStringFinset G SimpleGraph.RotationScheme.faceCount f).card =
        Nat.card {c : MapIsoClass G // c.faceCount = f} :=
  testing_methods_agreement_of_invariant hle k h₁₂ h₁₃ h₂₃ hfst₂ hfst₃
    SimpleGraph.RotationScheme.faceCount MapIsoClass.faceCount MapIsoClass.faceCount_mk f

end TestingAgreement

/-! ### 3. Non-Vacuity Witnesses on `K₅ \ {s(2, 3)}` -/

section Witnesses

private def k5MinNext : Fin 5 → Fin 5 → Fin 5
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 1
  | 1, 0 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 4 | 2, 4 => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 4 | 3, 4 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 0
  | _, x => x

private def k5MinRot : (⊤ : SimpleGraph (Fin 5)).RotationScheme :=
  k5RotOfNext k5MinNext (by decide) (by decide) (by decide)

private lemma k5MinRot_vertexString (v : Fin 5) :
    RotationScheme.vertexString k5MinRot v = (List.finRange 5).erase v := by
  have hb : (if v = 0 then (1 : Fin 5) else 0) ≠ v := by fin_cases v <;> decide
  have hmin : ∀ w : Fin 5, w ≠ v → (if v = 0 then (1 : Fin 5) else 0) ≤ w := by
    fin_cases v <;> decide
  rw [k5_vertexString_of_eq k5MinRot v (if v = 0 then 1 else 0) hmin hb (k5MinNext v)
    fun d hd ↦ by change k5MinNext d.fst d.snd = _; rw [hd]]
  fin_cases v <;> decide

private lemma list_pairwise_lt_le_of_nodup_subset {α : Type*} [LinearOrder α] :
    ∀ (xs l : List α), xs.Pairwise (· < ·) → l.Nodup → xs.length = l.length →
      (∀ x ∈ l, x ∈ xs) → xs ≤ l
  | [], [], _, _, _, _ => le_rfl
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: xs, y :: l, hpw, hnd, hl, hsub => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    have hy := hsub y (by simp)
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy_xs
    · refine List.cons_le_cons y (list_pairwise_lt_le_of_nodup_subset xs l
        (List.pairwise_cons.mp hpw).2 (List.nodup_cons.mp hnd).2 hl fun z hz ↦ ?_)
      rcases List.mem_cons.mp (hsub z (by simp [hz])) with rfl | hz'
      · exact ((List.nodup_cons.mp hnd).1 hz).elim
      · exact hz'
    · exact le_of_lt (show List.Lex (· < ·) (x :: xs) (y :: l) from
        List.Lex.rel ((List.pairwise_cons.mp hpw).1 y hy_xs))

private lemma k5MinRot_vertexString_le (S : (⊤ : SimpleGraph (Fin 5)).RotationScheme)
    (v : Fin 5) : RotationScheme.vertexString k5MinRot v ≤ RotationScheme.vertexString S v := by
  classical
  have hlen : ((List.finRange 5).erase v).length = (RotationScheme.vertexString S v).length := by
    rw [← k5MinRot_vertexString v, RotationScheme.length_vertexString k5MinRot,
      RotationScheme.length_vertexString S]
  have hpw : ((List.finRange 5).erase v).Pairwise (· < ·) := by fin_cases v <;> decide
  rw [k5MinRot_vertexString v]
  exact list_pairwise_lt_le_of_nodup_subset _ _ hpw (RotationScheme.nodup_vertexString S v) hlen
    fun w hw ↦ by
      have hadj : (⊤ : SimpleGraph (Fin 5)).Adj v w :=
        (RotationScheme.mem_vertexString_iff S v w).mp hw
      fin_cases v <;> fin_cases w <;> first | decide | (exfalso; exact hadj rfl)

private lemma list_append_le_append_left_iff_local {α : Type*} [LinearOrder α] (p s₁ s₂ : List α) :
    p ++ s₁ ≤ p ++ s₂ ↔ s₁ ≤ s₂ := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append]
    refine ⟨fun h ↦ ?_, fun h ↦ List.cons_le_cons a (ih.mpr h)⟩
    rcases eq_or_lt_of_le h with heq | hlt
    · exact ih.mp (le_of_eq (List.cons.inj heq).2)
    · change List.Lex (· < ·) (a :: (as ++ s₁)) (a :: (as ++ s₂)) at hlt
      cases hlt with
      | rel hab => exact (lt_irrefl a hab).elim
      | cons htail => exact ih.mp (le_of_lt htail)

private lemma list_append_le_of_le_of_le {α : Type*} [LinearOrder α]
    {a b c d : List α} (hl : a.length = b.length) (hab : a ≤ b) (hcd : c ≤ d) :
    a ++ c ≤ b ++ d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using hcd
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl; simp only [List.cons_append]
      rcases eq_or_lt_of_le hab with hxy | hxy
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hxy
        exact List.cons_le_cons x ((list_append_le_append_left_iff_local xs c d).mpr hcd)
      · change List.Lex (· < ·) (x :: xs) (y :: ys) at hxy
        cases hxy with
        | rel hlt => exact le_of_lt (show List.Lex (· < ·) _ _ from List.Lex.rel hlt)
        | cons htail => exact List.cons_le_cons x (ih hl (le_of_lt htail))

private lemma k5MinRot_isCanonicalRep : RotationScheme.IsCanonicalRep k5MinRot := by
  rw [RotationScheme.isCanonicalRep_iff_forall_le k5MinRot]; intro φ
  have hle_op : ∀ S : (⊤ : SimpleGraph (Fin 5)).RotationScheme,
      RotationScheme.orientPresString k5MinRot ≤ RotationScheme.orientPresString S := fun S ↦ by
    rw [RotationScheme.orientPresString_def k5MinRot, RotationScheme.orientPresString_def S]
    have hfin5 : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
    rw [hfin5]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ∀ u : Fin 5,
        (RotationScheme.vertexString k5MinRot u).length =
          (RotationScheme.vertexString S u).length :=
      fun u ↦ by rw [RotationScheme.length_vertexString k5MinRot,
        RotationScheme.length_vertexString S]
    refine list_append_le_of_le_of_le (hlen 0) (k5MinRot_vertexString_le S 0)
      (list_append_le_of_le_of_le (hlen 1) (k5MinRot_vertexString_le S 1)
        (list_append_le_of_le_of_le (hlen 2) (k5MinRot_vertexString_le S 2)
          (list_append_le_of_le_of_le (hlen 3) (k5MinRot_vertexString_le S 3)
            (k5MinRot_vertexString_le S 4))))
  rw [RotationScheme.mapString_def k5MinRot,
    RotationScheme.mapString_def (φ.mapRotationScheme k5MinRot)]
  have hmin_k5 : RotationScheme.mapString k5MinRot = RotationScheme.orientPresString k5MinRot := by
    rw [RotationScheme.mapString_def k5MinRot]; exact min_eq_left (hle_op k5MinRot.rev)
  rw [← RotationScheme.mapString_def k5MinRot, hmin_k5]
  exact le_min (hle_op (φ.mapRotationScheme k5MinRot)) (hle_op (φ.mapRotationScheme k5MinRot).rev)

private lemma k5_sat0_del23 (σ : Equiv.Perm (Fin 5)) (h0 : σ.symm 0 = 0 ∨ σ.symm 0 = 1) :
    let K₅ : SimpleGraph (Fin 5) := ⊤
    let G₀ : SimpleGraph (Fin 5) := K₅.deleteEdges {s(2, 3)}
    let φ : K₅ ≃g K₅ := ⟨σ, σ.injective.ne_iff⟩
    (∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj v u → G₀.Adj v u) ∧
      (∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) := by
  intro K₅ G₀ φ
  refine ⟨fun v hv u hadj ↦ ?_, fun v hv u hadj ↦ ?_⟩
  · have hv0 : v = 0 := Fin.ext (by omega)
    subst hv0; rw [deleteEdges_adj]; revert u hadj; decide
  · have hv0 : v = 0 := Fin.ext (by omega)
    subst hv0; change G₀.Adj (σ.symm 0) u; rw [deleteEdges_adj]
    refine ⟨hadj, fun h ↦ ?_⟩
    rcases h0 with h' | h'
    · rw [h'] at h; clear hadj h'; revert u h; decide
    · rw [h'] at h; clear hadj h'; revert u h; decide

private lemma k5_push_prefixMapString_one (σ : Equiv.Perm (Fin 5)) (j : Fin 5) (h0 : σ.symm 0 = j)
    (f g : Fin 5 → Fin 5) (hf : ∀ w : Fin 5, f w = σ (k5MinNext j (σ.symm w)))
    (hg : ∀ w : Fin 5, g w = σ (k5MinNext j (k5MinNext j (k5MinNext j (σ.symm w))))) :
    let K₅ : SimpleGraph (Fin 5) := ⊤
    let φ : K₅ ≃g K₅ := ⟨σ, σ.injective.ne_iff⟩
    RotationScheme.prefixMapString (φ.mapRotationScheme k5MinRot) 1 =
      min [1, f 1, f (f 1), f (f (f 1))] [1, g 1, g (g 1), g (g (g 1))] := by
  intro K₅ φ
  exact k5_prefixMapString_one_of_vs _
    (k5_vertexString_of_eq (φ.mapRotationScheme k5MinRot) 0 1 (by decide) (by decide) f
      fun d hd ↦ by
        rw [Iso.rot_mapRotationScheme_apply, SimpleGraph.Iso.dartEquiv_snd, hf]
        change σ (k5MinNext (σ.symm d.fst) (σ.symm d.snd)) = _; rw [hd, h0])
    (k5_vertexString_of_eq (φ.mapRotationScheme k5MinRot).rev 0 1 (by decide) (by decide) g
      fun d hd ↦ by
        rw [Iso.rev_mapRotationScheme, Iso.rot_mapRotationScheme_apply,
          SimpleGraph.Iso.dartEquiv_snd, hg]
        change σ (k5MinNext (σ.symm d.fst) (k5MinNext (σ.symm d.fst) (k5MinNext (σ.symm d.fst)
          (σ.symm d.snd)))) = _
        rw [hd, h0])

/-- **Intended-domain non-vacuity witness for strict early prefix pruning**: on
`K₅ = (⊤ : SimpleGraph (Fin 5))` with `G₀ = K₅.deleteEdges {s(2, 3)}`, there exists a partial
embedding `R₀ : G₀.RotationScheme` and a nontrivial automorphism `φ : K₅ ≃g K₅` with vertex `0`
and `φ.symm 0` saturated in `G₀` such that
`RotationScheme.autPrefixMapString R₀ φ 1 hsatφ < RotationScheme.prefixMapString R₀ 1`
(so every completion `R` of `R₀` is strictly pruned and non-canonical). -/
theorem exists_strict_prefix_pruned_partial_embedding :
    let K₅ : SimpleGraph (Fin 5) := ⊤
    let G₀ : SimpleGraph (Fin 5) := K₅.deleteEdges {s(2, 3)}
    let hle : G₀ ≤ K₅ := K₅.deleteEdges_le {s(2, 3)}
    ∃ (R₀ : G₀.RotationScheme) (φ : K₅ ≃g K₅)
      (hsatφ : ∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
      (∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj v u → G₀.Adj v u) ∧
      φ ≠ SimpleGraph.Iso.refl ∧
      RotationScheme.autPrefixMapString R₀ φ 1 hsatφ < RotationScheme.prefixMapString R₀ 1 ∧
      ∀ R : K₅.RotationScheme,
        RotationScheme.restrictSubgraph hle R = R₀ → ¬ RotationScheme.IsCanonicalRep R := by
  intro K₅ G₀ hle
  let φ : K₅ ≃g K₅ := ⟨Equiv.swap (2 : Fin 5) 3, (Equiv.swap (2 : Fin 5) 3).injective.ne_iff⟩
  let R : K₅.RotationScheme := φ.mapRotationScheme k5MinRot
  let R₀ := RotationScheme.restrictSubgraph hle R
  have hsat₀ := (k5_sat0_del23 (Equiv.swap 2 3) (Or.inl rfl)).1
  have hsatφ := (k5_sat0_del23 (Equiv.swap 2 3) (Or.inl rfl)).2
  have hφne : φ ≠ SimpleGraph.Iso.refl := fun h ↦ by
    have h2 : Equiv.swap (2 : Fin 5) 3 2 = 2 := DFunLike.congr_fun h 2
    revert h2; decide
  have hR₀_pref : RotationScheme.prefixMapString R₀ 1 = [1, 3, 2, 4] := by
    rw [← (RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq
        (R := R) (R₀ := R₀) rfl hsat₀).2.2,
      k5_push_prefixMapString_one (Equiv.swap 2 3) 0 rfl _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)]
    decide
  have hRR : φ.mapRotationScheme R = k5MinRot := by
    dsimp only [R]
    have hid : φ.trans φ = SimpleGraph.Iso.refl := by apply RelIso.ext; intro x; simp [φ]
    rw [Iso.mapRotationScheme_trans, hid, Iso.mapRotationScheme_refl]
  have hAut_pref : RotationScheme.autPrefixMapString R₀ φ 1 hsatφ = [1, 2, 3, 4] := by
    rw [← RotationScheme.prefixMapString_mapRotationScheme_eq_aut
        (R := R) (R₀ := R₀) rfl φ 1 hsatφ, hRR,
      ← Iso.mapRotationScheme_refl (G := K₅) k5MinRot]
    change RotationScheme.prefixMapString (SimpleGraph.Iso.mapRotationScheme
      (⟨(1 : Equiv.Perm (Fin 5)), (1 : Equiv.Perm (Fin 5)).injective.ne_iff⟩ : K₅ ≃g K₅)
      k5MinRot) 1 = [1, 2, 3, 4]
    rw [k5_push_prefixMapString_one 1 0 rfl _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)]; decide
  have hlt :
      RotationScheme.autPrefixMapString R₀ φ 1 hsatφ < RotationScheme.prefixMapString R₀ 1 := by
    rw [hAut_pref, hR₀_pref]; decide
  exact ⟨R₀, φ, hsatφ, hsat₀, hφne, hlt, fun R' hR' ↦
    (RotationScheme.prefix_pruning_not_isCanonicalRep hsat₀ hsatφ hlt hR').2⟩

/-- **Intended-domain non-vacuity witness for strict prefix automorphism elimination with a
canonical completion**: on `K₅ = (⊤ : SimpleGraph (Fin 5))` with
`G₀ = K₅.deleteEdges {s(2, 3)}`, there exists a partial embedding `R₀ : G₀.RotationScheme`
admitting a canonical completion `R` and a nontrivial automorphism `φ ≠ SimpleGraph.Iso.refl`
strictly eliminated at cutoff `k = 1`
(`RotationScheme.prefixMapString R₀ 1 < RotationScheme.autPrefixMapString R₀ φ 1 hsatφ`). -/
theorem exists_strict_aut_eliminated_partial_embedding_with_canonical :
    let K₅ : SimpleGraph (Fin 5) := ⊤
    let G₀ : SimpleGraph (Fin 5) := K₅.deleteEdges {s(2, 3)}
    let hle : G₀ ≤ K₅ := K₅.deleteEdges_le {s(2, 3)}
    ∃ (R₀ : G₀.RotationScheme) (φ : K₅ ≃g K₅)
      (hsatφ : ∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u)
      (R : K₅.RotationScheme),
      (∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj v u → G₀.Adj v u) ∧
      φ ≠ SimpleGraph.Iso.refl ∧ RotationScheme.restrictSubgraph hle R = R₀ ∧
      RotationScheme.IsCanonicalRep R ∧
      RotationScheme.prefixMapString R₀ 1 < RotationScheme.autPrefixMapString R₀ φ 1 hsatφ := by
  intro K₅ G₀ hle
  let R := k5MinRot; let R₀ := RotationScheme.restrictSubgraph hle R
  let φ : K₅ ≃g K₅ := ⟨Equiv.swap (2 : Fin 5) 3, (Equiv.swap (2 : Fin 5) 3).injective.ne_iff⟩
  have hsat₀ := (k5_sat0_del23 (Equiv.swap 2 3) (Or.inl rfl)).1
  have hsatφ := (k5_sat0_del23 (Equiv.swap 2 3) (Or.inl rfl)).2
  have hφne : φ ≠ SimpleGraph.Iso.refl := fun h ↦ by
    have h2 : Equiv.swap (2 : Fin 5) 3 2 = 2 := DFunLike.congr_fun h 2
    revert h2; decide
  have hR₀_pref : RotationScheme.prefixMapString R₀ 1 = [1, 2, 3, 4] := by
    rw [← (RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq
        (R := R) (R₀ := R₀) rfl hsat₀).2.2]
    change RotationScheme.prefixMapString (SimpleGraph.Iso.mapRotationScheme
      (⟨(1 : Equiv.Perm (Fin 5)), (1 : Equiv.Perm (Fin 5)).injective.ne_iff⟩ : K₅ ≃g K₅)
      k5MinRot) 1 = [1, 2, 3, 4]
    rw [k5_push_prefixMapString_one 1 0 rfl _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)]; decide
  have hAut_pref : RotationScheme.autPrefixMapString R₀ φ 1 hsatφ = [1, 3, 2, 4] := by
    rw [← RotationScheme.prefixMapString_mapRotationScheme_eq_aut
        (R := R) (R₀ := R₀) rfl φ 1 hsatφ,
      k5_push_prefixMapString_one (Equiv.swap 2 3) 0 rfl _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)]
    decide
  have hlt :
      RotationScheme.prefixMapString R₀ 1 < RotationScheme.autPrefixMapString R₀ φ 1 hsatφ := by
    rw [hR₀_pref, hAut_pref]; decide
  exact ⟨R₀, φ, hsatφ, R, hsat₀, hφne, rfl, k5MinRot_isCanonicalRep, hlt⟩

/-- **Intended-domain non-vacuity witness for equal-prefix suffix continuation**: on
`K₅ = (⊤ : SimpleGraph (Fin 5))` with `G₀ = K₅.deleteEdges {s(2, 3)}`, there exists a partial
embedding `R₀ : G₀.RotationScheme` and a nontrivial automorphism `φ = (0 1)` such that
`RotationScheme.prefixMapString R₀ 1 = RotationScheme.autPrefixMapString R₀ φ 1 hsatφ`, yet the
`k = 1` suffix decides canonicity across completions of `R₀`. -/
theorem exists_equal_prefix_offset_witness_top_fin5 :
    let K₅ : SimpleGraph (Fin 5) := ⊤
    let G₀ : SimpleGraph (Fin 5) := K₅.deleteEdges {s(2, 3)}
    let hle : G₀ ≤ K₅ := K₅.deleteEdges_le {s(2, 3)}
    ∃ (R₀ : G₀.RotationScheme) (φ : K₅ ≃g K₅)
      (hsatφ : ∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u),
      (∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj v u → G₀.Adj v u) ∧
      φ ≠ SimpleGraph.Iso.refl ∧
      RotationScheme.prefixMapString R₀ 1 = RotationScheme.autPrefixMapString R₀ φ 1 hsatφ ∧
      ∀ R : K₅.RotationScheme, RotationScheme.restrictSubgraph hle R = R₀ →
        (RotationScheme.mapString R ≤ RotationScheme.mapString (φ.mapRotationScheme R) ↔
          RotationScheme.suffixMapString R 1 ≤
            RotationScheme.suffixMapString (φ.mapRotationScheme R) 1) := by
  intro K₅ G₀ hle
  let R := k5MinRot; let R₀ := RotationScheme.restrictSubgraph hle R
  let φ : K₅ ≃g K₅ := ⟨Equiv.swap (0 : Fin 5) 1, (Equiv.swap (0 : Fin 5) 1).injective.ne_iff⟩
  have hsat₀ := (k5_sat0_del23 (Equiv.swap 0 1) (Or.inr rfl)).1
  have hsatφ := (k5_sat0_del23 (Equiv.swap 0 1) (Or.inr rfl)).2
  have hφne : φ ≠ SimpleGraph.Iso.refl := fun h ↦ by
    have h0 : Equiv.swap (0 : Fin 5) 1 0 = 0 := DFunLike.congr_fun h 0
    revert h0; decide
  have hR₀_pref : RotationScheme.prefixMapString R₀ 1 = [1, 2, 3, 4] := by
    rw [← (RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq
        (R := R) (R₀ := R₀) rfl hsat₀).2.2]
    change RotationScheme.prefixMapString (SimpleGraph.Iso.mapRotationScheme
      (⟨(1 : Equiv.Perm (Fin 5)), (1 : Equiv.Perm (Fin 5)).injective.ne_iff⟩ : K₅ ≃g K₅)
      k5MinRot) 1 = [1, 2, 3, 4]
    rw [k5_push_prefixMapString_one 1 0 rfl _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)]; decide
  have hAut_pref : RotationScheme.autPrefixMapString R₀ φ 1 hsatφ = [1, 2, 3, 4] := by
    rw [← RotationScheme.prefixMapString_mapRotationScheme_eq_aut
        (R := R) (R₀ := R₀) rfl φ 1 hsatφ,
      k5_push_prefixMapString_one (Equiv.swap 0 1) 1 rfl _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)]
    decide
  exact ⟨R₀, φ, hsatφ, hsat₀, hφne, hR₀_pref.trans hAut_pref.symm, fun R' hR' ↦
    RotationScheme.prefix_equal_suffix_le_iff hsat₀ hsatφ (hR₀_pref.trans hAut_pref.symm) hR'⟩

end Witnesses

end Papers.arxiv_2408_16512
