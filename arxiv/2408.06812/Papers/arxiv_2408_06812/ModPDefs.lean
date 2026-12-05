module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Three Applications of
   Coverings to Difference Patterns", arXiv:2408.06812, https://arxiv.org/abs/2408.06812, DOI:
   https://doi.org/10.1137/24m1720111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06812.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mod-`p` Linear Forms, Tensor Forms, and Block Collections

Definitions and basic APIs for the mod-`p` quasirandomness reduction (Section 1.2 and Section 3.3
of `arXiv:2408.06812`): linear forms `φ : 𝔽_p^n → 𝔽_p`, their supports `Z(φ)`, induced tensor forms
`Φ : 𝔽_p^{[n]^d} → 𝔽_p`, product-block collections `𝒞(X_i, U)`, and statement `(S_{p, η})` of
Theorem 1.12.

## Main declarations

* `Papers.arxiv_2408_06812.linearFormEval`, `Papers.arxiv_2408_06812.linearFormSupport`,
  `Papers.arxiv_2408_06812.tensorFormCoeff`, `Papers.arxiv_2408_06812.tensorFormEval`,
  `Papers.arxiv_2408_06812.tensorFormEval_piFinset_family`,
  `Papers.arxiv_2408_06812.tensorFormEval_piFinset`.
* `Papers.arxiv_2408_06812.blockUnion`, `Papers.arxiv_2408_06812.blockEmbed`,
  `Papers.arxiv_2408_06812.IsConstOnBlocks`, `Papers.arxiv_2408_06812.blockCollection`,
  `Papers.arxiv_2408_06812.blockCollection_eq_image`,
  `Papers.arxiv_2408_06812.card_blockCollection`,
  `Papers.arxiv_2408_06812.tensorFormEval_blockEmbed`,
  `Papers.arxiv_2408_06812.QuasirandomModPStmt`.
-/

public section

namespace Papers.arxiv_2408_06812

/-- Evaluation of the mod-`p` linear form `φ(x) = ∑ z, a z * x z` on the indicator of `S`. -/
def linearFormEval {p n : ℕ} (a : Fin n → ZMod p) (S : Finset (Fin n)) : ZMod p :=
  ∑ z ∈ S, a z

/-- Unfolding equality for `linearFormEval`. -/
lemma linearFormEval_def {p n : ℕ} (a : Fin n → ZMod p) (S : Finset (Fin n)) :
    linearFormEval a S = ∑ z ∈ S, a z := by rfl

/-- Support `Z(φ) = {z ∈ [n] : a_z ≠ 0}` of a mod-`p` linear form. -/
def linearFormSupport {p n : ℕ} (a : Fin n → ZMod p) : Finset (Fin n) :=
  Finset.univ.filter fun z ↦ a z ≠ 0

/-- Unfolding equality for `linearFormSupport`. -/
lemma linearFormSupport_def {p n : ℕ} (a : Fin n → ZMod p) :
    linearFormSupport a = Finset.univ.filter fun z ↦ a z ≠ 0 := by rfl

/-- Membership characterization for `linearFormSupport`. -/
@[simp]
lemma mem_linearFormSupport {p n : ℕ} (a : Fin n → ZMod p) (z : Fin n) :
    z ∈ linearFormSupport a ↔ a z ≠ 0 := by
  simp [linearFormSupport]

/-- Coefficient `a_{u_1} ⋯ a_{u_d}` of the induced tensor linear form `Φ`. -/
def tensorFormCoeff {p d n : ℕ} (a : Fin n → ZMod p) (u : Fin d → Fin n) : ZMod p :=
  ∏ k : Fin d, a (u k)

/-- Unfolding equality for `tensorFormCoeff`. -/
lemma tensorFormCoeff_def {p d n : ℕ} (a : Fin n → ZMod p) (u : Fin d → Fin n) :
    tensorFormCoeff a u = ∏ k : Fin d, a (u k) := by rfl

/-- Evaluation of the induced tensor linear form `Φ(A) = ∑_{u ∈ A} ∏_k a_{u_k}` (`main.tex:254`). -/
def tensorFormEval {p d n : ℕ} (a : Fin n → ZMod p) (A : Finset (Fin d → Fin n)) : ZMod p :=
  ∑ u ∈ A, tensorFormCoeff a u

/-- Unfolding equality for `tensorFormEval`. -/
lemma tensorFormEval_def {p d n : ℕ} (a : Fin n → ZMod p) (A : Finset (Fin d → Fin n)) :
    tensorFormEval a A = ∑ u ∈ A, tensorFormCoeff a u := by rfl

/-- Additivity of `tensorFormEval` on disjoint unions. -/
lemma tensorFormEval_union_disjoint {p d n : ℕ} (a : Fin n → ZMod p)
    {A B : Finset (Fin d → Fin n)} (h : Disjoint A B) :
    tensorFormEval a (A ∪ B) = tensorFormEval a A + tensorFormEval a B := by
  simp [tensorFormEval_def, Finset.sum_union h]

/-- Factorization `Φ(X₁ × ⋯ × X_d) = ∏_k φ(X_k)` (`main.tex:472`). -/
theorem tensorFormEval_piFinset_family {p d n : ℕ} (a : Fin n → ZMod p)
    (Y : Fin d → Finset (Fin n)) :
    tensorFormEval a (Fintype.piFinset Y) = ∏ k : Fin d, linearFormEval a (Y k) := by
  simp only [tensorFormEval_def, tensorFormCoeff_def, linearFormEval_def]
  rw [Finset.prod_univ_sum (t := Y) (f := fun _ z ↦ a z)]

/-- Factorization `Φ(S^d) = φ(S)^d` (`main.tex:254`). -/
theorem tensorFormEval_piFinset {p d n : ℕ} (a : Fin n → ZMod p) (S : Finset (Fin n)) :
    tensorFormEval a (Fintype.piFinset (fun _ : Fin d ↦ S)) = (linearFormEval a S) ^ d := by
  rw [tensorFormEval_piFinset_family]
  simp

/-- Union `X = X₁ ∪ ⋯ ∪ X_m` of a family of blocks. -/
def blockUnion {n m : ℕ} (X : Fin m → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion X

/-- Unfolding equality for `blockUnion`. -/
lemma blockUnion_def {n m : ℕ} (X : Fin m → Finset (Fin n)) :
    blockUnion X = Finset.univ.biUnion X := by rfl

/-- Membership characterization for `blockUnion`. -/
@[simp]
lemma mem_blockUnion {n m : ℕ} (X : Fin m → Finset (Fin n)) (z : Fin n) :
    z ∈ blockUnion X ↔ ∃ j : Fin m, z ∈ X j := by
  simp [blockUnion]

/-- Block-inflation map `h(B) = U ∪ ⋃_{(j₁,…,j_d) ∈ B} (X_{j₁} × ⋯ × X_{j_d})` (`main.tex:506`). -/
def blockEmbed {d n m : ℕ} (X : Fin m → Finset (Fin n)) (U : Finset (Fin d → Fin n))
    (B : Finset (Fin d → Fin m)) : Finset (Fin d → Fin n) :=
  U ∪ B.biUnion fun j ↦ Fintype.piFinset fun k ↦ X (j k)

/-- Unfolding equality for `blockEmbed`. -/
lemma blockEmbed_def {d n m : ℕ} (X : Fin m → Finset (Fin n)) (U : Finset (Fin d → Fin n))
    (B : Finset (Fin d → Fin m)) :
    blockEmbed X U B = U ∪ B.biUnion fun j ↦ Fintype.piFinset fun k ↦ X (j k) := by rfl

/-- Membership characterization for `blockEmbed`. -/
@[simp]
lemma mem_blockEmbed {d n m : ℕ} (X : Fin m → Finset (Fin n)) (U : Finset (Fin d → Fin n))
    (B : Finset (Fin d → Fin m)) (u : Fin d → Fin n) :
    u ∈ blockEmbed X U B ↔ u ∈ U ∨ ∃ j ∈ B, ∀ k : Fin d, u k ∈ X (j k) := by
  simp [blockEmbed, Fintype.mem_piFinset]

/-- Predicate asserting that `1_A` is constant on every product block `X_{j₁} × ⋯ × X_{j_d}`. -/
def IsConstOnBlocks {d n m : ℕ} (X : Fin m → Finset (Fin n))
    (A : Finset (Fin d → Fin n)) : Prop :=
  ∀ (j : Fin d → Fin m) (u v : Fin d → Fin n),
    (∀ k, u k ∈ X (j k)) → (∀ k, v k ∈ X (j k)) → (u ∈ A ↔ v ∈ A)

/-- Unfolding equality for `IsConstOnBlocks`. -/
lemma isConstOnBlocks_def {d n m : ℕ} (X : Fin m → Finset (Fin n))
    (A : Finset (Fin d → Fin n)) :
    IsConstOnBlocks X A =
      (∀ (j : Fin d → Fin m) (u v : Fin d → Fin n),
        (∀ k, u k ∈ X (j k)) → (∀ k, v k ∈ X (j k)) → (u ∈ A ↔ v ∈ A)) := by rfl

/-- Decidability of `IsConstOnBlocks`. -/
instance instDecidableIsConstOnBlocks {d n m : ℕ} (X : Fin m → Finset (Fin n))
    (A : Finset (Fin d → Fin n)) : Decidable (IsConstOnBlocks X A) :=
  decidable_of_iff
    (∀ (j : Fin d → Fin m) (u v : Fin d → Fin n),
      (∀ k, u k ∈ X (j k)) → (∀ k, v k ∈ X (j k)) → (u ∈ A ↔ v ∈ A))
    (isConstOnBlocks_def X A).symm.to_iff

/-- The block collection `𝒞(X, U)` of subsets constant on product blocks with exterior `U`
(`main.tex:454`). -/
noncomputable def blockCollection {d n m : ℕ} (X : Fin m → Finset (Fin n))
    (U : Finset (Fin d → Fin n)) : Finset (Finset (Fin d → Fin n)) := by
  classical
  exact Finset.univ.filter fun A ↦
    IsConstOnBlocks X A ∧ A \ Fintype.piFinset (fun _ : Fin d ↦ blockUnion X) = U

/-- Membership characterization for `blockCollection`. -/
@[simp]
lemma mem_blockCollection {d n m : ℕ} (X : Fin m → Finset (Fin n))
    (U A : Finset (Fin d → Fin n)) :
    A ∈ blockCollection X U ↔
      IsConstOnBlocks X A ∧ A \ Fintype.piFinset (fun _ : Fin d ↦ blockUnion X) = U := by
  classical
  simp [blockCollection]

/-- `blockEmbed X U` is injective when the blocks `X j` are pairwise disjoint and nonempty and
`U` is disjoint from `(blockUnion X)^d`. -/
lemma blockEmbed_injective {d n m : ℕ} {X : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hne : ∀ j, (X j).Nonempty)
    {U : Finset (Fin d → Fin n)}
    (hU : Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion X))) :
    Function.Injective (blockEmbed X U) := by
  intro B₁ B₂ hEq
  choose rep hrep using hne
  ext j
  let u : Fin d → Fin n := fun k ↦ rep (j k)
  have huNotU : u ∉ U := by
    intro huU
    refine Finset.disjoint_left.mp hU huU ?_
    rw [Fintype.mem_piFinset]
    intro k
    exact (mem_blockUnion X (u k)).mpr ⟨j k, hrep (j k)⟩
  have hmem : ∀ B : Finset (Fin d → Fin m), u ∈ blockEmbed X U B ↔ j ∈ B := by
    intro B
    rw [mem_blockEmbed]
    constructor
    · rintro (huU | ⟨j', hj', hmem'⟩)
      · exact absurd huU huNotU
      · have hjEq : j' = j := funext fun k ↦ by
          by_contra hne_k
          exact Finset.disjoint_left.mp (hdisj hne_k) (hmem' k) (hrep (j k))
        exact hjEq ▸ hj'
    · intro hjB
      exact Or.inr ⟨j, hjB, fun k ↦ hrep (j k)⟩
  rw [← hmem B₁, ← hmem B₂, hEq]

/-- When blocks `X j` are pairwise disjoint and nonempty and `U` is exterior, `blockCollection X U`
is the image of `Finset.univ` under `blockEmbed X U`. -/
theorem blockCollection_eq_image {d n m : ℕ} {X : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hne : ∀ j, (X j).Nonempty)
    {U : Finset (Fin d → Fin n)}
    (hU : Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion X))) :
    blockCollection X U = Finset.univ.image (blockEmbed X U) := by
  choose rep hrep using hne
  ext A
  simp only [mem_blockCollection, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hconst, hsdiff⟩
    let B : Finset (Fin d → Fin m) := Finset.univ.filter fun j ↦ (fun k ↦ rep (j k)) ∈ A
    refine ⟨B, ?_⟩
    ext u
    rw [mem_blockEmbed]
    constructor
    · rintro (huU | ⟨j, hjB, huj⟩)
      · have hsub : U ⊆ A := hsdiff ▸ Finset.sdiff_subset
        exact hsub huU
      · have hrepA : (fun k ↦ rep (j k)) ∈ A := (Finset.mem_filter.mp hjB).2
        exact (hconst j (fun k ↦ rep (j k)) u (fun k ↦ hrep (j k)) huj).mp hrepA
    · intro huA
      by_cases huIn : u ∈ Fintype.piFinset (fun _ : Fin d ↦ blockUnion X)
      · right
        rw [Fintype.mem_piFinset] at huIn
        choose j hj using fun k ↦ (mem_blockUnion X (u k)).mp (huIn k)
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
        exact (hconst j u (fun k ↦ rep (j k)) hj (fun k ↦ hrep (j k))).mp huA
      · left
        rw [← hsdiff]
        exact Finset.mem_sdiff.mpr ⟨huA, huIn⟩
  · rintro ⟨B, rfl⟩
    refine ⟨?_, ?_⟩
    · intro j u v hu hv
      have huNotU : u ∉ U := fun huU ↦ Finset.disjoint_left.mp hU huU
        (Fintype.mem_piFinset.mpr fun k ↦ (mem_blockUnion X (u k)).mpr ⟨j k, hu k⟩)
      have hvNotU : v ∉ U := fun hvU ↦ Finset.disjoint_left.mp hU hvU
        (Fintype.mem_piFinset.mpr fun k ↦ (mem_blockUnion X (v k)).mpr ⟨j k, hv k⟩)
      simp only [mem_blockEmbed, huNotU, hvNotU, false_or]
      constructor
      · rintro ⟨j', hj'B, huj'⟩
        have hjEq : j' = j := funext fun k ↦ by
          by_contra hne_k
          exact Finset.disjoint_left.mp (hdisj hne_k) (huj' k) (hu k)
        exact ⟨j, hjEq ▸ hj'B, hv⟩
      · rintro ⟨j', hj'B, hvj'⟩
        have hjEq : j' = j := funext fun k ↦ by
          by_contra hne_k
          exact Finset.disjoint_left.mp (hdisj hne_k) (hvj' k) (hv k)
        exact ⟨j, hjEq ▸ hj'B, hu⟩
    · ext u
      simp only [Finset.mem_sdiff, mem_blockEmbed, Fintype.mem_piFinset, mem_blockUnion]
      constructor
      · rintro ⟨huU | ⟨j, _, huj⟩, huOut⟩
        · exact huU
        · exfalso
          exact huOut fun k ↦ ⟨j k, huj k⟩
      · intro huU
        refine ⟨Or.inl huU, fun huIn ↦ ?_⟩
        exact Finset.disjoint_left.mp hU huU (Fintype.mem_piFinset.mpr fun k ↦
          (mem_blockUnion X (u k)).mpr (huIn k))

/-- Exact cardinality `(blockCollection X U).card = 2 ^ (m ^ d)`. -/
theorem card_blockCollection {d n m : ℕ} {X : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hne : ∀ j, (X j).Nonempty)
    {U : Finset (Fin d → Fin n)}
    (hU : Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion X))) :
    (blockCollection X U).card = 2 ^ (m ^ d) := by
  rw [blockCollection_eq_image hdisj hne hU,
    Finset.card_image_of_injective _ (blockEmbed_injective hdisj hne hU),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- If `φ(X_j) = 0` for all `j` and `d ≥ 1`, then `Φ` takes the constant value `Φ(U)` on
`blockEmbed X U B`. -/
theorem tensorFormEval_blockEmbed {p d n m : ℕ} (hd : 1 ≤ d) (a : Fin n → ZMod p)
    {X : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hzero : ∀ j : Fin m, linearFormEval a (X j) = 0)
    {U : Finset (Fin d → Fin n)}
    (hU : Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion X)))
    (B : Finset (Fin d → Fin m)) :
    tensorFormEval a (blockEmbed X U B) = tensorFormEval a U := by
  rw [blockEmbed_def, tensorFormEval_union_disjoint]
  · have hbi : tensorFormEval a (B.biUnion fun j ↦ Fintype.piFinset fun k ↦ X (j k)) = 0 := by
      rw [tensorFormEval_def, Finset.sum_biUnion]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        change tensorFormEval a (Fintype.piFinset fun k ↦ X (j k)) = 0
        rw [tensorFormEval_piFinset_family]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (hzero (j ⟨0, hd⟩))
      · intro j₁ _ j₂ _ hjne
        change Disjoint (Fintype.piFinset fun k ↦ X (j₁ k)) (Fintype.piFinset fun k ↦ X (j₂ k))
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rw [Fintype.mem_piFinset] at hu₁ hu₂
        have ⟨k, hk⟩ : ∃ k, j₁ k ≠ j₂ k := by
          by_contra h
          push Not at h
          exact hjne (funext h)
        exact Finset.disjoint_left.mp (hdisj hk) (hu₁ k) (hu₂ k)
    rw [hbi, add_zero]
  · refine Finset.disjoint_of_subset_right ?_ hU
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨j, _, huj⟩
    rw [Fintype.mem_piFinset] at huj ⊢
    intro k
    exact (mem_blockUnion X (u k)).mpr ⟨j k, huj k⟩

/-- Statement `(S_{p, η})` of Theorem 1.12 (`main.tex:271`): every dense family `𝒜 ⊆ 𝒫([n]^d)`
that is `η`-quasirandom with respect to all mod-`p` induced tensor linear forms `Φ` contains a
`d`-th power difference pair. -/
def QuasirandomModPStmt (p : ℕ) (η : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
        δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
        (∀ (a : Fin n → ZMod p) (y : ZMod p),
          |subsetProb 𝒜 (fun A ↦ tensorFormEval a A = y) -
            uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)| ≤ η) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
          ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)

/-- Unfolding equality for `QuasirandomModPStmt`. -/
lemma quasirandomModPStmt_def (p : ℕ) (η : ℝ) :
    QuasirandomModPStmt p η =
      (∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
            δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
            (∀ (a : Fin n → ZMod p) (y : ZMod p),
              |subsetProb 𝒜 (fun A ↦ tensorFormEval a A = y) -
                uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)| ≤ η) →
            ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
              ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) := by rfl

/-- Logical characterization of `QuasirandomModPStmt`. -/
@[simp]
lemma quasirandomModPStmt_iff (p : ℕ) (η : ℝ) :
    QuasirandomModPStmt p η ↔
      ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
            δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
            (∀ (a : Fin n → ZMod p) (y : ZMod p),
              |subsetProb 𝒜 (fun A ↦ tensorFormEval a A = y) -
                uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)| ≤ η) →
            ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
              ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by rfl

end Papers.arxiv_2408_06812
