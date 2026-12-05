module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nebojša Elez and Ognjen Papaz,
"On a generalization of compact and connected spaces", arXiv:2404.04203 (v1),
https://arxiv.org/abs/2404.04203v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Generalized Compact and Connected (GCC) Spaces

This module formalizes generalized compact and connected (GCC) spaces, topological direct sums of
subspaces, the six-way equivalence characterizing GCC spaces, closure and permanence properties of
the GCC class, and the relationship with clopen-compact (CLP-compact) spaces from Nebojša Elez and
Ognjen Papaz, *On a generalization of compact and connected spaces* (`arXiv:2404.04203v1`,
`main.tex`, lines 149--226), under standard Lean axioms.

## Main declarations

- **GCC spaces and basic equivalences**:
  - `Papers.arxiv_2404_04203.IsGCCSpace`, `Papers.arxiv_2404_04203.isGCCSpace_iff`,
    `Papers.arxiv_2404_04203.instIsGCCSpaceOfIsEmpty`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_not_exists_nat_disjoint_open_cover`,
    `Papers.arxiv_2404_04203.homeomorph_isGCCSpace_iff`.
- **Topological direct sums of subspaces**:
  - `Papers.arxiv_2404_04203.IsTopologicalDirectSum`,
    `Papers.arxiv_2404_04203.isTopologicalDirectSum_def`,
    `Papers.arxiv_2404_04203.isTopologicalDirectSum_iff_isOpen`.
- **Characterizations of GCC spaces**:
  - `Papers.arxiv_2404_04203.isGCCSpace_tfae`: six-way equivalence between `IsGCCSpace`, finite
    subcovers of disjoint open covers, finite subcovers of countable clopen covers, nonempty
    intersection of antitone sequences of nonempty clopen sets, nonexistence of continuous
    surjections onto `ℕ`, and indecomposability into infinite topological direct sums of nonempty
    subspaces.
  - `Papers.arxiv_2404_04203.IsGCCSpace.exists_finset_of_disjoint_open_cover`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_forall_disjoint_open_cover`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_nat_disjoint_open_cover`,
    `Papers.arxiv_2404_04203.IsGCCSpace.exists_finset_of_nat_clopen_cover`,
    `Papers.arxiv_2404_04203.IsGCCSpace.exists_finset_of_countable_clopen_cover`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_countable_clopen_cover`,
    `Papers.arxiv_2404_04203.IsGCCSpace.nonempty_iInter_of_antitone_isClopen`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_antitone_isClopen_iInter_nonempty`,
    `Papers.arxiv_2404_04203.IsGCCSpace.not_surjective_nat`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_not_exists_continuous_surjective_nat`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_not_isTopologicalDirectSum`,
    `Papers.arxiv_2404_04203.isGCCSpace_iff_not_homeomorph_sigma`.
- **Permanence properties and subclasses**:
  - `Papers.arxiv_2404_04203.instIsGCCSpaceOfCountablyCompactSpace`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_compactSpace`,
    `Papers.arxiv_2404_04203.instIsGCCSpaceOfPreconnectedSpace`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_connectedSpace`,
    `Papers.arxiv_2404_04203.IsGCCSpace.of_continuous_surjective`,
    `Papers.arxiv_2404_04203.IsGCCSpace.range`, `Papers.arxiv_2404_04203.IsGCCSpace.image`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_isClopen`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_dense`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_finite_iUnion`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_union`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_coarser`, `Papers.arxiv_2404_04203.isGCCSpace_of_le`.
- **CLP-compactness and discrete counterexamples**:
  - `Papers.arxiv_2404_04203.IsCLPCompactSpace`,
    `Papers.arxiv_2404_04203.isCLPCompactSpace_iff`,
    `Papers.arxiv_2404_04203.IsCLPCompactSpace.elim_finite_subcover`,
    `Papers.arxiv_2404_04203.homeomorph_isCLPCompactSpace_iff`,
    `Papers.arxiv_2404_04203.instIsCLPCompactSpaceOfCompactSpace`,
    `Papers.arxiv_2404_04203.instIsGCCSpaceOfIsCLPCompactSpace`,
    `Papers.arxiv_2404_04203.isCLPCompactSpace_of_secondCountableTopology`,
    `Papers.arxiv_2404_04203.not_isGCCSpace_nat`,
    `Papers.arxiv_2404_04203.not_isCLPCompactSpace_nat`.

## Source correspondence

- Definition 1 (`main.tex` line 159): `Papers.arxiv_2404_04203.IsGCCSpace`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_not_exists_nat_disjoint_open_cover`.
- Direct sum of subspaces (`main.tex` line 192; Engelking §2.2):
  `Papers.arxiv_2404_04203.IsTopologicalDirectSum`,
  `Papers.arxiv_2404_04203.isTopologicalDirectSum_iff_isOpen`.
- Theorem 1 (`main.tex` lines 180--206): `Papers.arxiv_2404_04203.isGCCSpace_tfae`,
  `Papers.arxiv_2404_04203.IsGCCSpace.exists_finset_of_disjoint_open_cover`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_forall_disjoint_open_cover`,
  `Papers.arxiv_2404_04203.IsGCCSpace.exists_finset_of_countable_clopen_cover`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_countable_clopen_cover`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_antitone_isClopen_iInter_nonempty`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_not_exists_continuous_surjective_nat`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_not_isTopologicalDirectSum`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_not_homeomorph_sigma`.
- Proposition 1 (`main.tex` lines 210--223):
  - Part 1 (line 212): `Papers.arxiv_2404_04203.instIsGCCSpaceOfCountablyCompactSpace`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_compactSpace`,
    `Papers.arxiv_2404_04203.instIsGCCSpaceOfPreconnectedSpace`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_connectedSpace`.
  - Part 2 (line 214): `Papers.arxiv_2404_04203.IsGCCSpace.of_continuous_surjective`,
    `Papers.arxiv_2404_04203.IsGCCSpace.range`, `Papers.arxiv_2404_04203.IsGCCSpace.image`.
  - Part 3 (line 216): `Papers.arxiv_2404_04203.isGCCSpace_of_isClopen`.
  - Part 4 (line 218): `Papers.arxiv_2404_04203.isGCCSpace_of_dense`.
  - Part 5 (line 220): `Papers.arxiv_2404_04203.isGCCSpace_of_finite_iUnion`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_union`.
  - Part 6 (line 222): `Papers.arxiv_2404_04203.isGCCSpace_of_coarser`,
    `Papers.arxiv_2404_04203.isGCCSpace_of_le`.
- CLP-compact spaces (`main.tex` lines 225--226; Sterpāns--Šostak 2000):
  `Papers.arxiv_2404_04203.IsCLPCompactSpace`,
  `Papers.arxiv_2404_04203.instIsGCCSpaceOfIsCLPCompactSpace`,
  `Papers.arxiv_2404_04203.isCLPCompactSpace_of_secondCountableTopology`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04203

open Filter Function Set TopologicalSpace Topology

universe u v

/-! ### Definition of GCC spaces and basic API -/

section Basic

/-- A topological space `X` is a generalized compact and connected (GCC) space if `X` cannot be
represented as a union of infinitely many pairwise disjoint nonempty open subsets. -/
class IsGCCSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- A GCC space has no infinite pairwise disjoint family of nonempty open subsets covering it. -/
  not_infinite_disjoint_open_union :
    ¬ ∃ U : Set (Set X),
      U.Infinite ∧ (∀ u ∈ U, IsOpen u ∧ u.Nonempty) ∧ U.PairwiseDisjoint id ∧ ⋃₀ U = Set.univ

/-- Unfolding equivalence for `Papers.arxiv_2404_04203.IsGCCSpace`. -/
theorem isGCCSpace_iff {X : Type*} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ¬ ∃ U : Set (Set X),
        U.Infinite ∧ (∀ u ∈ U, IsOpen u ∧ u.Nonempty) ∧ U.PairwiseDisjoint id ∧
          ⋃₀ U = Set.univ :=
  ⟨fun h ↦ h.not_infinite_disjoint_open_union, fun h ↦ ⟨h⟩⟩

/-- Every empty topological space is vacuously a GCC space. -/
instance instIsGCCSpaceOfIsEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    IsGCCSpace X where
  not_infinite_disjoint_open_union := by
    rintro ⟨U, hUinf, hU, -, -⟩
    obtain ⟨u, hu⟩ := hUinf.nonempty
    obtain ⟨x, -⟩ := (hU u hu).2
    exact isEmptyElim x

/-- A topological space `X` is a GCC space if and only if `X` admits no sequence of pairwise
disjoint nonempty open subsets covering `X`. -/
theorem isGCCSpace_iff_not_exists_nat_disjoint_open_cover {X : Type*} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ¬ ∃ U : ℕ → Set X,
        (∀ n, IsOpen (U n) ∧ (U n).Nonempty) ∧ Pairwise (Disjoint on U) ∧ ⋃ n, U n = Set.univ := by
  rw [isGCCSpace_iff]
  constructor
  · intro h ⟨U, hU, hdisj, hcov⟩
    have hinj : Injective U := by
      intro m n hmn
      by_contra hne
      have hd : Disjoint (U m) (U n) := hdisj hne
      rw [hmn] at hd
      exact (hU n).2.ne_empty (disjoint_self.mp hd)
    refine h ⟨Set.range U, Set.infinite_range_of_injective hinj, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hU n
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      exact hdisj fun hmn ↦ hne (congrArg U hmn)
    · rwa [sUnion_range]
  · intro h ⟨U, hUinf, hU, hdisj, hcov⟩
    classical
    let e : ℕ ↪ ↥U := hUinf.natEmbedding
    let S : ℕ → Set (Set X)
      | 0 => {u ∈ U | ∀ k, u ≠ (e (k + 1)).1}
      | n + 1 => {(e (n + 1)).1}
    have hSU : ∀ n, S n ⊆ U := by
      rintro (_ | n) u hu
      · exact hu.1
      · rw [mem_singleton_iff] at hu
        exact hu ▸ (e (n + 1)).2
    have hSdisj : Pairwise (Disjoint on S) := by
      intro m n hmn
      refine disjoint_left.mpr fun u hum hun ↦ ?_
      cases m with
      | zero =>
        cases n with
        | zero => exact hmn rfl
        | succ n =>
          rw [mem_singleton_iff] at hun
          exact hum.2 n hun
      | succ m =>
        rw [mem_singleton_iff] at hum
        cases n with
        | zero => exact hun.2 m hum
        | succ n =>
          rw [mem_singleton_iff] at hun
          exact hmn (e.injective (Subtype.ext (hum.symm.trans hun)))
    let V : ℕ → Set X := fun n ↦ ⋃₀ S n
    refine h ⟨V, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · exact isOpen_sUnion fun u hu ↦ (hU u (hSU n hu)).1
    · cases n with
      | zero =>
        have he0 : (e 0).1 ∈ S 0 := by
          refine ⟨(e 0).2, fun k hk ↦ ?_⟩
          have heq : (0 : ℕ) = k + 1 := e.injective (Subtype.ext hk)
          omega
        obtain ⟨x, hx⟩ := (hU (e 0).1 (e 0).2).2
        exact ⟨x, mem_sUnion_of_mem hx he0⟩
      | succ n =>
        obtain ⟨x, hx⟩ := (hU (e (n + 1)).1 (e (n + 1)).2).2
        exact ⟨x, mem_sUnion_of_mem hx (mem_singleton _)⟩
    · intro m n hmn
      refine disjoint_sUnion_left.mpr fun u hu ↦ disjoint_sUnion_right.mpr fun v hv ↦ ?_
      have huv : u ≠ v := fun heq ↦ disjoint_left.mp (hSdisj hmn) hu (heq ▸ hv)
      exact hdisj (hSU m hu) (hSU n hv) huv
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      have hxU : x ∈ ⋃₀ U := hcov ▸ mem_univ x
      obtain ⟨u, huU, hxu⟩ := mem_sUnion.mp hxU
      by_cases hex : ∃ k, u = (e (k + 1)).1
      · obtain ⟨k, rfl⟩ := hex
        exact mem_iUnion.mpr ⟨k + 1, mem_sUnion_of_mem hxu (mem_singleton _)⟩
      · push Not at hex
        exact mem_iUnion.mpr ⟨0, mem_sUnion_of_mem hxu ⟨huU, hex⟩⟩

end Basic

/-! ### Topological direct sums of subspaces -/

section DirectSum

/-- A family `S : ι → Set X` of subsets exhibits `X` as the topological direct sum of the subspaces
`S i` if the sets `S i` are pairwise disjoint, cover `X`, and the canonical map from the
topological coproduct `Σ i, ↥(S i)` to `X` is a homeomorphism. -/
def IsTopologicalDirectSum {X : Type*} [TopologicalSpace X] {ι : Type*} (S : ι → Set X) : Prop :=
  Pairwise (Disjoint on S) ∧ (⋃ i, S i = Set.univ) ∧
    IsHomeomorph (fun p : Σ i, ↥(S i) ↦ (p.2 : X))

/-- Definitional unfolding of `Papers.arxiv_2404_04203.IsTopologicalDirectSum`. -/
theorem isTopologicalDirectSum_def {X : Type*} [TopologicalSpace X] {ι : Type*} (S : ι → Set X) :
    IsTopologicalDirectSum S =
      (Pairwise (Disjoint on S) ∧ (⋃ i, S i = Set.univ) ∧
        IsHomeomorph (fun p : Σ i, ↥(S i) ↦ (p.2 : X))) := by
  rfl

/-- A family `S : ι → Set X` exhibits `X` as the topological direct sum of the subspaces `S i` if
and only if `S` is a pairwise disjoint open cover of `X`. -/
@[simp, grind =]
theorem isTopologicalDirectSum_iff_isOpen {X : Type*} [TopologicalSpace X] {ι : Type*}
    {S : ι → Set X} :
    IsTopologicalDirectSum S ↔
      Pairwise (Disjoint on S) ∧ (⋃ i, S i = Set.univ) ∧ ∀ i, IsOpen (S i) := by
  rw [isTopologicalDirectSum_def]
  refine and_congr_right fun hdisj ↦ and_congr_right fun hcov ↦ ?_
  let φ : (Σ i, ↥(S i)) → X := fun p ↦ (p.2 : X)
  constructor
  · intro hφ i
    have hrange : φ '' Set.range (@Sigma.mk ι (fun j ↦ ↥(S j)) i) = S i := by
      ext x
      simp [φ]
    rw [← hrange]
    exact hφ.isOpenMap _ IsOpenEmbedding.sigmaMk.isOpen_range
  · intro hopen
    refine ⟨continuous_sigma fun _ ↦ continuous_subtype_val, ?_, ?_, ?_⟩
    · intro U hU
      have hUeq : φ '' U = ⋃ i, Subtype.val '' (@Sigma.mk ι (fun j ↦ ↥(S j)) i ⁻¹' U) := by
        ext x
        simp [φ, Sigma.exists]
      rw [hUeq]
      exact isOpen_iUnion fun i ↦ (hopen i).isOpenMap_subtype_val _ (isOpen_sigma_iff.mp hU i)
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ hxy
      dsimp [φ] at hxy
      subst hxy
      by_cases hij : i = j
      · subst hij
        rfl
      · exact False.elim (disjoint_left.mp (hdisj hij) hx hy)
    · intro x
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      exact ⟨⟨i, ⟨x, hxi⟩⟩, rfl⟩

end DirectSum

/-! ### Characterizations of GCC spaces -/

section Characterizations

/-- Every pairwise disjoint open cover of a GCC space admits a finite subcover. -/
theorem IsGCCSpace.exists_finset_of_disjoint_open_cover {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {ι : Type*} {U : ι → Set X} (hopen : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ := by
  let A : Set ι := {i | (U i).Nonempty}
  have hAfin : A.Finite := by
    by_contra hAinf
    have hAinf' : A.Infinite := hAinf
    let e : ℕ ↪ ↥A := hAinf'.natEmbedding
    have hinj : Injective (fun n : ℕ ↦ U (e n).1) := by
      intro m n hmn
      by_contra hne
      have he_ne : (e m).1 ≠ (e n).1 := fun hval ↦ hne (e.injective (Subtype.ext hval))
      dsimp only at hmn
      have hd : Disjoint (U (e m).1) (U (e n).1) := hdisj he_ne
      rw [hmn] at hd
      exact (e n).2.ne_empty (disjoint_self.mp hd)
    have hUA_inf : (U '' A).Infinite :=
      (Set.infinite_range_of_injective hinj).mono <| by
        rintro _ ⟨n, rfl⟩
        exact ⟨(e n).1, (e n).2, rfl⟩
    refine IsGCCSpace.not_infinite_disjoint_open_union ⟨U '' A, hUA_inf, ?_, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨hopen i, hi⟩
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne
      exact hdisj fun hij ↦ hne (congrArg U hij)
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      exact mem_sUnion.mpr ⟨U i, ⟨i, ⟨x, hxi⟩, rfl⟩, hxi⟩
  refine ⟨hAfin.toFinset, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
  exact mem_biUnion (hAfin.mem_toFinset.mpr ⟨x, hxi⟩) hxi

/-- A topological space `X : Type u` is a GCC space if and only if every `Type u`-indexed pairwise
disjoint open cover of `X` has a finite subcover. -/
theorem isGCCSpace_iff_forall_disjoint_open_cover {X : Type u} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ∀ (ι : Type u) (U : ι → Set X),
        (∀ i, IsOpen (U i)) → Pairwise (Disjoint on U) → ⋃ i, U i = Set.univ →
          ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ := by
  constructor
  · intro _ ι U hopen hdisj hcov
    exact IsGCCSpace.exists_finset_of_disjoint_open_cover hopen hdisj hcov
  · intro h
    rw [isGCCSpace_iff_not_exists_nat_disjoint_open_cover]
    rintro ⟨U, hU, hdisj, hcov⟩
    have hcov_u : ⋃ k : ULift.{u} ℕ, U k.down = Set.univ := by
      refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨ULift.up n, hxn⟩
    obtain ⟨t, ht⟩ := h (ULift.{u} ℕ) (fun k ↦ U k.down) (fun k ↦ (hU k.down).1)
      (fun i j hij ↦ hdisj fun hdown ↦ hij (ULift.ext_iff.mpr hdown)) hcov_u
    classical
    let s : Finset ℕ := t.image ULift.down
    let N : ℕ := s.sup id + 1
    obtain ⟨x, hxN⟩ := (hU N).2
    have hxU : x ∈ ⋃ i ∈ t, U i.down := ht ▸ mem_univ x
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp hxU
    have hi_le : i.down ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hit)
    have hne : N ≠ i.down := by omega
    exact disjoint_left.mp (hdisj hne) hxN hxi

/-- A topological space `X` is a GCC space if and only if every `ℕ`-indexed pairwise disjoint open
cover of `X` has a finite subcover. -/
theorem isGCCSpace_iff_nat_disjoint_open_cover {X : Type*} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ∀ U : ℕ → Set X,
        (∀ n, IsOpen (U n)) → Pairwise (Disjoint on U) → ⋃ n, U n = Set.univ →
          ∃ t : Finset ℕ, ⋃ n ∈ t, U n = Set.univ := by
  constructor
  · intro _ U hopen hdisj hcov
    exact IsGCCSpace.exists_finset_of_disjoint_open_cover hopen hdisj hcov
  · intro h
    rw [isGCCSpace_iff_not_exists_nat_disjoint_open_cover]
    rintro ⟨U, hU, hdisj, hcov⟩
    obtain ⟨t, ht⟩ := h U (fun n ↦ (hU n).1) hdisj hcov
    let N : ℕ := t.sup id + 1
    obtain ⟨x, hxN⟩ := (hU N).2
    obtain ⟨n, hnt, hxn⟩ := mem_iUnion₂.mp (ht ▸ mem_univ x)
    have hn_le : n ≤ t.sup id := Finset.le_sup (f := id) hnt
    have hne : N ≠ n := by omega
    exact disjoint_left.mp (hdisj hne) hxN hxn

private lemma exists_finset_clopen_cover_of_disjoint_open_cover {X : Type*} [TopologicalSpace X]
    (hdisj_cov : ∀ V : ℕ → Set X, (∀ n, IsOpen (V n)) → Pairwise (Disjoint on V) →
      ⋃ n, V n = Set.univ → ∃ t : Finset ℕ, ⋃ n ∈ t, V n = Set.univ)
    {U : ℕ → Set X} (hU : ∀ n, IsClopen (U n)) (hcov : ⋃ n, U n = Set.univ) :
    ∃ t : Finset ℕ, ⋃ n ∈ t, U n = Set.univ := by
  let V : ℕ → Set X := fun n ↦ U n \ ⋃ k ∈ Finset.range n, U k
  have hVclopen : ∀ n, IsClopen (V n) := fun n ↦
    (hU n).diff (isClopen_biUnion_finset fun k _ ↦ hU k)
  have hVdisj : Pairwise (Disjoint on V) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact disjoint_left.mpr fun x hxm hxn ↦ hxn.2 (mem_biUnion (Finset.mem_range.mpr hlt) hxm.1)
    · exact disjoint_left.mpr fun x hxm hxn ↦ hxm.2 (mem_biUnion (Finset.mem_range.mpr hgt) hxn.1)
  have hVcov : ⋃ n, V n = Set.univ := by
    classical
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    have hex : ∃ n, x ∈ U n := mem_iUnion.mp (hcov ▸ mem_univ x)
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Finset.mem_range, mem_iUnion, exists_prop, not_exists, not_and]
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨t, ht⟩ := hdisj_cov V (fun n ↦ (hVclopen n).isOpen) hVdisj hVcov
  refine ⟨t, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨n, hnt, hxn⟩ := mem_iUnion₂.mp (ht ▸ mem_univ x)
  exact mem_biUnion hnt hxn.1

/-- Every `ℕ`-indexed clopen cover of a GCC space admits a finite subcover. -/
theorem IsGCCSpace.exists_finset_of_nat_clopen_cover {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {U : ℕ → Set X} (hU : ∀ n, IsClopen (U n)) (hcov : ⋃ n, U n = Set.univ) :
    ∃ t : Finset ℕ, ⋃ n ∈ t, U n = Set.univ :=
  exists_finset_clopen_cover_of_disjoint_open_cover
    (fun _ hopen hdisj hc ↦ IsGCCSpace.exists_finset_of_disjoint_open_cover hopen hdisj hc)
    hU hcov

/-- Every countable clopen cover of a GCC space admits a finite subcover. -/
theorem IsGCCSpace.exists_finset_of_countable_clopen_cover {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {ι : Type*} [Countable ι] {U : ι → Set X} (hU : ∀ i, IsClopen (U i))
    (hcov : ⋃ i, U i = Set.univ) :
    ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨∅, ?_⟩
    rw [iUnion_of_empty] at hcov
    simpa using hcov
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have hcov' : ⋃ n, U (g n) = Set.univ := by rwa [hg.iUnion_comp]
    obtain ⟨s, hs⟩ := IsGCCSpace.exists_finset_of_nat_clopen_cover (fun n ↦ hU (g n)) hcov'
    classical
    refine ⟨s.image g, ?_⟩
    simpa [Finset.set_biUnion_finset_image] using hs

private lemma nonempty_iInter_of_countable_clopen_cover {X : Type*} [TopologicalSpace X]
    (hclopen_cov : ∀ U : ℕ → Set X, (∀ n, IsClopen (U n)) → ⋃ n, U n = Set.univ →
      ∃ t : Finset ℕ, ⋃ n ∈ t, U n = Set.univ)
    {F : ℕ → Set X} (hanti : Antitone F) (hF : ∀ n, IsClopen (F n) ∧ (F n).Nonempty) :
    (⋂ n, F n).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hcov : ⋃ n, (F n)ᶜ = Set.univ := by
    rw [← compl_iInter, hne, compl_empty]
  obtain ⟨t, ht⟩ := hclopen_cov (fun n ↦ (F n)ᶜ) (fun n ↦ (hF n).1.compl) hcov
  let N : ℕ := t.sup id
  have hsub : ⋃ n ∈ t, (F n)ᶜ ⊆ (F N)ᶜ :=
    iUnion₂_subset fun n hn ↦ compl_subset_compl.mpr (hanti (Finset.le_sup (f := id) hn))
  obtain ⟨x, hx⟩ := (hF N).2
  exact hsub (ht ▸ mem_univ x) hx

private lemma not_surjective_nat_of_antitone_isClopen {X : Type*} [TopologicalSpace X]
    (hanti_inter : ∀ F : ℕ → Set X, Antitone F → (∀ n, IsClopen (F n) ∧ (F n).Nonempty) →
      (⋂ n, F n).Nonempty)
    {f : X → ℕ} (hf : Continuous f) (hsurj : Surjective f) : False := by
  let F : ℕ → Set X := fun n ↦ f ⁻¹' Set.Ici n
  have hanti : Antitone F := fun _ _ hmn ↦ preimage_mono (Ici_subset_Ici.mpr hmn)
  have hF : ∀ n, IsClopen (F n) ∧ (F n).Nonempty := by
    intro n
    refine ⟨(isClopen_discrete (Set.Ici n)).preimage hf, ?_⟩
    obtain ⟨x, hx⟩ := hsurj n
    exact ⟨x, show f x ∈ Set.Ici n from hx ▸ mem_Ici.mpr le_rfl⟩
  obtain ⟨x, hx⟩ := hanti_inter F hanti hF
  have hle : f x + 1 ≤ f x := mem_Ici.mp (mem_iInter.mp hx (f x + 1))
  omega

/-- Every antitone sequence of nonempty clopen subsets of a GCC space has nonempty intersection. -/
theorem IsGCCSpace.nonempty_iInter_of_antitone_isClopen {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {F : ℕ → Set X} (hanti : Antitone F)
    (hF : ∀ n, IsClopen (F n) ∧ (F n).Nonempty) :
    (⋂ n, F n).Nonempty :=
  nonempty_iInter_of_countable_clopen_cover
    (fun _ hU hc ↦ IsGCCSpace.exists_finset_of_nat_clopen_cover hU hc) hanti hF

/-- A GCC space admits no continuous surjection onto `ℕ` (equipped with the discrete topology). -/
theorem IsGCCSpace.not_surjective_nat {X : Type*} [TopologicalSpace X] [IsGCCSpace X]
    {f : X → ℕ} (hf : Continuous f) : ¬ Surjective f :=
  not_surjective_nat_of_antitone_isClopen
    (fun _ hanti hF ↦ IsGCCSpace.nonempty_iInter_of_antitone_isClopen hanti hF) hf

/-- A topological space `X` is a GCC space if and only if there is no continuous surjection from
`X` onto `ℕ`. -/
theorem isGCCSpace_iff_not_exists_continuous_surjective_nat {X : Type*} [TopologicalSpace X] :
    IsGCCSpace X ↔ ¬ ∃ f : X → ℕ, Continuous f ∧ Surjective f := by
  constructor
  · rintro _ ⟨f, hf, hsurj⟩
    exact IsGCCSpace.not_surjective_nat hf hsurj
  · intro h
    rw [isGCCSpace_iff_not_exists_nat_disjoint_open_cover]
    rintro ⟨U, hU, hdisj, hcov⟩
    have hex : ∀ x : X, ∃ n, x ∈ U n := fun x ↦ mem_iUnion.mp (hcov ▸ mem_univ x)
    let f : X → ℕ := fun x ↦ Classical.choose (hex x)
    have hf_mem : ∀ x, x ∈ U (f x) := fun x ↦ Classical.choose_spec (hex x)
    have hf_pre : ∀ n, f ⁻¹' {n} = U n := by
      intro n
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun hxn ↦ hxn ▸ hf_mem x, fun hxn ↦ ?_⟩
      by_contra hne
      exact disjoint_left.mp (hdisj hne) (hf_mem x) hxn
    have hf_cont : Continuous f :=
      continuous_discrete_rng.mpr fun n ↦ (hf_pre n).symm ▸ (hU n).1
    have hf_surj : Surjective f := by
      intro n
      obtain ⟨x, hxn⟩ := (hU n).2
      have hfx : x ∈ f ⁻¹' {n} := (hf_pre n).symm ▸ hxn
      exact ⟨x, hfx⟩
    exact h ⟨f, hf_cont, hf_surj⟩

/-- A topological space `X` is a GCC space if and only if every `ℕ`-indexed clopen cover of `X`
has a finite subcover. -/
theorem isGCCSpace_iff_countable_clopen_cover {X : Type*} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsClopen (U n)) → ⋃ n, U n = Set.univ →
        ∃ t : Finset ℕ, ⋃ n ∈ t, U n = Set.univ := by
  refine ⟨fun _ U hU hcov ↦ IsGCCSpace.exists_finset_of_nat_clopen_cover hU hcov, fun h ↦ ?_⟩
  rw [isGCCSpace_iff_not_exists_continuous_surjective_nat]
  rintro ⟨f, hf, hsurj⟩
  exact not_surjective_nat_of_antitone_isClopen
    (fun _ ↦ nonempty_iInter_of_countable_clopen_cover h) hf hsurj

/-- A topological space `X` is a GCC space if and only if every antitone sequence of nonempty
clopen subsets of `X` has nonempty intersection. -/
theorem isGCCSpace_iff_antitone_isClopen_iInter_nonempty {X : Type*} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ∀ F : ℕ → Set X, Antitone F → (∀ n, IsClopen (F n) ∧ (F n).Nonempty) →
        (⋂ n, F n).Nonempty := by
  refine ⟨fun _ F hanti hF ↦ IsGCCSpace.nonempty_iInter_of_antitone_isClopen hanti hF, fun h ↦ ?_⟩
  rw [isGCCSpace_iff_not_exists_continuous_surjective_nat]
  rintro ⟨f, hf, hsurj⟩
  exact not_surjective_nat_of_antitone_isClopen h hf hsurj

private lemma not_homeomorph_sigma_of_not_surjective_nat {X : Type u} [TopologicalSpace X]
    (hno_nat : ¬ ∃ f : X → ℕ, Continuous f ∧ Surjective f) :
    ¬ ∃ (ι : Type u) (_ : Infinite ι) (Y : ι → Type u) (_ : ∀ i, TopologicalSpace (Y i))
        (_ : ∀ i, Nonempty (Y i)), Nonempty ((Σ i, Y i) ≃ₜ X) := by
  rintro ⟨ι, hι, Y, hYtop, hYne, ⟨e⟩⟩
  classical
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let g : ι → ℕ := invFun emb
  have hg : LeftInverse g emb := leftInverse_invFun emb.injective
  let F : (Σ i, Y i) → ℕ := fun p ↦ g p.1
  have hF_cont : Continuous F :=
    continuous_sigma fun i ↦ @continuous_const (Y i) ℕ (hYtop i) inferInstance (g i)
  have hF_surj : Surjective F := by
    intro n
    obtain ⟨y⟩ := hYne (emb n)
    exact ⟨⟨emb n, y⟩, hg n⟩
  exact hno_nat ⟨F ∘ e.symm, hF_cont.comp e.symm.continuous, hF_surj.comp e.symm.surjective⟩

/-- A topological space `X : Type u` is a GCC space if and only if `X` is not the topological
direct sum of an infinite `Type u`-indexed family of nonempty subspaces. -/
theorem isGCCSpace_iff_not_isTopologicalDirectSum {X : Type u} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ¬ ∃ (ι : Type u) (_ : Infinite ι) (S : ι → Set X),
        (∀ i, (S i).Nonempty) ∧ IsTopologicalDirectSum S := by
  constructor
  · intro _ ⟨ι, hι, S, hSne, hsum⟩
    have hno_nat := isGCCSpace_iff_not_exists_continuous_surjective_nat.mp ‹IsGCCSpace X›
    refine not_homeomorph_sigma_of_not_surjective_nat hno_nat
      ⟨ι, hι, fun i ↦ ↥(S i), inferInstance, fun i ↦ (hSne i).to_subtype,
        ⟨hsum.2.2.homeomorph _⟩⟩
  · intro h
    rw [isGCCSpace_iff]
    rintro ⟨U, hUinf, hU, hdisj, hcov⟩
    refine h ⟨↥U, hUinf.to_subtype, Subtype.val, fun u ↦ (hU u.1 u.2).2, ?_⟩
    rw [isTopologicalDirectSum_iff_isOpen]
    refine ⟨?_, sUnion_eq_iUnion.symm.trans hcov, fun u ↦ (hU u.1 u.2).1⟩
    intro u v huv
    exact hdisj u.2 v.2 (Subtype.coe_ne_coe.mpr huv)

/-- A topological space `X : Type u` is a GCC space if and only if `X` is not homeomorphic to an
infinite `Type u`-indexed topological coproduct of nonempty spaces. -/
theorem isGCCSpace_iff_not_homeomorph_sigma {X : Type u} [TopologicalSpace X] :
    IsGCCSpace X ↔
      ¬ ∃ (ι : Type u) (_ : Infinite ι) (Y : ι → Type u) (_ : ∀ i, TopologicalSpace (Y i))
          (_ : ∀ i, Nonempty (Y i)), Nonempty ((Σ i, Y i) ≃ₜ X) := by
  constructor
  · intro _
    exact not_homeomorph_sigma_of_not_surjective_nat
      (isGCCSpace_iff_not_exists_continuous_surjective_nat.mp ‹IsGCCSpace X›)
  · intro h
    rw [isGCCSpace_iff_not_isTopologicalDirectSum]
    rintro ⟨ι, hι, S, hSne, hsum⟩
    exact h ⟨ι, hι, fun i ↦ ↥(S i), inferInstance, fun i ↦ (hSne i).to_subtype,
      ⟨hsum.2.2.homeomorph _⟩⟩

/-- Six-way characterization of GCC spaces: for a topological space `X : Type u`, the following are
equivalent:
1. `X` is a GCC space;
2. every disjoint open cover of `X` has a finite subcover;
3. every countable clopen cover of `X` has a finite subcover;
4. every antitone sequence of nonempty clopen subsets of `X` has nonempty intersection;
5. there is no continuous surjection from `X` onto `ℕ`;
6. `X` is not a topological direct sum of infinitely many nonempty subspaces. -/
theorem isGCCSpace_tfae (X : Type u) [TopologicalSpace X] :
    List.TFAE [
      IsGCCSpace X,
      ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → Pairwise (Disjoint on U) →
        ⋃ i, U i = Set.univ → ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ,
      ∀ U : ℕ → Set X, (∀ n, IsClopen (U n)) → ⋃ n, U n = Set.univ →
        ∃ t : Finset ℕ, ⋃ n ∈ t, U n = Set.univ,
      ∀ F : ℕ → Set X, Antitone F → (∀ n, IsClopen (F n) ∧ (F n).Nonempty) →
        (⋂ n, F n).Nonempty,
      ¬ ∃ f : X → ℕ, Continuous f ∧ Surjective f,
      ¬ ∃ (ι : Type u) (_ : Infinite ι) (S : ι → Set X),
        (∀ i, (S i).Nonempty) ∧ IsTopologicalDirectSum S] := by
  tfae_have 1 ↔ 2 := isGCCSpace_iff_forall_disjoint_open_cover
  tfae_have 1 ↔ 3 := isGCCSpace_iff_countable_clopen_cover
  tfae_have 1 ↔ 4 := isGCCSpace_iff_antitone_isClopen_iInter_nonempty
  tfae_have 1 ↔ 5 := isGCCSpace_iff_not_exists_continuous_surjective_nat
  tfae_have 1 ↔ 6 := isGCCSpace_iff_not_isTopologicalDirectSum
  tfae_finish

end Characterizations

/-! ### Permanence properties and subclasses -/

section Permanence

/-- Every countably compact space is a GCC space. -/
instance (priority := 100) instIsGCCSpaceOfCountablyCompactSpace {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] : IsGCCSpace X := by
  rw [isGCCSpace_iff_countable_clopen_cover]
  intro U hU hcov
  obtain ⟨t, ht⟩ := CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover
    (fun n ↦ (hU n).isOpen) hcov.symm.subset
  exact ⟨t, top_unique ht⟩

/-- Every compact space is a GCC space. -/
theorem isGCCSpace_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsGCCSpace X :=
  inferInstance

/-- Every preconnected space is a GCC space. -/
instance (priority := 100) instIsGCCSpaceOfPreconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] : IsGCCSpace X := by
  rw [isGCCSpace_iff_antitone_isClopen_iInter_nonempty]
  intro F _ hF
  have hFuniv : ∀ n, F n = Set.univ := fun n ↦
    (isClopen_iff.mp (hF n).1).resolve_left (hF n).2.ne_empty
  obtain ⟨x, -⟩ := (hF 0).2
  exact ⟨x, mem_iInter.mpr fun n ↦ (hFuniv n).symm ▸ mem_univ x⟩

/-- Every connected space is a GCC space. -/
theorem isGCCSpace_of_connectedSpace {X : Type*} [TopologicalSpace X] [ConnectedSpace X] :
    IsGCCSpace X :=
  inferInstance

/-- A continuous surjective image of a GCC space is a GCC space. -/
theorem IsGCCSpace.of_continuous_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsGCCSpace X] {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    IsGCCSpace Y := by
  rw [isGCCSpace_iff_not_exists_continuous_surjective_nat]
  rintro ⟨g, hg, hgs⟩
  exact IsGCCSpace.not_surjective_nat (hg.comp hf) (hgs.comp hsurj)

/-- Homeomorphisms preserve and reflect `Papers.arxiv_2404_04203.IsGCCSpace`. -/
theorem homeomorph_isGCCSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsGCCSpace X ↔ IsGCCSpace Y :=
  ⟨fun _ ↦ IsGCCSpace.of_continuous_surjective e.continuous e.surjective,
    fun _ ↦ IsGCCSpace.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- The range of a continuous map out of a GCC space is a GCC space. -/
theorem IsGCCSpace.range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [IsGCCSpace X]
    {f : X → Y} (hf : Continuous f) : IsGCCSpace ↥(Set.range f) :=
  IsGCCSpace.of_continuous_surjective hf.rangeFactorization fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

/-- The image of a GCC subspace under a map continuous on it is a GCC space. -/
theorem IsGCCSpace.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}
    [IsGCCSpace ↥s] {f : X → Y} (hf : ContinuousOn f s) : IsGCCSpace ↥(f '' s) :=
  IsGCCSpace.of_continuous_surjective (hf.mapsToRestrict (mapsTo_image f s))
    fun ⟨_, x, hxs, rfl⟩ ↦ ⟨⟨x, hxs⟩, rfl⟩

/-- Every clopen subspace of a GCC space is a GCC space. -/
theorem isGCCSpace_of_isClopen {X : Type*} [TopologicalSpace X] [IsGCCSpace X] {s : Set X}
    (hs : IsClopen s) : IsGCCSpace ↥s := by
  rw [isGCCSpace_iff_not_exists_continuous_surjective_nat]
  rintro ⟨g, hg, hgs⟩
  classical
  let G : X → ℕ := fun x ↦ if hx : x ∈ s then g ⟨x, hx⟩ else 0
  have hG_cont : Continuous G := by
    refine continuous_discrete_rng.mpr fun n ↦ ?_
    have hsub : IsOpen (Subtype.val '' (g ⁻¹' {n})) :=
      hs.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {n}).preimage hg)
    by_cases hn : n = 0
    · subst hn
      have heq : G ⁻¹' {0} = Subtype.val '' (g ⁻¹' {0}) ∪ sᶜ := by
        ext x
        by_cases hx : x ∈ s <;> simp [G, hx]
      rw [heq]
      exact hsub.union hs.isClosed.isOpen_compl
    · have heq : G ⁻¹' {n} = Subtype.val '' (g ⁻¹' {n}) := by
        ext x
        by_cases hx : x ∈ s <;> simp [G, hx, Ne.symm hn]
      rwa [heq]
  have hG_surj : Surjective G := by
    intro n
    obtain ⟨⟨x, hx⟩, rfl⟩ := hgs n
    exact ⟨x, by simp [G, hx]⟩
  exact IsGCCSpace.not_surjective_nat hG_cont hG_surj

/-- A topological space with a dense GCC subspace is itself a GCC space. -/
theorem isGCCSpace_of_dense {X : Type*} [TopologicalSpace X] {s : Set X} (hd : Dense s)
    [IsGCCSpace ↥s] : IsGCCSpace X := by
  rw [isGCCSpace_iff_not_exists_continuous_surjective_nat]
  rintro ⟨f, hf, hfs⟩
  have hcont : Continuous (fun x : ↥s ↦ f x.1) := hf.comp continuous_subtype_val
  have hsurj : Surjective (fun x : ↥s ↦ f x.1) := by
    intro n
    obtain ⟨x, hx⟩ := hd.inter_open_nonempty (f ⁻¹' {n}) ((isOpen_discrete {n}).preimage hf) (hfs n)
    exact ⟨⟨x, hx.2⟩, hx.1⟩
  exact IsGCCSpace.not_surjective_nat hcont hsurj

/-- A topological space covered by finitely many GCC subspaces is a GCC space. -/
theorem isGCCSpace_of_finite_iUnion {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {S : ι → Set X} (hS : ∀ i, IsGCCSpace ↥(S i)) (hcov : ⋃ i, S i = Set.univ) :
    IsGCCSpace X := by
  cases nonempty_fintype ι
  rw [isGCCSpace_iff_countable_clopen_cover]
  intro U hU hUcov
  have hex : ∀ i, ∃ t : Finset ℕ, S i ⊆ ⋃ n ∈ t, U n := by
    intro i
    have hcov_i : ⋃ n, (Subtype.val : ↥(S i) → X) ⁻¹' U n = Set.univ := by
      rw [← preimage_iUnion, hUcov, preimage_univ]
    obtain ⟨t, ht⟩ := @IsGCCSpace.exists_finset_of_nat_clopen_cover ↥(S i) _ (hS i) _
      (fun n ↦ (hU n).preimage continuous_subtype_val) hcov_i
    refine ⟨t, fun x hxi ↦ ?_⟩
    have hx_mem : (⟨x, hxi⟩ : ↥(S i)) ∈ ⋃ n ∈ t, (Subtype.val : ↥(S i) → X) ⁻¹' U n :=
      ht ▸ mem_univ _
    simpa using hx_mem
  choose t ht using hex
  classical
  refine ⟨Finset.univ.biUnion t, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
  obtain ⟨n, hnt, hxn⟩ := mem_iUnion₂.mp (ht i hxi)
  exact mem_biUnion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hnt⟩) hxn

/-- A topological space that is the union of two GCC subspaces is a GCC space. -/
theorem isGCCSpace_of_union {X : Type*} [TopologicalSpace X] {s t : Set X} [IsGCCSpace ↥s]
    [IsGCCSpace ↥t] (hcov : s ∪ t = Set.univ) : IsGCCSpace X := by
  refine isGCCSpace_of_finite_iUnion (ι := Bool) (S := fun b ↦ if b then s else t) (fun b ↦ ?_) ?_
  · cases b <;> dsimp <;> infer_instance
  · ext x
    simp [← hcov, or_comm]

/-- If `(X, τ)` is a GCC space and every `σ`-open subset of `X` is `τ`-open (`σ ⊆ τ` as families
of open sets), then `(X, σ)` is also a GCC space. -/
theorem isGCCSpace_of_coarser {X : Type*} {τ σ : TopologicalSpace X} (hτ : @IsGCCSpace X τ)
    (hστ : ∀ s : Set X, @IsOpen X σ s → @IsOpen X τ s) : @IsGCCSpace X σ :=
  @IsGCCSpace.of_continuous_surjective X X τ σ hτ id (continuous_def.mpr hστ) surjective_id

/-- If `(X, τ)` is a GCC space and `τ ≤ σ` in Mathlib's lattice of topologies (`σ` is coarser than
`τ`), then `(X, σ)` is also a GCC space. -/
theorem isGCCSpace_of_le {X : Type*} {τ σ : TopologicalSpace X} (hτ : @IsGCCSpace X τ)
    (h : τ ≤ σ) : @IsGCCSpace X σ :=
  isGCCSpace_of_coarser hτ fun s hs ↦ TopologicalSpace.le_def.mp h s hs

end Permanence

/-! ### CLP-compact spaces -/

section CLPCompact

/-- A topological space `X : Type u` is CLP-compact (clopen-compact) if every `Type u`-indexed
clopen cover of `X` admits a finite subcover. -/
class IsCLPCompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every clopen cover of a CLP-compact space has a finite subcover. -/
  exists_finset_of_clopen_cover :
    ∀ (ι : Type u) (U : ι → Set X),
      (∀ i, IsClopen (U i)) → ⋃ i, U i = Set.univ → ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ

/-- Unfolding equivalence for `Papers.arxiv_2404_04203.IsCLPCompactSpace`. -/
theorem isCLPCompactSpace_iff {X : Type u} [TopologicalSpace X] :
    IsCLPCompactSpace X ↔
      ∀ (ι : Type u) (U : ι → Set X),
        (∀ i, IsClopen (U i)) → ⋃ i, U i = Set.univ → ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ :=
  ⟨fun h ↦ h.exists_finset_of_clopen_cover, fun h ↦ ⟨h⟩⟩

/-- Universe-polymorphic finite subcover extraction for arbitrary clopen covers of a CLP-compact
space. -/
theorem IsCLPCompactSpace.elim_finite_subcover {X : Type u} [TopologicalSpace X]
    [IsCLPCompactSpace X] {ι : Type v} {U : ι → Set X} (hU : ∀ i, IsClopen (U i))
    (hcov : ⋃ i, U i = Set.univ) :
    ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ := by
  let S : Set (Set X) := Set.range U
  have hScov : ⋃ s : ↥S, s.1 = Set.univ := by
    rw [← sUnion_eq_iUnion, sUnion_range, hcov]
  have hSclopen : ∀ s : ↥S, IsClopen s.1 := by
    rintro ⟨_, i, rfl⟩
    exact hU i
  obtain ⟨t₀, ht₀⟩ := IsCLPCompactSpace.exists_finset_of_clopen_cover ↥S Subtype.val hSclopen hScov
  choose g hg using fun s : ↥S ↦ s.2
  classical
  refine ⟨t₀.image g, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨s, hst₀, hxs⟩ := mem_iUnion₂.mp (ht₀ ▸ mem_univ x)
  exact mem_biUnion (Finset.mem_image_of_mem g hst₀) ((hg s).symm ▸ hxs)

/-- Homeomorphisms preserve and reflect `Papers.arxiv_2404_04203.IsCLPCompactSpace`. -/
theorem homeomorph_isCLPCompactSpace_iff {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsCLPCompactSpace X ↔ IsCLPCompactSpace Y := by
  constructor
  · intro _
    refine ⟨fun ι U hU hcov ↦ ?_⟩
    have hcov' : ⋃ i, e ⁻¹' U i = Set.univ := by
      rw [← preimage_iUnion, hcov, preimage_univ]
    obtain ⟨t, ht⟩ := IsCLPCompactSpace.elim_finite_subcover
      (fun i ↦ (hU i).preimage e.continuous) hcov'
    refine ⟨t, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    have hmem : e.symm y ∈ ⋃ i ∈ t, e ⁻¹' U i := ht ▸ mem_univ _
    simpa using hmem
  · intro _
    refine ⟨fun ι U hU hcov ↦ ?_⟩
    have hcov' : ⋃ i, e.symm ⁻¹' U i = Set.univ := by
      rw [← preimage_iUnion, hcov, preimage_univ]
    obtain ⟨t, ht⟩ := IsCLPCompactSpace.elim_finite_subcover
      (fun i ↦ (hU i).preimage e.symm.continuous) hcov'
    refine ⟨t, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    have hmem : e x ∈ ⋃ i ∈ t, e.symm ⁻¹' U i := ht ▸ mem_univ _
    simpa using hmem

/-- Every CLP-compact space is a GCC space. -/
instance (priority := 100) instIsGCCSpaceOfIsCLPCompactSpace {X : Type u} [TopologicalSpace X]
    [IsCLPCompactSpace X] : IsGCCSpace X := by
  rw [isGCCSpace_iff_countable_clopen_cover]
  intro U hU hcov
  exact IsCLPCompactSpace.elim_finite_subcover hU hcov

/-- Every second-countable GCC space is CLP-compact. -/
theorem isCLPCompactSpace_of_secondCountableTopology {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [IsGCCSpace X] : IsCLPCompactSpace X where
  exists_finset_of_clopen_cover ι U hU hcov := by
    obtain ⟨T, hTc, hTU⟩ := isOpen_iUnion_countable U fun i ↦ (hU i).isOpen
    have : Countable ↥T := hTc.to_subtype
    have hTcov : ⋃ i : ↥T, U i.1 = Set.univ := by
      rw [← hcov, ← hTU]
      exact (biUnion_eq_iUnion T fun i _ ↦ U i).symm
    obtain ⟨s, hs⟩ := IsGCCSpace.exists_finset_of_countable_clopen_cover
      (fun i : ↥T ↦ hU i.1) hTcov
    refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_⟩
    simpa using hs

/-- Every compact space is CLP-compact. -/
instance (priority := 100) instIsCLPCompactSpaceOfCompactSpace {X : Type u} [TopologicalSpace X]
    [CompactSpace X] : IsCLPCompactSpace X where
  exists_finset_of_clopen_cover _ U hU hcov := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun i ↦ (hU i).isOpen) hcov.symm.subset
    exact ⟨t, top_unique ht⟩

/-- Discrete `ℕ` is not a GCC space. -/
theorem not_isGCCSpace_nat : ¬ IsGCCSpace ℕ :=
  fun _ ↦ IsGCCSpace.not_surjective_nat continuous_id surjective_id

/-- Discrete `ℕ` is not CLP-compact. -/
theorem not_isCLPCompactSpace_nat : ¬ IsCLPCompactSpace ℕ :=
  fun _ ↦ not_isGCCSpace_nat inferInstance

end CLPCompact

end Papers.arxiv_2404_04203
