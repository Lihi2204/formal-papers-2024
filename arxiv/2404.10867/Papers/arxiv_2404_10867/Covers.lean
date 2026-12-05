module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Papers.arxiv_2404_10867.Boundary

/-!
# Collections, Dynamical Covers, and Minimal Subcover Cardinality

Formalization of Section 3 of *Unifying topological entropy notions for piecewise continuous maps on
the interval* (`arXiv:2404.10867`, `main.tex:214-380`): collections without the empty set, joins,
preimage collections, dynamical covers $\mathcal{C}_f^n$, minimal subcover cardinalities
$\aleph_A(\mathcal{C})$ (reusing `Dynamics.subcoverMincard`), relative $B$-open covers, and
finiteness/openness of dynamical covers on compact (pseudo-)invariant subsets.

## Main declarations

- `Papers.arxiv_2404_10867.IsCollection`, `Papers.arxiv_2404_10867.sdiffEmpty`,
  `Papers.arxiv_2404_10867.pcPreimage`, `Papers.arxiv_2404_10867.pcJoin`,
  `Papers.arxiv_2404_10867.pcSdiff`, `Papers.arxiv_2404_10867.pcCap`,
  `Papers.arxiv_2404_10867.pcDynCover`: collections and cover operations (`main.tex:217-238`).
- `Papers.arxiv_2404_10867.IsPcCover`, `Papers.arxiv_2404_10867.IsRelOpenCover`: covers and
  relative $B$-open covers (`main.tex:217, 329`).
- `Papers.arxiv_2404_10867.IsInvariantOrPseudoInvariant.mapsTo_inter_regularPoints`,
  `Papers.arxiv_2404_10867.IsPcCover.pcDynCover_of_mapsTo`,
  `Papers.arxiv_2404_10867.IsPcCover.pcDynCover_of_isPseudoInvariant`:
  `Lemma \ref{FINITECOVERS}` (`main.tex:240-246`).
- `Papers.arxiv_2404_10867.subcoverMincard_pcJoin_le`,
  `Papers.arxiv_2404_10867.subcoverMincard_pcPreimage_le`: `Lemma \ref{NPROPERTIES}`
  (`main.tex:281-289`).
- `Papers.arxiv_2404_10867.subcoverMincard_pcCap`,
  `Papers.arxiv_2404_10867.subcoverMincard_pcDynCover_lt_top_of_mapsTo`:
  `Remark \ref{REMARK.CAP}` and `Remark \ref{LORC.NOTOPEN}` (`main.tex:314-327`).
- `Papers.arxiv_2404_10867.IsRelOpenCover.pcDynCover`: `Lemma \ref{OPENCOVER}`
  (`main.tex:335-337`).
- `Papers.arxiv_2404_10867.subcoverMincard_eq_of_pcCap_eq`,
  `Papers.arxiv_2404_10867.subcoverMincard_pcDynCover_eq_dynSetCover`,
  `Papers.arxiv_2404_10867.subcoverMincard_pcPreimage_sdiff_le`,
  `Papers.arxiv_2404_10867.subcoverMincard_pcDynCover_lt_top`: `Remark \ref{COVERS.N}`,
  `Lemma \ref{NPROPERTIES2}`, and `Remark \ref{LORC}` (`main.tex:350-379`).

## Source correspondence

- `main.tex:217-238`: collection algebra, `pcPreimage`, `pcJoin`, `pcDynCover`.
- `main.tex:240-246`: `IsPcCover.pcDynCover_of_mapsTo`,
  `IsPcCover.pcDynCover_of_isPseudoInvariant`.
- `main.tex:273-289`: `Dynamics.subcoverMincard`, refinement/subset/join/
  preimage monotonicity.
- `main.tex:314-327`: `subcoverMincard_pcCap`,
  `subcoverMincard_pcDynCover_lt_top_of_mapsTo`.
- `main.tex:329-337`: `IsRelOpenCover`, `IsRelOpenCover.pcDynCover`.
- `main.tex:350-379`:
  `subcoverMincard_eq_of_pcCap_eq`, `subcoverMincard_pcPreimage_sdiff_le`,
  `subcoverMincard_pcDynCover_lt_top`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section CollectionOperations

variable {α : Type*}

/-- A collection of subsets of `α` in the sense of `main.tex:217`: a family of subsets not
containing `∅`. -/
def IsCollection (𝒞 : Set (Set α)) : Prop :=
  ∅ ∉ 𝒞

/-- Definitional expansion of `IsCollection`. -/
theorem isCollection_def (𝒞 : Set (Set α)) : IsCollection 𝒞 = (∅ ∉ 𝒞) := by rfl

/-- Characterization of `IsCollection`. -/
@[simp, grind =]
theorem isCollection_iff {𝒞 : Set (Set α)} : IsCollection 𝒞 ↔ ∅ ∉ 𝒞 := by rfl

/-- Remove `∅` from a set of subsets so the result is an `IsCollection`. -/
def sdiffEmpty (𝒞 : Set (Set α)) : Set (Set α) :=
  𝒞 \ {∅}

/-- Definitional expansion of `sdiffEmpty`. -/
theorem sdiffEmpty_def (𝒞 : Set (Set α)) : sdiffEmpty 𝒞 = 𝒞 \ {∅} := by rfl

/-- Membership characterization for `sdiffEmpty`. -/
@[simp, grind =]
theorem mem_sdiffEmpty_iff {𝒞 : Set (Set α)} {E : Set α} :
    E ∈ sdiffEmpty 𝒞 ↔ E ∈ 𝒞 ∧ E.Nonempty := by
  simp [sdiffEmpty, Set.nonempty_iff_ne_empty]

/-- `sdiffEmpty 𝒞` is always an `IsCollection`. -/
theorem isCollection_sdiffEmpty (𝒞 : Set (Set α)) : IsCollection (sdiffEmpty 𝒞) := by
  simp [isCollection_iff, sdiffEmpty]

/-- If `∅ ∉ 𝒞`, `sdiffEmpty 𝒞 = 𝒞`. -/
theorem sdiffEmpty_eq_self {𝒞 : Set (Set α)} (h𝒞 : IsCollection 𝒞) : sdiffEmpty 𝒞 = 𝒞 := by
  ext E
  simp only [mem_sdiffEmpty_iff, and_iff_left_iff_imp]
  intro hE
  exact Set.nonempty_iff_ne_empty.mpr fun h0 ↦ h𝒞 (h0 ▸ hE)

/-- `sdiffEmpty 𝒞` refines `𝒞`. -/
theorem isCoverRefinement_sdiffEmpty (𝒞 : Set (Set α)) :
    Dynamics.IsCoverRefinement (sdiffEmpty 𝒞) 𝒞 :=
  fun _ hE ↦ ⟨_, (mem_sdiffEmpty_iff.mp hE).1, Subset.rfl⟩

/-- `sdiffEmpty` does not change `Dynamics.subcoverMincard`. -/
@[simp]
theorem subcoverMincard_sdiffEmpty (F : Set α) (𝒞 : Set (Set α)) :
    Dynamics.subcoverMincard F (sdiffEmpty 𝒞) = Dynamics.subcoverMincard F 𝒞 := by
  classical
  refine le_antisymm ?_ ((isCoverRefinement_sdiffEmpty 𝒞).subcoverMincard_le F)
  refine le_iInf fun G ↦ le_iInf fun hGC ↦ le_iInf fun hFG ↦ ?_
  let G' : Finset (Set α) := G.erase ∅
  have hG'C : (G' : Set (Set α)) ⊆ sdiffEmpty 𝒞 := by
    intro A hA
    simp only [Finset.mem_coe, Finset.mem_erase, G'] at hA
    exact mem_sdiffEmpty_iff.mpr ⟨hGC hA.2, Set.nonempty_iff_ne_empty.mpr hA.1⟩
  have hFG' : F ⊆ ⋃ A ∈ G', A := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hFG hx) with ⟨A, hAG, hxA⟩
    have hAne : A ≠ ∅ := by intro h0; subst h0; exact hxA
    exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_erase.mpr ⟨hAne, hAG⟩, hxA⟩
  exact (Dynamics.subcoverMincard_le_card hG'C hFG').trans
    (WithTop.coe_le_coe.mpr (Finset.card_erase_le))

/-- The `j`-th preimage of a collection `𝒞`, stripping `∅` (`main.tex:217`). -/
def pcPreimage (f : α → α) (j : ℕ) (𝒞 : Set (Set α)) : Set (Set α) :=
  sdiffEmpty (Dynamics.coverPreimage (f^[j]) 𝒞)

/-- Definitional expansion of `pcPreimage`. -/
theorem pcPreimage_def (f : α → α) (j : ℕ) (𝒞 : Set (Set α)) :
    pcPreimage f j 𝒞 = sdiffEmpty (Dynamics.coverPreimage (f^[j]) 𝒞) := by rfl

/-- Membership characterization for `pcPreimage`. -/
@[simp, grind =]
theorem mem_pcPreimage_iff {f : α → α} {j : ℕ} {𝒞 : Set (Set α)} {E : Set α} :
    E ∈ pcPreimage f j 𝒞 ↔ E.Nonempty ∧ ∃ C ∈ 𝒞, (f^[j]) ⁻¹' C = E := by
  simp only [pcPreimage, mem_sdiffEmpty_iff, Dynamics.mem_coverPreimage_iff]
  tauto

/-- Binary join `𝒞 ∨ 𝒟` stripping `∅` (`main.tex:221`). -/
def pcJoin (𝒞 𝒟 : Set (Set α)) : Set (Set α) :=
  sdiffEmpty (Dynamics.coverJoin 𝒞 𝒟)

/-- Definitional expansion of `pcJoin`. -/
theorem pcJoin_def (𝒞 𝒟 : Set (Set α)) :
    pcJoin 𝒞 𝒟 = sdiffEmpty (Dynamics.coverJoin 𝒞 𝒟) := by rfl

/-- Membership characterization for `pcJoin`. -/
@[simp, grind =]
theorem mem_pcJoin_iff {𝒞 𝒟 : Set (Set α)} {E : Set α} :
    E ∈ pcJoin 𝒞 𝒟 ↔ E.Nonempty ∧ ∃ C ∈ 𝒞, ∃ D ∈ 𝒟, E = C ∩ D := by
  simp only [pcJoin, mem_sdiffEmpty_iff, Dynamics.mem_coverJoin_iff]
  tauto

/-- `pcJoin 𝒞 𝒟` refines `𝒞`. -/
theorem isCoverRefinement_pcJoin_left (𝒞 𝒟 : Set (Set α)) :
    Dynamics.IsCoverRefinement (pcJoin 𝒞 𝒟) 𝒞 :=
  (isCoverRefinement_sdiffEmpty _).trans (Dynamics.isCoverRefinement_coverJoin_left 𝒞 𝒟)

/-- `pcJoin 𝒞 𝒟` refines `𝒟`. -/
theorem isCoverRefinement_pcJoin_right (𝒞 𝒟 : Set (Set α)) :
    Dynamics.IsCoverRefinement (pcJoin 𝒞 𝒟) 𝒟 :=
  (isCoverRefinement_sdiffEmpty _).trans (Dynamics.isCoverRefinement_coverJoin_right 𝒞 𝒟)

/-- Difference collection `𝒞 \ F := {C \ F | C ∈ 𝒞} \ {∅}` (`main.tex:236`). -/
def pcSdiff (𝒞 : Set (Set α)) (F : Set α) : Set (Set α) :=
  sdiffEmpty ((fun C ↦ C \ F) '' 𝒞)

/-- Definitional expansion of `pcSdiff`. -/
theorem pcSdiff_def (𝒞 : Set (Set α)) (F : Set α) :
    pcSdiff 𝒞 F = sdiffEmpty ((fun C ↦ C \ F) '' 𝒞) := by rfl

/-- Membership characterization for `pcSdiff`. -/
@[simp, grind =]
theorem mem_pcSdiff_iff {𝒞 : Set (Set α)} {F E : Set α} :
    E ∈ pcSdiff 𝒞 F ↔ E.Nonempty ∧ ∃ C ∈ 𝒞, C \ F = E := by
  simp only [pcSdiff, mem_sdiffEmpty_iff, Set.mem_image]
  tauto

/-- `pcSdiff 𝒞 F` refines `𝒞`. -/
theorem isCoverRefinement_pcSdiff (𝒞 : Set (Set α)) (F : Set α) :
    Dynamics.IsCoverRefinement (pcSdiff 𝒞 F) 𝒞 := by
  intro E hE
  rcases mem_pcSdiff_iff.mp hE with ⟨_, C, hC, rfl⟩
  exact ⟨C, hC, Set.sdiff_subset⟩

/-- Restricted collection `𝒞 ∩ A := {C ∩ A | C ∈ 𝒞} \ {∅}` (`Remark \ref{REMARK.CAP}`,
`main.tex:321`). -/
def pcCap (𝒞 : Set (Set α)) (A : Set α) : Set (Set α) :=
  sdiffEmpty ((fun C ↦ C ∩ A) '' 𝒞)

/-- Definitional expansion of `pcCap`. -/
theorem pcCap_def (𝒞 : Set (Set α)) (A : Set α) :
    pcCap 𝒞 A = sdiffEmpty ((fun C ↦ C ∩ A) '' 𝒞) := by rfl

/-- Membership characterization for `pcCap`. -/
@[simp, grind =]
theorem mem_pcCap_iff {𝒞 : Set (Set α)} {A E : Set α} :
    E ∈ pcCap 𝒞 A ↔ E.Nonempty ∧ ∃ C ∈ 𝒞, C ∩ A = E := by
  simp only [pcCap, mem_sdiffEmpty_iff, Set.mem_image]
  tauto

/-- `pcCap 𝒞 A` agrees with `pcJoin 𝒞 {A}`. -/
theorem pcCap_eq_pcJoin (𝒞 : Set (Set α)) (A : Set α) :
    pcCap 𝒞 A = pcJoin 𝒞 ({A} : Set (Set α)) := by
  ext E
  simp only [mem_pcCap_iff, mem_pcJoin_iff, Set.mem_singleton_iff, exists_eq_left]
  simp only [eq_comm]

/-- `pcCap 𝒞 A` refines `𝒞`. -/
theorem isCoverRefinement_pcCap (𝒞 : Set (Set α)) (A : Set α) :
    Dynamics.IsCoverRefinement (pcCap 𝒞 A) 𝒞 := by
  intro E hE
  rcases mem_pcCap_iff.mp hE with ⟨_, C, hC, rfl⟩
  exact ⟨C, hC, Set.inter_subset_left⟩

/-- Indexed finite join over `Fin m` stripping `∅` (`main.tex:221`). -/
def pcBigJoin (m : ℕ) (𝒞 : Fin m → Set (Set α)) : Set (Set α) :=
  sdiffEmpty {E : Set α | ∃ C : Fin m → Set α, (∀ j, C j ∈ 𝒞 j) ∧ E = ⋂ j, C j}

/-- Definitional expansion of `pcBigJoin`. -/
theorem pcBigJoin_def (m : ℕ) (𝒞 : Fin m → Set (Set α)) :
    pcBigJoin m 𝒞 =
      sdiffEmpty {E : Set α | ∃ C : Fin m → Set α, (∀ j, C j ∈ 𝒞 j) ∧ E = ⋂ j, C j} := by rfl

/-- Membership characterization for `pcBigJoin`. -/
@[simp, grind =]
theorem mem_pcBigJoin_iff {m : ℕ} {𝒞 : Fin m → Set (Set α)} {E : Set α} :
    E ∈ pcBigJoin m 𝒞 ↔ E.Nonempty ∧ ∃ C : Fin m → Set α, (∀ j, C j ∈ 𝒞 j) ∧ E = ⋂ j, C j := by
  simp only [pcBigJoin, mem_sdiffEmpty_iff, Set.mem_ofPred_eq]
  tauto

/-- Subcollection monotonicity of `pcBigJoin` (`Remark \ref{VARIOS}(a)`, `main.tex:229`). -/
theorem pcBigJoin_mono {m : ℕ} {𝒞 𝒟 : Fin m → Set (Set α)} (h : ∀ j, 𝒟 j ⊆ 𝒞 j) :
    pcBigJoin m 𝒟 ⊆ pcBigJoin m 𝒞 := by
  intro E hE
  rcases mem_pcBigJoin_iff.mp hE with ⟨hne, D, hD, rfl⟩
  exact mem_pcBigJoin_iff.mpr ⟨hne, D, fun j ↦ h j (hD j), rfl⟩

/-- Dynamical cover `𝒞_f^n := ⋁_{j=0}^{n-1} f^{-j}(𝒞 \ Δ)` (`main.tex:236`).
At `n = 0`, `dynSetCover` produces `{Set.univ}` (stripping `∅` if `α` is empty). -/
def pcDynCover (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) (n : ℕ) : Set (Set α) :=
  sdiffEmpty (Dynamics.dynSetCover f (pcSdiff 𝒞 Δ) n)

/-- Definitional expansion of `pcDynCover`. -/
theorem pcDynCover_def (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) (n : ℕ) :
    pcDynCover f Δ 𝒞 n = sdiffEmpty (Dynamics.dynSetCover f (pcSdiff 𝒞 Δ) n) := by rfl

/-- At `n = 0`, `pcDynCover f Δ 𝒞 0 = sdiffEmpty {Set.univ}`. -/
@[simp]
theorem pcDynCover_zero (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) :
    pcDynCover f Δ 𝒞 0 = sdiffEmpty ({Set.univ} : Set (Set α)) := by
  simp [pcDynCover, Dynamics.dynSetCover_zero]

/-- At `n = 0` on a nonempty space, `pcDynCover f Δ 𝒞 0 = {Set.univ}`. -/
theorem pcDynCover_zero_of_nonempty [Nonempty α] (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) :
    pcDynCover f Δ 𝒞 0 = ({Set.univ} : Set (Set α)) := by
  rw [pcDynCover_zero, sdiffEmpty_eq_self]
  simp [IsCollection, Set.univ_nonempty.ne_empty.symm]

/-- At `n = 1`, `pcDynCover f Δ 𝒞 1 = pcSdiff 𝒞 Δ`. -/
@[simp]
theorem pcDynCover_one (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) :
    pcDynCover f Δ 𝒞 1 = pcSdiff 𝒞 Δ := by
  rw [pcDynCover, Dynamics.dynSetCover_one]
  exact sdiffEmpty_eq_self (isCollection_sdiffEmpty _)

/-- For `n ≥ 1`, `pcDynCover f Δ 𝒞 n` coincides with the `n`-fold join of preimages of
`𝒞 \ Δ` (`main.tex:236`). -/
theorem pcDynCover_succ_eq_pcBigJoin (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) (n : ℕ) :
    pcDynCover f Δ 𝒞 (n + 1) =
      pcBigJoin (n + 1) (fun j : Fin (n + 1) ↦ pcPreimage f j.1 (pcSdiff 𝒞 Δ)) := by
  ext E
  simp only [pcDynCover, mem_sdiffEmpty_iff, Dynamics.mem_dynSetCover_succ_iff,
    mem_pcBigJoin_iff]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hne⟩
    refine ⟨hne, fun j ↦ (f^[j.1]) ⁻¹' A j, fun j ↦ ?_, rfl⟩
    refine mem_pcPreimage_iff.mpr ⟨?_, A j, hA j, rfl⟩
    exact hne.mono (Set.iInter_subset _ j)
  · rintro ⟨hne, C, hC, rfl⟩
    choose A hAC hAeq using fun j ↦ (mem_pcPreimage_iff.mp (hC j)).2
    refine ⟨⟨A, hAC, ?_⟩, hne⟩
    ext x
    simp only [Set.mem_iInter]
    exact forall_congr' fun j ↦ by rw [← hAeq j]

/-- Inductive step `𝒞_f^{k+1} = 𝒞_f^k ∨ f^{-k}(𝒞 \ Δ)` (`main.tex:345`, `395`). -/
theorem pcDynCover_succ (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) {k : ℕ} (hk : 1 ≤ k) :
    pcDynCover f Δ 𝒞 (k + 1) =
      pcJoin (pcDynCover f Δ 𝒞 k) (pcPreimage f k (pcSdiff 𝒞 Δ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  ext E
  simp only [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff, mem_pcJoin_iff]
  constructor
  · rintro ⟨hne, C, hC, rfl⟩
    refine ⟨hne, ⋂ j : Fin (m + 1), C j.castSucc,
      ⟨hne.mono (fun x hx ↦ Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mp hx j.castSucc),
        fun j ↦ C j.castSucc, fun j ↦ hC j.castSucc, rfl⟩,
      C (Fin.last (m + 1)), ?_, ?_⟩
    · obtain ⟨hneLast, A, hA, hAeq⟩ := mem_pcPreimage_iff.mp (hC (Fin.last (m + 1)))
      exact mem_pcPreimage_iff.mpr ⟨hneLast, A, hA, by simpa [Fin.val_last] using hAeq⟩
    · ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun j ↦ h j.castSucc, h (Fin.last (m + 1))⟩
      · rintro ⟨h1, h2⟩ j
        cases j using Fin.lastCases with
        | last => exact h2
        | cast i => exact h1 i
  · rintro ⟨hne, B, ⟨_, C, hC, rfl⟩, D, hD, rfl⟩
    obtain ⟨hneD, A, hA, rfl⟩ := mem_pcPreimage_iff.mp hD
    refine ⟨hne, fun j ↦ Fin.lastCases ((f^[m + 1]) ⁻¹' A) C j, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [Fin.lastCases_last, Fin.val_last] using
          mem_pcPreimage_iff.mpr ⟨hneD, A, hA, rfl⟩
      · simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using hC i
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩ j
        refine Fin.lastCases (by simpa using h2) (fun i ↦ by simpa using h1 i) j
      · intro h
        exact ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last (m + 1))⟩

/-- `pcDynCover` splits cleanly as `𝒞_f^{m + n} = 𝒞_f^m ∨ f^{-m}(𝒞_f^n)` for `m, n ≥ 1`
(`main.tex:395`). -/
theorem pcDynCover_add_eq (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    pcDynCover f Δ 𝒞 (m + n) =
      pcJoin (pcDynCover f Δ 𝒞 m) (pcPreimage f m (pcDynCover f Δ 𝒞 n)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hadd : m' + 1 + (n' + 1) = (m' + 1 + n') + 1 := (Nat.add_assoc _ _ _).symm
  ext E
  rw [hadd]
  simp only [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff, mem_pcJoin_iff]
  constructor
  · rintro ⟨hne, C, hC, rfl⟩
    choose A hAC hAeq using fun j : Fin (m' + 1 + n' + 1) ↦ (mem_pcPreimage_iff.mp (hC j)).2
    let B₁ : Set α := ⋂ i : Fin (m' + 1), C ⟨i.1, by omega⟩
    let D₀ : Set α := ⋂ j : Fin (n' + 1), (f^[j.1]) ⁻¹' A ⟨(m' + 1) + j.1, by omega⟩
    have hD₀_ne : D₀.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      refine ⟨f^[m' + 1] x, Set.mem_iInter.mpr fun j ↦ ?_⟩
      have hx' := Set.mem_iInter.mp hx ⟨(m' + 1) + j.1, by omega⟩
      rw [← hAeq ⟨(m' + 1) + j.1, by omega⟩] at hx'
      change f^[j.1] (f^[m' + 1] x) ∈ A ⟨(m' + 1) + j.1, by omega⟩
      rw [← Function.iterate_add_apply, add_comm j.1 (m' + 1)]
      exact hx'
    refine ⟨hne, B₁, ⟨hne.mono (fun x hx ↦
        Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hx ⟨i.1, by omega⟩),
      fun i ↦ C ⟨i.1, by omega⟩, fun i ↦ hC ⟨i.1, by omega⟩, rfl⟩,
      (f^[m' + 1]) ⁻¹' D₀, mem_pcPreimage_iff.mpr ⟨?_, D₀,
        mem_pcBigJoin_iff.mpr ⟨hD₀_ne, fun j ↦ (f^[j.1]) ⁻¹' A ⟨(m' + 1) + j.1, by omega⟩,
          fun j ↦ mem_pcPreimage_iff.mpr ⟨hD₀_ne.mono (Set.iInter_subset _ j),
            A ⟨(m' + 1) + j.1, by omega⟩, hAC _, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, ?_⟩
      change f^[m' + 1] x ∈ D₀
      exact Set.mem_iInter.mpr fun j ↦ by
        have hx' := Set.mem_iInter.mp hx ⟨(m' + 1) + j.1, by omega⟩
        rw [← hAeq ⟨(m' + 1) + j.1, by omega⟩] at hx'
        change f^[j.1] (f^[m' + 1] x) ∈ A _
        rw [← Function.iterate_add_apply, add_comm j.1 (m' + 1)]
        exact hx'
    · ext x
      simp only [B₁, D₀, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        refine ⟨fun i ↦ h ⟨i.1, by omega⟩, fun j ↦ ?_⟩
        have hx := h ⟨(m' + 1) + j.1, by omega⟩
        rw [← hAeq ⟨(m' + 1) + j.1, by omega⟩] at hx
        change f^[j.1] (f^[m' + 1] x) ∈ A _
        rw [← Function.iterate_add_apply, add_comm j.1 (m' + 1)]
        exact hx
      · rintro ⟨h1, h2⟩ ⟨k, hk⟩
        by_cases hkm : k < m' + 1
        · exact h1 ⟨k, hkm⟩
        · have hk' : k - (m' + 1) < n' + 1 := by omega
          have hkx := h2 ⟨k - (m' + 1), hk'⟩
          change f^[k - (m' + 1)] (f^[m' + 1] x) ∈ A _ at hkx
          rw [← Function.iterate_add_apply, add_comm (k - (m' + 1)) (m' + 1)] at hkx
          have hfin : (⟨m' + 1 + ↑(⟨k - (m' + 1), hk'⟩ : Fin (n' + 1)), by
              have := hk'; omega⟩ : Fin (m' + 1 + n' + 1)) = ⟨k, hk⟩ :=
            Fin.ext (by dsimp; omega)
          have hk_eq : m' + 1 + (k - (m' + 1)) = k := Nat.add_sub_cancel' (Nat.le_of_not_lt hkm)
          rw [hfin] at hkx
          rw [hk_eq] at hkx
          rw [← hAeq ⟨k, hk⟩]
          exact hkx
  · rintro ⟨hne, B, ⟨_, C₁, hC₁, rfl⟩, D', hD', rfl⟩
    obtain ⟨_, D₀, hD₀, rfl⟩ := mem_pcPreimage_iff.mp hD'
    obtain ⟨_, C₂, hC₂, rfl⟩ := mem_pcBigJoin_iff.mp hD₀
    choose A₁ hA₁C hA₁eq using fun i : Fin (m' + 1) ↦ (mem_pcPreimage_iff.mp (hC₁ i)).2
    choose A₂ hA₂C hA₂eq using fun j : Fin (n' + 1) ↦ (mem_pcPreimage_iff.mp (hC₂ j)).2
    let A : Fin (m' + 1 + n' + 1) → Set α := fun k ↦
      if hk : k.1 < m' + 1 then A₁ ⟨k.1, hk⟩ else A₂ ⟨k.1 - (m' + 1), by omega⟩
    refine ⟨hne, fun k ↦ (f^[k.1]) ⁻¹' A k, fun k ↦ ?_, ?_⟩
    · refine mem_pcPreimage_iff.mpr ⟨?_, A k, ?_, rfl⟩
      · obtain ⟨x, hx⟩ := hne
        refine ⟨x, ?_⟩
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage] at hx ⊢
        dsimp only [A]
        split_ifs with hk
        · have hxk := hx.1 ⟨k.1, hk⟩
          rwa [← hA₁eq ⟨k.1, hk⟩] at hxk
        · have hxk := hx.2 ⟨k.1 - (m' + 1), by omega⟩
          rw [← hA₂eq ⟨k.1 - (m' + 1), by omega⟩] at hxk
          change f^[k.1 - (m' + 1)] (f^[m' + 1] x) ∈ A₂ ⟨k.1 - (m' + 1), _⟩ at hxk
          rwa [← Function.iterate_add_apply, add_comm (k.1 - (m' + 1)) (m' + 1),
            Nat.add_sub_cancel' (Nat.le_of_not_lt hk)] at hxk
      · dsimp only [A]
        split_ifs with hk
        · exact hA₁C _
        · exact hA₂C _
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩ ⟨k, hk⟩
        dsimp only [A]
        split_ifs with hkm
        · have hxk := h1 ⟨k, hkm⟩
          rwa [← hA₁eq ⟨k, hkm⟩] at hxk
        · have hxk := h2 ⟨k - (m' + 1), by omega⟩
          rw [← hA₂eq ⟨k - (m' + 1), by omega⟩] at hxk
          change f^[k - (m' + 1)] (f^[m' + 1] x) ∈ A₂ _ at hxk
          rwa [← Function.iterate_add_apply, add_comm (k - (m' + 1)) (m' + 1),
            Nat.add_sub_cancel' (Nat.le_of_not_lt hkm)] at hxk
      · intro h
        constructor
        · intro i
          rw [← hA₁eq i]
          have hi := h ⟨i.1, by omega⟩
          have hlt : i.1 < m' + 1 := i.isLt
          dsimp only [A] at hi
          simp only [hlt, ↓reduceDIte] at hi
          exact hi
        · intro j
          rw [← hA₂eq j]
          have hj := h ⟨(m' + 1) + j.1, by omega⟩
          have hnot : ¬ (m' + 1 + j.1 < m' + 1) := by omega
          dsimp only [A] at hj
          simp only [hnot, ↓reduceDIte] at hj
          have hfin : (⟨(m' + 1 + j.1) - (m' + 1), by omega⟩ : Fin (n' + 1)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hj
          change f^[j.1] (f^[m' + 1] x) ∈ A₂ j
          rwa [← Function.iterate_add_apply, add_comm j.1 (m' + 1)]

/-- Every `E ∈ 𝒞_f^n` (`n ≥ 1`) is disjoint from `iterBoundary f Δ n`, so
`pcSdiff (pcDynCover f Δ 𝒞 n) (iterBoundary f Δ n) = pcDynCover f Δ 𝒞 n` (`main.tex:238`). -/
theorem pcDynCover_sdiff_iterBoundary (f : α → α) (Δ : Set α) (𝒞 : Set (Set α)) {n : ℕ}
    (hn : 1 ≤ n) :
    pcSdiff (pcDynCover f Δ 𝒞 n) (iterBoundary f Δ n) = pcDynCover f Δ 𝒞 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  ext E
  simp only [mem_pcSdiff_iff, pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
  constructor
  · rintro ⟨hne, B, ⟨_, C, hC, rfl⟩, rfl⟩
    refine ⟨hne, C, hC, ?_⟩
    ext x
    simp only [Set.mem_sdiff, Set.mem_iInter, mem_iterBoundary_iff, not_exists, not_and]
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun j hj hbd ↦ ?_⟩⟩
    obtain ⟨_, A, hA, hAeq⟩ := mem_pcPreimage_iff.mp (hC ⟨j, hj⟩)
    obtain ⟨_, A₀, _, hA₀eq⟩ := mem_pcSdiff_iff.mp hA
    have hmem := hx ⟨j, hj⟩
    rw [← hAeq, ← hA₀eq] at hmem
    exact hmem.2 hbd
  · rintro ⟨hne, C, hC, rfl⟩
    refine ⟨hne, ⋂ j, C j, ⟨hne, C, hC, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_sdiff, Set.mem_iInter, mem_iterBoundary_iff, not_exists, not_and]
    refine ⟨fun hx j ↦ hx.1 j, fun hx ↦ ⟨hx, fun j hj hbd ↦ ?_⟩⟩
    obtain ⟨_, A, hA, hAeq⟩ := mem_pcPreimage_iff.mp (hC ⟨j, hj⟩)
    obtain ⟨_, A₀, _, hA₀eq⟩ := mem_pcSdiff_iff.mp hA
    have hmem := hx ⟨j, hj⟩
    rw [← hAeq, ← hA₀eq] at hmem
    exact hmem.2 hbd

/-- Refinement monotonicity of `pcDynCover` (`main.tex:238`): if `𝒟` refines `𝒞`, then `𝒟_f^n`
refines `𝒞_f^n` for every `n`. -/
theorem isCoverRefinement_pcDynCover {f : α → α} {Δ : Set α} {𝒞 𝒟 : Set (Set α)}
    (h𝒟𝒞 : Dynamics.IsCoverRefinement 𝒟 𝒞) (n : ℕ) :
    Dynamics.IsCoverRefinement (pcDynCover f Δ 𝒟 n) (pcDynCover f Δ 𝒞 n) := by
  cases n with
  | zero =>
    simp only [pcDynCover_zero]
    exact Dynamics.IsCoverRefinement.refl _
  | succ m =>
    intro E hE
    simp only [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff] at hE ⊢
    rcases hE with ⟨hne, D, hD, rfl⟩
    choose A hAD hAeq using fun j ↦ (mem_pcPreimage_iff.mp (hD j)).2
    choose A₀ hA₀D hA₀eq using fun j ↦ (mem_pcSdiff_iff.mp (hAD j)).2
    choose C hC hAC using fun j ↦ h𝒟𝒞 (A₀ j) (hA₀D j)
    refine ⟨⋂ j, (f^[j.1]) ⁻¹' (C j \ Δ), ⟨?_, fun j ↦ (f^[j.1]) ⁻¹' (C j \ Δ), fun j ↦ ?_, rfl⟩,
      ?_⟩
    · refine hne.mono (Set.iInter_mono fun j ↦ ?_)
      rw [← hAeq j, ← hA₀eq j]
      exact Set.preimage_mono (Set.sdiff_subset_sdiff_left (hAC j))
    · refine mem_pcPreimage_iff.mpr ⟨?_, C j \ Δ, ?_, rfl⟩
      · refine (hne.mono (Set.iInter_subset _ j)).mono ?_
        rw [← hAeq j, ← hA₀eq j]
        exact Set.preimage_mono (Set.sdiff_subset_sdiff_left (hAC j))
      · refine mem_pcSdiff_iff.mpr ⟨?_, C j, hC j, rfl⟩
        obtain ⟨hneA, _⟩ := mem_pcSdiff_iff.mp (hAD j)
        rw [← hA₀eq j] at hneA
        exact hneA.mono (Set.sdiff_subset_sdiff_left (hAC j))
    · refine Set.iInter_mono fun j ↦ ?_
      rw [← hAeq j, ← hA₀eq j]
      exact Set.preimage_mono (Set.sdiff_subset_sdiff_left (hAC j))

end CollectionOperations

section CoversAndSubcovers

variable {α : Type*}

/-- A collection `𝒞` is a cover of `A ⊆ α` (`main.tex:217`) iff `∅ ∉ 𝒞`, `𝒞.Nonempty`, and
`A ⊆ ⋃₀ 𝒞`. -/
def IsPcCover (A : Set α) (𝒞 : Set (Set α)) : Prop :=
  IsCollection 𝒞 ∧ 𝒞.Nonempty ∧ Dynamics.IsSetCover A 𝒞

/-- Definitional expansion of `IsPcCover`. -/
theorem isPcCover_def (A : Set α) (𝒞 : Set (Set α)) :
    IsPcCover A 𝒞 = (IsCollection 𝒞 ∧ 𝒞.Nonempty ∧ Dynamics.IsSetCover A 𝒞) := by rfl

/-- Characterization of `IsPcCover`. -/
@[simp, grind =]
theorem isPcCover_iff {A : Set α} {𝒞 : Set (Set α)} :
    IsPcCover A 𝒞 ↔ IsCollection 𝒞 ∧ 𝒞.Nonempty ∧ Dynamics.IsSetCover A 𝒞 := by rfl

/-- Any cover of `X` is a cover of every `B ⊆ X` (`Remark \ref{VARIOS}(b)`, `main.tex:230`). -/
theorem IsPcCover.mono_left {A B : Set α} {𝒞 : Set (Set α)} (hAB : A ⊆ B)
    (h𝒞 : IsPcCover B 𝒞) : IsPcCover A 𝒞 :=
  ⟨h𝒞.1, h𝒞.2.1, h𝒞.2.2.mono_left hAB⟩

/-- Binary join of two covers of `A` is a cover of `A` (`Remark \ref{VARIOS}(c)`,
`main.tex:231`). -/
theorem IsPcCover.pcJoin {A : Set α} {𝒞 𝒟 : Set (Set α)} (h𝒞 : IsPcCover A 𝒞)
    (h𝒟 : IsPcCover A 𝒟) (hAne : A.Nonempty) : IsPcCover A (pcJoin 𝒞 𝒟) := by
  refine ⟨isCollection_sdiffEmpty _, ?_, fun x hxA ↦ ?_⟩
  · obtain ⟨x, hxA⟩ := hAne
    obtain ⟨C, hC𝒞, hxC⟩ := Set.mem_sUnion.mp (h𝒞.2.2 hxA)
    obtain ⟨D, hD𝒟, hxD⟩ := Set.mem_sUnion.mp (h𝒟.2.2 hxA)
    exact ⟨C ∩ D, mem_pcJoin_iff.mpr ⟨⟨x, hxC, hxD⟩, C, hC𝒞, D, hD𝒟, rfl⟩⟩
  · obtain ⟨C, hC𝒞, hxC⟩ := Set.mem_sUnion.mp (h𝒞.2.2 hxA)
    obtain ⟨D, hD𝒟, hxD⟩ := Set.mem_sUnion.mp (h𝒟.2.2 hxA)
    exact Set.mem_sUnion.mpr ⟨C ∩ D, mem_pcJoin_iff.mpr ⟨⟨x, hxC, hxD⟩, C, hC𝒞, D, hD𝒟, rfl⟩,
      hxC, hxD⟩

/-- `Remark \ref{VARIOS}(c)` (`main.tex:231`): finite indexed join of covers of non-empty `A` is a
cover of `A`. -/
theorem isPcCover_pcBigJoin {A : Set α} (hAne : A.Nonempty) {m : ℕ} {𝒞 : Fin m → Set (Set α)}
    (h𝒞 : ∀ j, IsPcCover A (𝒞 j)) : IsPcCover A (pcBigJoin m 𝒞) := by
  refine ⟨isCollection_sdiffEmpty _, ?_, fun x hxA ↦ ?_⟩
  · obtain ⟨x, hxA⟩ := hAne
    choose C hCmem hxC using fun j ↦ Set.mem_sUnion.mp ((h𝒞 j).2.2 hxA)
    exact ⟨⋂ j, C j, mem_pcBigJoin_iff.mpr ⟨⟨x, Set.mem_iInter.mpr hxC⟩, C, hCmem, rfl⟩⟩
  · choose C hCmem hxC using fun j ↦ Set.mem_sUnion.mp ((h𝒞 j).2.2 hxA)
    exact Set.mem_sUnion.mpr
      ⟨⋂ j, C j, mem_pcBigJoin_iff.mpr ⟨⟨x, Set.mem_iInter.mpr hxC⟩, C, hCmem, rfl⟩,
        Set.mem_iInter.mpr hxC⟩

/-- If `A` is `f`-(pseudo-)invariant, then `A ∩ f.regularPoints` is `f`-invariant. -/
theorem IsInvariantOrPseudoInvariant.mapsTo_inter_regularPoints {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A) :
    MapsTo f (A ∩ f.regularPoints) (A ∩ f.regularPoints) := by
  rw [isInvariantOrPseudoInvariant_iff] at hA
  intro x ⟨hxA, hxreg⟩
  refine ⟨?_, f.mapsTo_regularPoints hxreg⟩
  rcases hA with hinv | hpseudo
  · exact hinv hxA
  · exact hpseudo.mapsTo_sdiff_boundarySet ⟨hxA, f.mem_regularPoints_iff.mp hxreg 0⟩

/-- `Lemma \ref{FINITECOVERS}`(i) first equivalence (`main.tex:243`): `∀ j, A ⊆ f^[j] ⁻¹' A`
if and only if `MapsTo f A A`. -/
theorem forall_subset_preimage_iterate_iff_mapsTo (f : α → α) (A : Set α) :
    (∀ j : ℕ, A ⊆ (f^[j]) ⁻¹' A) ↔ MapsTo f A A := by
  constructor
  · intro h x hx
    simpa using h 1 hx
  · intro h j
    exact (h.iterate j).subset_preimage

/-- `Lemma \ref{FINITECOVERS}`(i) (`main.tex:243`): if `A` is `f`-invariant,
`(A ∩ regularPointsOf f Δ).Nonempty`, and `𝒞` covers `A`, then `pcDynCover f Δ 𝒞 n` covers
`A ∩ regularPointsOf f Δ` for every `n ≥ 1`. -/
theorem IsPcCover.pcDynCover_of_mapsTo {f : α → α} {Δ A : Set α} (hf : MapsTo f A A)
    (hne : (A ∩ regularPointsOf f Δ).Nonempty) {𝒞 : Set (Set α)} (h𝒞 : IsPcCover A 𝒞)
    {n : ℕ} (hn : 1 ≤ n) :
    IsPcCover (A ∩ regularPointsOf f Δ) (pcDynCover f Δ 𝒞 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pcDynCover_succ_eq_pcBigJoin]
  refine isPcCover_pcBigJoin hne fun j ↦ ?_
  refine ⟨isCollection_sdiffEmpty _, ?_, fun x ⟨hxA, hxreg⟩ ↦ ?_⟩
  · obtain ⟨y, hyA, hyreg⟩ := hne
    have hfy : f^[j.1] y ∈ A := (hf.iterate j.1) hyA
    obtain ⟨C, hC𝒞, hfyC⟩ := Set.mem_sUnion.mp (h𝒞.2.2 hfy)
    have hfy_not : f^[j.1] y ∉ Δ := (mem_regularPointsOf_iff.mp hyreg) j.1
    exact ⟨(f^[j.1]) ⁻¹' (C \ Δ), mem_pcPreimage_iff.mpr
      ⟨⟨y, hfyC, hfy_not⟩, C \ Δ, mem_pcSdiff_iff.mpr ⟨⟨f^[j.1] y, hfyC, hfy_not⟩, C, hC𝒞, rfl⟩,
        rfl⟩⟩
  · have hfx : f^[j.1] x ∈ A := (hf.iterate j.1) hxA
    obtain ⟨C, hC𝒞, hfxC⟩ := Set.mem_sUnion.mp (h𝒞.2.2 hfx)
    have hfx_not : f^[j.1] x ∉ Δ := (mem_regularPointsOf_iff.mp hxreg) j.1
    refine Set.mem_sUnion.mpr ⟨(f^[j.1]) ⁻¹' (C \ Δ), mem_pcPreimage_iff.mpr ?_, hfxC, hfx_not⟩
    exact ⟨⟨x, hfxC, hfx_not⟩, C \ Δ,
      mem_pcSdiff_iff.mpr ⟨⟨f^[j.1] x, hfxC, hfx_not⟩, C, hC𝒞, rfl⟩, rfl⟩

/-- `Lemma \ref{FINITECOVERS}`(ii) first part (`main.tex:244`): if `A` is `f`-pseudo-invariant,
then `A ∩ f.regularPoints ⊆ (f^[j]) ⁻¹' (A \ f.boundarySet)` for all `j ≥ 0`. -/
theorem IsPseudoInvariant.inter_regularPoints_subset_preimage {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hpseudo : IsPseudoInvariant f A) (j : ℕ) :
    A ∩ f.regularPoints ⊆ (f^[j]) ⁻¹' (A \ f.boundarySet) := by
  intro x hx
  have hinv := (isInvariantOrPseudoInvariant_iff.mpr (Or.inr hpseudo)).mapsTo_inter_regularPoints
  have hj := (hinv.iterate j) hx
  exact ⟨hj.1, f.mem_regularPoints_iff.mp hj.2 0⟩

/-- `Lemma \ref{FINITECOVERS}`(ii) (`main.tex:244`): if `A` is `f`-pseudo-invariant with
`(A ∩ f.regularPoints).Nonempty` and `𝒞` covers `A`, then `pcDynCover f f.boundarySet 𝒞 n` covers
`A ∩ f.regularPoints` for every `n ≥ 1`. -/
theorem IsPcCover.pcDynCover_of_isPseudoInvariant {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hpseudo : IsPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {𝒞 : Set (Set (Set.Icc a b))} (h𝒞 : IsPcCover A 𝒞)
    {n : ℕ} (hn : 1 ≤ n) :
    IsPcCover (A ∩ f.regularPoints) (pcDynCover f f.boundarySet 𝒞 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pcDynCover_succ_eq_pcBigJoin]
  refine isPcCover_pcBigJoin hne fun j ↦ ?_
  have hsub := hpseudo.inter_regularPoints_subset_preimage j.1
  refine ⟨isCollection_sdiffEmpty _, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hne
    have hfy := hsub hy
    obtain ⟨C, hC𝒞, hfyC⟩ := Set.mem_sUnion.mp (h𝒞.2.2 hfy.1)
    exact ⟨(f^[j.1]) ⁻¹' (C \ f.boundarySet), mem_pcPreimage_iff.mpr
      ⟨⟨y, hfyC, hfy.2⟩, C \ f.boundarySet,
        mem_pcSdiff_iff.mpr ⟨⟨f^[j.1] y, hfyC, hfy.2⟩, C, hC𝒞, rfl⟩, rfl⟩⟩
  · have hfx := hsub hx
    obtain ⟨C, hC𝒞, hfxC⟩ := Set.mem_sUnion.mp (h𝒞.2.2 hfx.1)
    refine Set.mem_sUnion.mpr ⟨(f^[j.1]) ⁻¹' (C \ f.boundarySet),
      mem_pcPreimage_iff.mpr ⟨⟨x, hfxC, hfx.2⟩, C \ f.boundarySet,
        mem_pcSdiff_iff.mpr ⟨⟨f^[j.1] x, hfxC, hfx.2⟩, C, hC𝒞, rfl⟩, rfl⟩, hfxC, hfx.2⟩

/-- Combined `Lemma \ref{FINITECOVERS}` for `IsInvariantOrPseudoInvariant f A`. -/
theorem IsPcCover.pcDynCover_of_isInvariantOrPseudoInvariant {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {𝒞 : Set (Set (Set.Icc a b))} (h𝒞 : IsPcCover A 𝒞)
    {n : ℕ} (hn : 1 ≤ n) :
    IsPcCover (A ∩ f.regularPoints) (pcDynCover f f.boundarySet 𝒞 n) := by
  rw [isInvariantOrPseudoInvariant_iff] at hA
  rcases hA with hinv | hpseudo
  · rw [f.regularPoints_eq] at hne ⊢
    exact h𝒞.pcDynCover_of_mapsTo hinv hne hn
  · exact h𝒞.pcDynCover_of_isPseudoInvariant hpseudo hne hn

/-- `Lemma \ref{NPROPERTIES}(b)` (`main.tex:285`): if `𝒞 ⊆ 𝒟`, then `ℵ_A(𝒟) ≤ ℵ_A(𝒞)`. -/
theorem subcoverMincard_antitone_right {A : Set α} {𝒞 𝒟 : Set (Set α)} (h𝒞𝒟 : 𝒞 ⊆ 𝒟) :
    Dynamics.subcoverMincard A 𝒟 ≤ Dynamics.subcoverMincard A 𝒞 :=
  (Dynamics.IsCoverRefinement.of_subset h𝒞𝒟).subcoverMincard_le A

/-- `Lemma \ref{NPROPERTIES}(c)` (`main.tex:286`): `ℵ_A(𝒞 ∨ₚ 𝒟) ≤ ℵ_A(𝒞) * ℵ_A(𝒟)`. -/
theorem subcoverMincard_pcJoin_le (A : Set α) (𝒞 𝒟 : Set (Set α)) :
    Dynamics.subcoverMincard A (pcJoin 𝒞 𝒟) ≤
      Dynamics.subcoverMincard A 𝒞 * Dynamics.subcoverMincard A 𝒟 := by
  rw [pcJoin_def, subcoverMincard_sdiffEmpty]
  exact Dynamics.subcoverMincard_coverJoin_le A 𝒞 𝒟

/-- `Lemma \ref{NPROPERTIES}(d)` (`main.tex:287`): if `MapsTo f A A`, then
`ℵ_A(f^{-j}(𝒞)) ≤ ℵ_A(𝒞)`. -/
theorem subcoverMincard_pcPreimage_le {f : α → α} {A : Set α} (hf : MapsTo f A A) (j : ℕ)
    (𝒞 : Set (Set α)) :
    Dynamics.subcoverMincard A (pcPreimage f j 𝒞) ≤ Dynamics.subcoverMincard A 𝒞 := by
  rw [pcPreimage_def, subcoverMincard_sdiffEmpty, Dynamics.subcoverMincard_coverPreimage]
  exact Dynamics.subcoverMincard_mono_subset (hf.iterate j).image_subset 𝒞

/-- `Remark \ref{REMARK.CAP}` (`main.tex:319`): `ℵ_A(𝒞 ∩ A) = ℵ_A(𝒞)`. -/
theorem subcoverMincard_pcCap (A : Set α) (𝒞 : Set (Set α)) :
    Dynamics.subcoverMincard A (pcCap 𝒞 A) = Dynamics.subcoverMincard A 𝒞 := by
  refine le_antisymm ?_ ((isCoverRefinement_pcCap 𝒞 A).subcoverMincard_le A)
  classical
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard A 𝒞) with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨G, hG𝒞, hAG, hcard⟩ := (Dynamics.subcoverMincard_finite_iff A 𝒞).mp hfin
  let H : Finset (Set α) := (G.image fun C ↦ C ∩ A).erase ∅
  have hHC : (H : Set (Set α)) ⊆ pcCap 𝒞 A := by
    intro E hE
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, H] at hE
    rcases hE with ⟨hEne, C, hCG, rfl⟩
    exact mem_pcCap_iff.mpr ⟨Set.nonempty_iff_ne_empty.mpr hEne, C, hG𝒞 hCG, rfl⟩
  have hAH : A ⊆ ⋃ E ∈ H, E := by
    intro x hxA
    rcases Set.mem_iUnion₂.mp (hAG hxA) with ⟨C, hCG, hxC⟩
    have hne : C ∩ A ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxC, hxA⟩
    exact Set.mem_iUnion₂.mpr
      ⟨C ∩ A, Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hCG⟩, hxC, hxA⟩
  refine (Dynamics.subcoverMincard_le_card hHC hAH).trans ?_
  calc
    (H.card : ℕ∞) ≤ ((G.image fun C ↦ C ∩ A).card : ℕ∞) :=
      WithTop.coe_le_coe.mpr (Finset.card_erase_le)
    _ ≤ (G.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
    _ = Dynamics.subcoverMincard A 𝒞 := hcard

/-- `Remark \ref{COVERS.N}` (`main.tex:357`): if `𝒞 ∩ B = 𝒟 ∩ B`, then
`ℵ_{A ∩ B}(𝒞) = ℵ_{A ∩ B}(𝒟)`. -/
theorem subcoverMincard_eq_of_pcCap_eq {A B : Set α} {𝒞 𝒟 : Set (Set α)}
    (h : pcCap 𝒞 B = pcCap 𝒟 B) :
    Dynamics.subcoverMincard (A ∩ B) 𝒞 = Dynamics.subcoverMincard (A ∩ B) 𝒟 := by
  have h1 : pcCap (pcCap 𝒞 B) (A ∩ B) = pcCap 𝒞 (A ∩ B) := by
    ext E
    simp only [mem_pcCap_iff]
    constructor
    · rintro ⟨hne, _, ⟨_, C, hC, rfl⟩, rfl⟩
      refine ⟨hne, C, hC, ?_⟩
      ext x; simp only [Set.mem_inter_iff]; tauto
    · rintro ⟨hne, C, hC, rfl⟩
      refine ⟨hne, C ∩ B, ⟨hne.mono (Set.inter_subset_inter_right C Set.inter_subset_right),
        C, hC, rfl⟩, ?_⟩
      ext x; simp only [Set.mem_inter_iff]; tauto
  have h2 : pcCap (pcCap 𝒟 B) (A ∩ B) = pcCap 𝒟 (A ∩ B) := by
    ext E
    simp only [mem_pcCap_iff]
    constructor
    · rintro ⟨hne, _, ⟨_, D, hD, rfl⟩, rfl⟩
      refine ⟨hne, D, hD, ?_⟩
      ext x; simp only [Set.mem_inter_iff]; tauto
    · rintro ⟨hne, D, hD, rfl⟩
      refine ⟨hne, D ∩ B, ⟨hne.mono (Set.inter_subset_inter_right D Set.inter_subset_right),
        D, hD, rfl⟩, ?_⟩
      ext x; simp only [Set.mem_inter_iff]; tauto
  rw [← subcoverMincard_pcCap (A ∩ B) 𝒞, ← subcoverMincard_pcCap (A ∩ B) 𝒟, ← h1, ← h2, h]

/-- For any invariant subset `F ⊆ regularPointsOf f Δ`, stripping `Δ` in `pcDynCover f Δ 𝒞 n`
does not alter `Dynamics.subcoverMincard F` (`main.tex:357`). -/
theorem subcoverMincard_pcDynCover_eq_dynSetCover {f : α → α} {Δ F : Set α}
    (hF : F ⊆ regularPointsOf f Δ) (𝒞 : Set (Set α)) (n : ℕ) :
    Dynamics.subcoverMincard F (pcDynCover f Δ 𝒞 n) =
      Dynamics.subcoverMincard F (Dynamics.dynSetCover f 𝒞 n) := by
  cases n with
  | zero =>
    simp [pcDynCover_zero, Dynamics.dynSetCover_zero]
  | succ m =>
    rw [pcDynCover, subcoverMincard_sdiffEmpty]
    have hleft : Dynamics.IsCoverRefinement (Dynamics.dynSetCover f (pcSdiff 𝒞 Δ) (m + 1))
        (Dynamics.dynSetCover f 𝒞 (m + 1)) := by
      intro E hE
      rcases Dynamics.mem_dynSetCover_succ_iff.mp hE with ⟨A, hA, rfl⟩
      choose A₀ hA₀ hAeq using fun k ↦ (mem_pcSdiff_iff.mp (hA k)).2
      refine ⟨⋂ k : Fin (m + 1), (f^[k.1]) ⁻¹' A₀ k,
        Dynamics.mem_dynSetCover_succ_iff.mpr ⟨A₀, hA₀, rfl⟩, Set.iInter_mono fun k ↦ ?_⟩
      rw [← hAeq k]
      exact Set.preimage_mono Set.sdiff_subset
    refine le_antisymm ?_ (hleft.subcoverMincard_le F)
    classical
    rcases eq_top_or_lt_top (Dynamics.subcoverMincard F (Dynamics.dynSetCover f 𝒞 (m + 1))) with
        htop | hfin
    · exact htop ▸ le_top
    obtain ⟨G, hGC, hFG, hcard⟩ :=
      (Dynamics.subcoverMincard_finite_iff F (Dynamics.dynSetCover f 𝒞 (m + 1))).mp hfin
    let G' : Finset (Set α) := G.filter fun E ↦ (E ∩ F).Nonempty
    have hG' : ∀ E : G', ∃ B ∈ Dynamics.dynSetCover f (pcSdiff 𝒞 Δ) (m + 1), E.1 ∩ F ⊆ B := by
      intro ⟨E, hEG'⟩
      rw [Finset.mem_filter] at hEG'
      rcases Dynamics.mem_dynSetCover_succ_iff.mp (hGC hEG'.1) with ⟨A, hAC, rfl⟩
      obtain ⟨x, hxE, hxF⟩ := hEG'.2
      refine ⟨⋂ k : Fin (m + 1), (f^[k.1]) ⁻¹' (A k \ Δ),
        Dynamics.mem_dynSetCover_succ_iff.mpr ⟨fun k ↦ A k \ Δ, fun k ↦ ?_, rfl⟩,
        fun y ⟨hyE, hyF⟩ ↦ ?_⟩
      · exact mem_pcSdiff_iff.mpr ⟨⟨f^[k.1] x, Set.mem_iInter.mp hxE k,
          mem_regularPointsOf_iff.mp (hF hxF) k.1⟩, A k, hAC k, rfl⟩
      · exact Set.mem_iInter.mpr fun k ↦
          ⟨Set.mem_iInter.mp hyE k, mem_regularPointsOf_iff.mp (hF hyF) k.1⟩
    choose φ hφmem hφsub using hG'
    let H : Finset (Set α) := G'.attach.image φ
    have hHC : (H : Set (Set α)) ⊆ Dynamics.dynSetCover f (pcSdiff 𝒞 Δ) (m + 1) := by
      intro B hB
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨E, _, rfl⟩
      exact hφmem E
    have hFH : F ⊆ ⋃ B ∈ H, B := by
      intro x hxF
      obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hFG hxF)
      have hEG' : E ∈ G' := Finset.mem_filter.mpr ⟨hEG, ⟨x, hxE, hxF⟩⟩
      exact Set.mem_iUnion₂.mpr
        ⟨φ ⟨E, hEG'⟩, Finset.mem_image_of_mem φ (Finset.mem_attach G' ⟨E, hEG'⟩),
          hφsub ⟨E, hEG'⟩ ⟨hxE, hxF⟩⟩
    refine (Dynamics.subcoverMincard_le_card hHC hFH).trans ?_
    calc
      (H.card : ℕ∞) ≤ (G'.attach.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
      _ = (G'.card : ℕ∞) := by simp
      _ ≤ (G.card : ℕ∞) := WithTop.coe_le_coe.mpr (Finset.card_filter_le G _)
      _ = Dynamics.subcoverMincard F (Dynamics.dynSetCover f 𝒞 (m + 1)) := hcard

/-- `Remark \ref{LORC.NOTOPEN}` (`main.tex:325-327`): if `MapsTo f A A` and
`ℵ_A(𝒞) < ⊤`, then `ℵ_{A ∩ regularPointsOf f Δ}(pcDynCover f Δ 𝒞 n) < ⊤` for all `n`. -/
theorem subcoverMincard_pcDynCover_lt_top_of_mapsTo {f : α → α} {Δ A : Set α} (hf : MapsTo f A A)
    {𝒞 : Set (Set α)} (hfin : Dynamics.subcoverMincard A 𝒞 < ⊤) (n : ℕ) :
    Dynamics.subcoverMincard (A ∩ regularPointsOf f Δ) (pcDynCover f Δ 𝒞 n) < ⊤ := by
  rw [subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right]
  refine (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left _).trans_lt ?_
  exact Dynamics.subcoverMincard_dynSetCover_lt_top hf hfin n

end CoversAndSubcovers

section RelOpenCovers

variable {α : Type*} [TopologicalSpace α]

/-- `B`-open cover of `A` (`main.tex:329`): `𝒞` is a cover of `A` whose elements are open in `B`
(i.e. of the form `U ∩ B` for open `U ⊆ α`). -/
def IsRelOpenCover (A B : Set α) (𝒞 : Set (Set α)) : Prop :=
  IsPcCover A 𝒞 ∧ ∀ C ∈ 𝒞, ∃ U : Set α, IsOpen U ∧ C = U ∩ B

/-- Definitional expansion of `IsRelOpenCover`. -/
theorem isRelOpenCover_def (A B : Set α) (𝒞 : Set (Set α)) :
    IsRelOpenCover A B 𝒞 =
      (IsPcCover A 𝒞 ∧ ∀ C ∈ 𝒞, ∃ U : Set α, IsOpen U ∧ C = U ∩ B) := by rfl

/-- Characterization of `IsRelOpenCover`. -/
@[simp, grind =]
theorem isRelOpenCover_iff {A B : Set α} {𝒞 : Set (Set α)} :
    IsRelOpenCover A B 𝒞 ↔ IsPcCover A 𝒞 ∧ ∀ C ∈ 𝒞, ∃ U : Set α, IsOpen U ∧ C = U ∩ B := by rfl

/-- When `B = Set.univ`, `IsRelOpenCover A Set.univ 𝒞` simplifies to `IsPcCover A 𝒞` plus openness
in `α`. -/
theorem isRelOpenCover_univ_iff {A : Set α} {𝒞 : Set (Set α)} :
    IsRelOpenCover A Set.univ 𝒞 ↔ IsPcCover A 𝒞 ∧ ∀ C ∈ 𝒞, IsOpen C := by
  simp only [isRelOpenCover_iff, Set.inter_univ, and_congr_right_iff]
  intro _
  constructor
  · intro h C hC
    obtain ⟨U, hUo, rfl⟩ := h C hC
    exact hUo
  · intro h C hC
    exact ⟨C, h C hC, rfl⟩

/-- If `𝒞` is a `B`-open cover of `A`, then `𝒞 ∩ A` is an `A`-open cover (`main.tex:425`). -/
theorem IsRelOpenCover.pcCap {A B : Set α} {𝒞 : Set (Set α)} (hAB : A ⊆ B)
    (h𝒞 : IsRelOpenCover A B 𝒞) (hAne : A.Nonempty) : IsRelOpenCover A A (pcCap 𝒞 A) := by
  refine ⟨⟨isCollection_sdiffEmpty _, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hxA⟩ := hAne
    obtain ⟨C, hC𝒞, hxC⟩ := Set.mem_sUnion.mp (h𝒞.1.2.2 hxA)
    exact ⟨C ∩ A, mem_pcCap_iff.mpr ⟨⟨x, hxC, hxA⟩, C, hC𝒞, rfl⟩⟩
  · intro x hxA
    obtain ⟨C, hC𝒞, hxC⟩ := Set.mem_sUnion.mp (h𝒞.1.2.2 hxA)
    exact Set.mem_sUnion.mpr ⟨C ∩ A, mem_pcCap_iff.mpr ⟨⟨x, hxC, hxA⟩, C, hC𝒞, rfl⟩, hxC, hxA⟩
  · intro E hE
    rcases mem_pcCap_iff.mp hE with ⟨_, C, hC𝒞, rfl⟩
    obtain ⟨U, hUo, rfl⟩ := h𝒞.2 C hC𝒞
    refine ⟨U, hUo, ?_⟩
    rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hAB]

/-- Any `A`-open cover of compact `A` admits a finite subcover (`main.tex:371`). -/
theorem IsRelOpenCover.exists_finite_subcover {A B : Set α} (hA : IsCompact A)
    {𝒞 : Set (Set α)} (h𝒞 : IsRelOpenCover A B 𝒞) :
    ∃ ℳ : Finset (Set α), (ℳ : Set (Set α)) ⊆ 𝒞 ∧ A ⊆ ⋃ C ∈ ℳ, C := by
  classical
  have hsub : ∀ C ∈ 𝒞, ∃ U : Set α, IsOpen U ∧ C = U ∩ B := h𝒞.2
  choose openOf hOpen hEq using fun C : {C // C ∈ 𝒞} ↦ hsub C.1 C.2
  have hcov : A ⊆ ⋃ C : {C // C ∈ 𝒞}, openOf C := by
    intro x hxA
    obtain ⟨C, hC𝒞, hxC⟩ := Set.mem_sUnion.mp (h𝒞.1.2.2 hxA)
    have hmem : x ∈ openOf ⟨C, hC𝒞⟩ ∩ B := hEq ⟨C, hC𝒞⟩ ▸ hxC
    exact Set.mem_iUnion.mpr ⟨⟨C, hC𝒞⟩, hmem.1⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover openOf hOpen hcov
  refine ⟨t.image Subtype.val, ?_, fun x hxA ↦ ?_⟩
  · intro C hC
    rcases Finset.mem_coe.mp hC |> Finset.mem_image.mp with ⟨D, _, rfl⟩
    exact D.2
  · obtain ⟨D, hDt, hxD⟩ := Set.mem_iUnion₂.mp (ht hxA)
    have hxB : x ∈ B := by
      obtain ⟨C, hC𝒞, hxC⟩ := Set.mem_sUnion.mp (h𝒞.1.2.2 hxA)
      have hmem : x ∈ (⟨C, hC𝒞⟩ : {C // C ∈ 𝒞}).1 := hxC
      rw [hEq ⟨C, hC𝒞⟩] at hmem
      exact hmem.2
    refine Set.mem_iUnion₂.mpr ⟨D.1, Finset.mem_image_of_mem _ hDt, ?_⟩
    rw [hEq D]
    exact ⟨hxD, hxB⟩

/-- For compact `A` and any `B`-open cover `𝒞` of `A`, `ℵ_A(𝒞) < ⊤`. -/
theorem IsRelOpenCover.subcoverMincard_lt_top {A B : Set α} (hA : IsCompact A)
    {𝒞 : Set (Set α)} (h𝒞 : IsRelOpenCover A B 𝒞) :
    Dynamics.subcoverMincard A 𝒞 < ⊤ := by
  obtain ⟨ℳ, hℳ𝒞, hAℳ⟩ := h𝒞.exists_finite_subcover hA
  exact (Dynamics.subcoverMincard_le_card hℳ𝒞 hAℳ).trans_lt (WithTop.coe_lt_top _)

end RelOpenCovers

section PcRelOpenCovers

variable {a b : ℝ} {hab : a < b}

/-- `Lemma \ref{OPENCOVER}` (`main.tex:335-337`): if `A` is `f`-(pseudo-)invariant with
`A ∩ f.regularPoints ≠ ∅` and `𝒞` is an `A`-open cover, then `𝒞_f^n` is an `A`-open cover of
`A ∩ f.regularPoints` for every `n ≥ 1`. -/
theorem IsRelOpenCover.pcDynCover {f : PcMap hab} {A : Set (Set.Icc a b)}
    (hA : IsInvariantOrPseudoInvariant f A) (hne : (A ∩ f.regularPoints).Nonempty)
    {𝒞 : Set (Set (Set.Icc a b))} (h𝒞 : IsRelOpenCover A A 𝒞) {n : ℕ} (hn : 1 ≤ n) :
    IsRelOpenCover (A ∩ f.regularPoints) A (pcDynCover f f.boundarySet 𝒞 n) := by
  refine ⟨h𝒞.1.pcDynCover_of_isInvariantOrPseudoInvariant hA hne hn, fun E hE ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff] at hE
  rcases hE with ⟨_, C, hC, rfl⟩
  choose B hB𝒞 hBeq using fun j ↦ (mem_pcPreimage_iff.mp (hC j)).2
  choose D hD𝒞 hDeq using fun j ↦ (mem_pcSdiff_iff.mp (hB𝒞 j)).2
  choose U hUo hUeq using fun j ↦ h𝒞.2 (D j) (hD𝒞 j)
  have hsubA : ⋂ j : Fin (m + 1), C j ⊆ A := by
    intro x hx
    have hx0 := Set.mem_iInter.mp hx ⟨0, Nat.succ_pos _⟩
    rw [← hBeq ⟨0, Nat.succ_pos _⟩, ← hDeq ⟨0, Nat.succ_pos _⟩, hUeq ⟨0, Nat.succ_pos _⟩] at hx0
    exact hx0.1.2
  have hsub_compl : ⋂ j : Fin (m + 1), C j ⊆ (f.iterBoundarySet (m + 1))ᶜ := by
    intro x hx hbd
    rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, hj, hjbd⟩
    have hxj := Set.mem_iInter.mp hx ⟨j, hj⟩
    rw [← hBeq ⟨j, hj⟩, ← hDeq ⟨j, hj⟩] at hxj
    exact hxj.2 hjbd
  have hisOpen_pre : ∀ j : Fin (m + 1),
      IsOpen (((f^[j.1]) ⁻¹' (U j)) ∩ (f.iterBoundarySet (m + 1))ᶜ) := fun j ↦ by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxnot⟩
    have hcont_at : ∀ r : ℕ, (∀ k < r, f^[k] x ∉ f.boundarySet) →
        ContinuousAt (f^[r]) x := by
      intro r hr
      induction r with
      | zero => exact continuousAt_id
      | succ k ih =>
        rw [Function.iterate_succ']
        refine ContinuousAt.comp ?_ (ih fun l hl ↦ hr l (Nat.lt_succ_of_lt hl))
        exact f.continuousAt_of_notMem_boundarySet (hr k (Nat.lt_succ_self k))
    have hcont : ContinuousAt (f^[j.1]) x := hcont_at j.1 fun k hk hbd ↦
      hxnot (f.mem_iterBoundarySet_iff.mpr ⟨k, hk.trans j.isLt, hbd⟩)
    have hU_nhds : (f^[j.1]) ⁻¹' (U j) ∈ 𝓝 x := hcont.preimage_mem_nhds ((hUo j).mem_nhds hxU)
    have hcompl_nhds : (f.iterBoundarySet (m + 1))ᶜ ∈ 𝓝 x :=
      (f.isClosed_iterBoundarySet (m + 1)).isOpen_compl.mem_nhds hxnot
    exact Filter.inter_mem hU_nhds hcompl_nhds
  refine ⟨⋂ j : Fin (m + 1), ((f^[j.1]) ⁻¹' (U j) ∩ (f.iterBoundarySet (m + 1))ᶜ),
    isOpen_iInter_of_finite hisOpen_pre, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
  constructor
  · intro hx
    refine ⟨fun j ↦ ?_, hsubA (Set.mem_iInter.mpr hx)⟩
    have hxj := hx j
    rw [← hBeq j, ← hDeq j, hUeq j] at hxj
    exact ⟨hxj.1.1, fun hbd ↦ hsub_compl (Set.mem_iInter.mpr hx) hbd⟩
  · rintro ⟨hxU, hxA⟩ j
    rw [← hBeq j, ← hDeq j, hUeq j]
    have hxnot : x ∉ f.iterBoundarySet (m + 1) := (hxU ⟨0, Nat.succ_pos _⟩).2
    have hfxj_not : f^[j.1] x ∉ f.boundarySet := fun hbd ↦
      hxnot (f.mem_iterBoundarySet_iff.mpr ⟨j.1, j.isLt, hbd⟩)
    have hfxj_A : f^[j.1] x ∈ A := by
      have hA' := hA
      rw [isInvariantOrPseudoInvariant_iff] at hA'
      rcases hA' with hinv | hpseudo
      · exact (hinv.iterate j.1) hxA
      · have hstep : ∀ k ≤ j.1, f^[k] x ∈ A := by
          intro k hk
          induction k with
          | zero => simpa using hxA
          | succ k ih =>
            have hk_lt : k < m + 1 := by omega
            have hnot_k : f^[k] x ∉ f.boundarySet := fun hbd ↦
              hxnot (f.mem_iterBoundarySet_iff.mpr ⟨k, hk_lt, hbd⟩)
            rw [Function.iterate_succ_apply']
            exact hpseudo.mapsTo_sdiff_boundarySet ⟨ih (Nat.le_of_lt hk), hnot_k⟩
        exact hstep j.1 le_rfl
    exact ⟨⟨(hxU j).1, hfxj_A⟩, hfxj_not⟩

/-- `Lemma \ref{NPROPERTIES2}` (`main.tex:364-369`): for compact `A` that is `f`-(pseudo-)invariant
and an `A`-open cover `𝒞`, `ℵ_{A ∩ X̃}(f^{-j}(𝒞 \ Δ)) ≤ ℵ_{A ∩ X̃}(𝒞) < ∞`
(generalizing `main.tex:365` by not needing `(A ∩ f.regularPoints).Nonempty`). -/
theorem subcoverMincard_pcPreimage_sdiff_le {f : PcMap hab} {A : Set (Set.Icc a b)}
    (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    {𝒞 : Set (Set (Set.Icc a b))} (h𝒞 : IsRelOpenCover A A 𝒞) (j : ℕ) :
    Dynamics.subcoverMincard (A ∩ f.regularPoints) (pcPreimage f j (pcSdiff 𝒞 f.boundarySet)) ≤
        Dynamics.subcoverMincard (A ∩ f.regularPoints) 𝒞 ∧
      Dynamics.subcoverMincard (A ∩ f.regularPoints) 𝒞 < ⊤ := by
  have hfin : Dynamics.subcoverMincard (A ∩ f.regularPoints) 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top hAc)
  refine ⟨?_, hfin⟩
  rw [pcPreimage_def, subcoverMincard_sdiffEmpty, Dynamics.subcoverMincard_coverPreimage]
  have hinv : MapsTo f (A ∩ f.regularPoints) (A ∩ f.regularPoints) := hA.mapsTo_inter_regularPoints
  have hsub : (f^[j]) '' (A ∩ f.regularPoints) ⊆ A ∩ f.regularPoints :=
    (hinv.iterate j).image_subset
  calc
    Dynamics.subcoverMincard ((f^[j]) '' (A ∩ f.regularPoints)) (pcSdiff 𝒞 f.boundarySet)
      ≤ Dynamics.subcoverMincard (A ∩ f.regularPoints) (pcSdiff 𝒞 f.boundarySet) :=
        Dynamics.subcoverMincard_mono_subset hsub _
    _ = Dynamics.subcoverMincard (A ∩ f.regularPoints) 𝒞 := by
        refine subcoverMincard_eq_of_pcCap_eq (B := f.regularPoints) ?_
        ext E
        simp only [mem_pcCap_iff, mem_pcSdiff_iff]
        constructor
        · rintro ⟨hneE, _, ⟨_, C, hC, rfl⟩, rfl⟩
          refine ⟨hneE, C, hC, ?_⟩
          ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun ⟨hxC, hxreg⟩ ↦ ⟨⟨hxC, f.mem_regularPoints_iff.mp hxreg 0⟩, hxreg⟩,
            fun ⟨⟨hxC, _⟩, hxreg⟩ ↦ ⟨hxC, hxreg⟩⟩
        · rintro ⟨hneE, C, hC, rfl⟩
          have hneD : (C \ f.boundarySet).Nonempty := by
            rcases hneE with ⟨x, hxC, hxreg⟩
            exact ⟨x, hxC, f.mem_regularPoints_iff.mp hxreg 0⟩
          refine ⟨hneE, C \ f.boundarySet, ⟨hneD, C, hC, rfl⟩, ?_⟩
          ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun ⟨⟨hxC, _⟩, hxreg⟩ ↦ ⟨hxC, hxreg⟩,
            fun ⟨hxC, hxreg⟩ ↦ ⟨⟨hxC, f.mem_regularPoints_iff.mp hxreg 0⟩, hxreg⟩⟩

/-- `Remark \ref{LORC}` (`main.tex:377-379`), part 1: for compact `A` that is `f`-(pseudo-)invariant
with `A ∩ f.regularPoints ≠ ∅` and an `A`-open cover `𝒞`, `pcDynCover f f.boundarySet 𝒞 n` has a
finite subcollection that is an `A`-open cover of `A ∩ f.regularPoints` for every `n ≥ 1`. -/
theorem exists_finite_relOpenCover_pcDynCover {f : PcMap hab} {A : Set (Set.Icc a b)}
    (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {𝒞 : Set (Set (Set.Icc a b))}
    (h𝒞 : IsRelOpenCover A A 𝒞) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ℳ : Finset (Set (Set.Icc a b)),
      (ℳ : Set (Set (Set.Icc a b))) ⊆ pcDynCover f f.boundarySet 𝒞 n ∧
      IsRelOpenCover (A ∩ f.regularPoints) A (ℳ : Set (Set (Set.Icc a b))) := by
  have hopen : IsRelOpenCover (A ∩ f.regularPoints) A (pcDynCover f f.boundarySet 𝒞 n) :=
    h𝒞.pcDynCover hA hne hn
  have hfin : Dynamics.subcoverMincard (A ∩ f.regularPoints)
      (pcDynCover f f.boundarySet 𝒞 n) < ⊤ := by
    have h𝒞fin : Dynamics.subcoverMincard (A ∩ f.regularPoints) 𝒞 < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
        (h𝒞.subcoverMincard_lt_top hAc)
    rw [subcoverMincard_pcDynCover_eq_dynSetCover (fun _ hx ↦ f.regularPoints_eq ▸ hx.2)]
    exact Dynamics.subcoverMincard_dynSetCover_lt_top hA.mapsTo_inter_regularPoints h𝒞fin n
  obtain ⟨ℳ, hℳsub, hcov, _⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hfin
  have hℳne : (ℳ : Set (Set (Set.Icc a b))).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨E, hEℳ, _⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨E, hEℳ⟩
  refine ⟨ℳ, hℳsub, ⟨⟨fun h0 ↦ hopen.1.1 (hℳsub h0), hℳne, ?_⟩, fun E hE ↦ hopen.2 E (hℳsub hE)⟩⟩
  intro x hx
  obtain ⟨E, hEℳ, hxE⟩ := Set.mem_iUnion₂.mp (hcov hx)
  exact Set.mem_sUnion.mpr ⟨E, hEℳ, hxE⟩

/-- `Remark \ref{LORC}` (`main.tex:377-379`), part 2: for compact `A` that is `f`-(pseudo-)invariant
with an `A`-open cover `𝒞`, `ℵ_{A ∩ X̃}(𝒞_f^n) < ∞` for all `n : ℕ`. -/
theorem subcoverMincard_pcDynCover_lt_top {f : PcMap hab} {A : Set (Set.Icc a b)}
    (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    {𝒞 : Set (Set (Set.Icc a b))} (h𝒞 : IsRelOpenCover A A 𝒞) (n : ℕ) :
    Dynamics.subcoverMincard (A ∩ f.regularPoints) (pcDynCover f f.boundarySet 𝒞 n) < ⊤ := by
  have hfin : Dynamics.subcoverMincard (A ∩ f.regularPoints) 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top hAc)
  rw [subcoverMincard_pcDynCover_eq_dynSetCover (fun _ hx ↦ f.regularPoints_eq ▸ hx.2)]
  exact Dynamics.subcoverMincard_dynSetCover_lt_top hA.mapsTo_inter_regularPoints hfin n

end PcRelOpenCovers

end Papers.arxiv_2404_10867
