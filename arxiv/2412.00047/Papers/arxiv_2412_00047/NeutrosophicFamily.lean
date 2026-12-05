module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Nordo, Saeid Jafari, Maikel Yelandi
   Leyva Vazquez, "A Python Framework Enhancement for Neutrosophic Topologies", arXiv:2412.00047
   (v1), https://arxiv.org/abs/2412.00047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00047.NeutrosophicTopology

/-!
# Finite Neutrosophic Family Algorithms (`NSfamily`) and Worked Example

This module formalizes the finite neutrosophic set-family constructions, topology generation
algorithms (`getNSBase`, `getNSTopologyByBase`, `getNSTopologyBySubBase`), closure verification
characterization (`isNeutrosophicTopology`), and worked three-element universe example of Section 3
of Giorgio Nordo, Saeid Jafari, and Maikel Yelandi Leyva Vazquez, *A Python Framework Enhancement
for Neutrosophic Topologies* (`arXiv:2412.00047v1`).

## Main declarations

- `Papers.arxiv_2412_00047.nsFamilyComplement`,
  `Papers.arxiv_2412_00047.nsFamilyComplement_nsFamilyComplement`: finite family complement
  operation (`NSfamily.complement`).
- `Papers.arxiv_2412_00047.nsBaseFinset`, `Papers.arxiv_2412_00047.coe_insert_top_nsBaseFinset`:
  nonempty finite neutrosophic intersections (`NSfamily.getNSBase`) and relation to
  `finiteIntersections`.
- `Papers.arxiv_2412_00047.nsTopologyByBaseFinset`,
  `Papers.arxiv_2412_00047.nsTopologyBySubBaseFinset`: finite topology generation from bases and
  subbases (`NSfamily.getNSTopologyByBase`, `NSfamily.getNSTopologyBySubBase`).
- `Papers.arxiv_2412_00047.coe_nsTopologyByBaseFinset_eq_of_isNeutrosophicBase`,
  `Papers.arxiv_2412_00047.coe_nsTopologyByBaseFinset_eq_generatedTopology_of_isNeutrosophicBase`,
  `Papers.arxiv_2412_00047.coe_nsTopologyByBaseFinset_eq_generatedTopology_iff`,
  `Papers.arxiv_2412_00047.coe_nsTopologyBySubBaseFinset_eq_generatedTopology`,
  `Papers.arxiv_2412_00047.isNeutrosophicTopology_nsTopologyBySubBaseFinset`: soundness of finite
  basis and subbasis topology generation against `IsNeutrosophicBase` and `generatedTopology`.
- `Papers.arxiv_2412_00047.isFiniteNeutrosophicTopology_iff`: equivalence characterizing finite
  neutrosophic topologies (`NSfamily.isNeutrosophicTopology`).
- `Papers.arxiv_2412_00047.exampleSubbaseSet₁`, `Papers.arxiv_2412_00047.exampleSubbaseSet₂`,
  `Papers.arxiv_2412_00047.exampleSubbase`,
  `Papers.arxiv_2412_00047.exampleSubbase_isNeutrosophicTopology`,
  `Papers.arxiv_2412_00047.exampleSubbase_topology_eq`,
  `Papers.arxiv_2412_00047.exampleSubbase_topology_card`,
  `Papers.arxiv_2412_00047.not_isNeutrosophicBase_nsBaseFinset_exampleSubbase`: formal
  verification of the three-element universe example (`U = {1, 2, 3}`) producing a six-element
  neutrosophic topology, together with the counterexample showing `nsBaseFinset` without `⊤` need
  not be a neutrosophic basis.

## Source correspondence

All anchors refer to Section 3 of `main.tex` (`arXiv:2412.00047v1`):

- `NSfamily.complement` (`main.tex`:1413–1420): `nsFamilyComplement`,
  `nsFamilyComplement_nsFamilyComplement`.
- `NSfamily.getNSBase` (`main.tex`:1484–1540): `nsBaseFinset`, `coe_insert_top_nsBaseFinset`.
- `NSfamily.getNSTopologyByBase` (`main.tex`:1596–1658): `nsTopologyByBaseFinset`,
  `coe_nsTopologyByBaseFinset_eq_of_isNeutrosophicBase`,
  `coe_nsTopologyByBaseFinset_eq_generatedTopology_of_isNeutrosophicBase`,
  `coe_nsTopologyByBaseFinset_eq_generatedTopology_iff`.
- `NSfamily.getNSTopologyBySubBase` (`main.tex`:1668–1674): `nsTopologyBySubBaseFinset`,
  `coe_nsTopologyBySubBaseFinset_eq_generatedTopology`,
  `isNeutrosophicTopology_nsTopologyBySubBaseFinset`.
- `NSfamily.isNeutrosophicTopology`, `NSunionClosed`, `NSintersectionClosed`
  (`main.tex`:1684–1734): `isFiniteNeutrosophicTopology_iff`.
- Worked console example on `U = {1, 2, 3}` (`main.tex`:1740–1799): `exampleSubbaseSet₁`,
  `exampleSubbaseSet₂`, `exampleSubbase`, `exampleSubbase_isNeutrosophicTopology`,
  `exampleSubbase_topology_eq`, `exampleSubbase_topology_card`.

## Formalization notes

In Section 3 (`main.tex`:1479–1539, 1574–1577), `NSfamily.getNSBase` iterates only over nonempty
combinations (`range(1, len(subbase) + 1)`) and omits the absolute neutrosophic set `⊤`. When `⊤`
is not a union of nonempty finite intersections of `S`, `nsBaseFinset S` alone does not satisfy
`IsNeutrosophicBase (generatedTopology ↑S) ↑(nsBaseFinset S)` (Definition 2.13), as shown on the
paper's worked example by `not_isNeutrosophicBase_nsBaseFinset_exampleSubbase`. Adjoining `⊤`
recovers the exact basis `finiteIntersections ↑S` (`coe_insert_top_nsBaseFinset`,
`isNeutrosophicBase_finiteIntersections`).

In `NSfamily.getNSTopologyByBase` (`main.tex`:1584–1658), the algorithm adjoins `⊤`
unconditionally in addition to `⊥` and nonempty unions of `B`. For any actual neutrosophic basis
`B` of a neutrosophic topology `Tau` (`IsNeutrosophicBase Tau ↑B`), `⊤ ∈ Tau` already holds, so
`nsTopologyByBaseFinset B` equals `Tau` and `generatedTopology ↑B` unconditionally
(`coe_nsTopologyByBaseFinset_eq_of_isNeutrosophicBase`,
`coe_nsTopologyByBaseFinset_eq_generatedTopology_of_isNeutrosophicBase`). More generally, for an
arbitrary finite family `B` (such as `nsBaseFinset S`), `nsTopologyByBaseFinset B` equals
`generatedTopology ↑B` if and only if pairwise intersections of elements of `B` belong to
`nsTopologyByBaseFinset B` (`coe_nsTopologyByBaseFinset_eq_generatedTopology_iff`), so the
composite method `getNSTopologyBySubBase` (`nsTopologyBySubBaseFinset`) remains sound against
`generatedTopology ↑S`.
-/

public section

namespace Papers.arxiv_2412_00047

universe u

section FiniteNSFamily

variable {U : Type u}

/-- Family of neutrosophic complements of elements in a finite neutrosophic family `L`
(`NSfamily.complement`). -/
noncomputable def nsFamilyComplement (L : Finset (SVNSet U)) : Finset (SVNSet U) := by
  classical
  exact L.image nsCompl

/-- Membership in `nsFamilyComplement L`. -/
@[simp]
lemma mem_nsFamilyComplement_iff {L : Finset (SVNSet U)} {A : SVNSet U} :
    A ∈ nsFamilyComplement L ↔ nsCompl A ∈ L := by
  classical
  unfold nsFamilyComplement
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩
    simpa using hB
  · intro h
    exact ⟨nsCompl A, h, nsCompl_nsCompl A⟩

/-- Taking the family complement twice recovers the original finite neutrosophic family. -/
@[simp]
theorem nsFamilyComplement_nsFamilyComplement (L : Finset (SVNSet U)) :
    nsFamilyComplement (nsFamilyComplement L) = L := by
  ext A
  simp

/-- Nonempty finite neutrosophic intersections of a finite family `S` (`NSfamily.getNSBase`). -/
noncomputable def nsBaseFinset (S : Finset (SVNSet U)) : Finset (SVNSet U) := by
  classical
  exact (S.powerset.erase ∅).image (fun F ↦ F.inf id)

/-- Membership in `nsBaseFinset S`: `X` is the infimum of a nonempty subfamily `F ⊆ S`. -/
lemma mem_nsBaseFinset_iff {S : Finset (SVNSet U)} {X : SVNSet U} :
    X ∈ nsBaseFinset S ↔ ∃ F : Finset (SVNSet U), F ≠ ∅ ∧ F ⊆ S ∧ F.inf id = X := by
  classical
  unfold nsBaseFinset
  simp only [Finset.mem_image, Finset.mem_erase, ne_eq, Finset.mem_powerset]
  constructor
  · rintro ⟨F, ⟨hFne, hFS⟩, hX⟩
    exact ⟨F, hFne, hFS, hX⟩
  · rintro ⟨F, hFne, hFS, hX⟩
    exact ⟨F, ⟨hFne, hFS⟩, hX⟩

/-- Adding `⊤` to `↑(nsBaseFinset S)` yields the exact set `finiteIntersections (↑S)`. -/
theorem coe_insert_top_nsBaseFinset (S : Finset (SVNSet U)) :
    insert (⊤ : SVNSet U) (↑(nsBaseFinset S) : Set (SVNSet U)) =
      finiteIntersections (↑S : Set (SVNSet U)) := by
  ext X
  simp only [Set.mem_insert_iff, Finset.mem_coe, mem_nsBaseFinset_iff, mem_finiteIntersections_iff]
  constructor
  · rintro (rfl | ⟨F, _, hFS, rfl⟩)
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨F, Finset.coe_subset.mpr hFS, rfl⟩
  · rintro ⟨F, hFS, rfl⟩
    by_cases hF : F = ∅
    · left; simp [hF]
    · right; exact ⟨F, hF, Finset.coe_subset.mp hFS, rfl⟩

/-- Finite neutrosophic topology generated from a finite basis `B` by adjoining `⊥`, `⊤`, and all
nonempty finite neutrosophic unions of subfamilies of `B` (`NSfamily.getNSTopologyByBase`). -/
noncomputable def nsTopologyByBaseFinset (B : Finset (SVNSet U)) : Finset (SVNSet U) := by
  classical
  exact insert (⊥ : SVNSet U)
    (insert (⊤ : SVNSet U) ((B.powerset.erase ∅).image (fun F ↦ F.sup id)))

/-- Membership in `nsTopologyByBaseFinset B`: either `⊥`, `⊤`, or the supremum of a nonempty
subfamily `F ⊆ B`. -/
lemma mem_nsTopologyByBaseFinset_iff {B : Finset (SVNSet U)} {V : SVNSet U} :
    V ∈ nsTopologyByBaseFinset B ↔
      V = ⊥ ∨ V = ⊤ ∨ ∃ F : Finset (SVNSet U), F ≠ ∅ ∧ F ⊆ B ∧ F.sup id = V := by
  classical
  unfold nsTopologyByBaseFinset
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, ne_eq, Finset.mem_powerset]
  constructor
  · rintro (rfl | rfl | ⟨F, ⟨hFne, hFB⟩, hV⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨F, hFne, hFB, hV⟩)
  · rintro (rfl | rfl | ⟨F, hFne, hFB, hV⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨F, ⟨hFne, hFB⟩, hV⟩)

/-- Characterization of `(↑(nsTopologyByBaseFinset B) : Set (SVNSet U))` as `⊤` together with all
arbitrary neutrosophic unions `sSup A` of subfamilies `A ⊆ ↑B`. -/
theorem coe_nsTopologyByBaseFinset_eq_insert_top_sSup (B : Finset (SVNSet U)) :
    (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) =
      insert (⊤ : SVNSet U) { V | ∃ A ⊆ (↑B : Set (SVNSet U)), V = sSup A } := by
  classical
  ext V
  simp only [Finset.mem_coe, mem_nsTopologyByBaseFinset_iff, Set.mem_insert_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl | ⟨F, _, hFB, rfl⟩)
    · right; exact ⟨∅, Set.empty_subset _, by simp⟩
    · left; rfl
    · right
      refine ⟨(↑F : Set (SVNSet U)), Finset.coe_subset.mpr hFB, ?_⟩
      rw [Finset.sup_eq_iSup, sSup_eq_iSup]
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
      · exact le_iSup₂ (f := fun y (_ : y ∈ (↑F : Set (SVNSet U))) ↦ y) x (Finset.mem_coe.mpr hx)
      · exact le_iSup₂ (f := fun y (_ : y ∈ F) ↦ y) x (Finset.mem_coe.mp hx)
  · rintro (rfl | ⟨A, hAB, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · have hAfin : A.Finite := Set.Finite.subset B.finite_toSet hAB
      let F : Finset (SVNSet U) := hAfin.toFinset
      have hFB : F ⊆ B := fun x hx ↦
        Finset.mem_coe.mp (hAB ((Set.Finite.mem_toFinset hAfin).mp hx))
      by_cases hF : F = ∅
      · left
        have hA : A = ∅ := by
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          have hxF : x ∈ F := (Set.Finite.mem_toFinset hAfin).mpr hx
          rw [hF] at hxF
          exact Finset.notMem_empty x hxF
        simp [hA]
      · right; right
        refine ⟨F, hF, hFB, ?_⟩
        rw [Finset.sup_eq_iSup, sSup_eq_iSup]
        refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
        · exact le_iSup₂ (f := fun y (_ : y ∈ A) ↦ y) x ((Set.Finite.mem_toFinset hAfin).mp hx)
        · exact le_iSup₂ (f := fun y (_ : y ∈ F) ↦ y) x ((Set.Finite.mem_toFinset hAfin).mpr hx)

/-- Every element of `B` belongs to `nsTopologyByBaseFinset B`. -/
theorem subset_coe_nsTopologyByBaseFinset (B : Finset (SVNSet U)) :
    (↑B : Set (SVNSet U)) ⊆ (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) := by
  intro V hV
  rw [coe_nsTopologyByBaseFinset_eq_insert_top_sSup]
  right
  exact ⟨{V}, Set.singleton_subset_iff.mpr hV, by simp⟩

/-- `nsTopologyByBaseFinset B` is closed under arbitrary neutrosophic unions `sSup`. -/
theorem sSup_mem_coe_nsTopologyByBaseFinset {B : Finset (SVNSet U)}
    {M : Set (SVNSet U)} (hM : M ⊆ (↑(nsTopologyByBaseFinset B) : Set (SVNSet U))) :
    sSup M ∈ (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) := by
  rw [coe_nsTopologyByBaseFinset_eq_insert_top_sSup] at hM ⊢
  by_cases hTop : (⊤ : SVNSet U) ∈ M
  · left
    exact le_antisymm le_top (le_sSup hTop)
  · right
    have hM' : ∀ V ∈ M, ∃ A ⊆ (↑B : Set (SVNSet U)), V = sSup A := by
      intro V hV
      rcases hM hV with rfl | hVA
      · exact (hTop hV).elim
      · exact hVA
    choose A hAsub hAeq using fun V (hV : V ∈ M) ↦ hM' V hV
    refine ⟨⋃ V : M, A V.1 V.2, Set.iUnion_subset fun V ↦ hAsub V.1 V.2, ?_⟩
    refine le_antisymm (sSup_le fun V hV ↦ ?_) (sSup_le fun X hX ↦ ?_)
    · rw [hAeq V hV]
      exact sSup_le_sSup (Set.subset_iUnion (fun W : M ↦ A W.1 W.2) ⟨V, hV⟩)
    · rcases Set.mem_iUnion.mp hX with ⟨⟨V, hV⟩, hXV⟩
      calc
        X ≤ sSup (A V hV) := le_sSup hXV
        _ = V := (hAeq V hV).symm
        _ ≤ sSup M := le_sSup hV

/-- Soundness of `nsTopologyByBaseFinset` (`NSfamily.getNSTopologyByBase`) on any finite
neutrosophic basis `B` of a neutrosophic topology `Tau`: `nsTopologyByBaseFinset B` recovers `Tau`
exactly. -/
theorem coe_nsTopologyByBaseFinset_eq_of_isNeutrosophicBase
    {Tau : Set (SVNSet U)} {B : Finset (SVNSet U)}
    (hTau : IsNeutrosophicTopology Tau)
    (hBase : IsNeutrosophicBase Tau (↑B : Set (SVNSet U))) :
    (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) = Tau := by
  rw [coe_nsTopologyByBaseFinset_eq_insert_top_sSup]
  rcases isNeutrosophicBase_iff.mp hBase with ⟨hBsub, hBgen⟩
  ext V
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨A, hAB, rfl⟩)
    · exact hTau.absolute_mem
    · exact hTau.sSup_mem A (hAB.trans hBsub)
  · intro hV
    exact Or.inr (hBgen V hV)

/-- Soundness of `nsTopologyByBaseFinset` against `generatedTopology`: for any finite neutrosophic
basis `B` of a neutrosophic topology `Tau`, `nsTopologyByBaseFinset B` equals
`generatedTopology (↑B)`. -/
theorem coe_nsTopologyByBaseFinset_eq_generatedTopology_of_isNeutrosophicBase
    {Tau : Set (SVNSet U)} {B : Finset (SVNSet U)}
    (hTau : IsNeutrosophicTopology Tau)
    (hBase : IsNeutrosophicBase Tau (↑B : Set (SVNSet U))) :
    (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) =
      generatedTopology (↑B : Set (SVNSet U)) := by
  rw [coe_nsTopologyByBaseFinset_eq_of_isNeutrosophicBase hTau hBase]
  rcases isNeutrosophicBase_iff.mp hBase with ⟨hBsub, hBgen⟩
  refine Set.Subset.antisymm ?_ ((generatedTopology_subset_iff hTau).mpr hBsub)
  intro V hV
  rcases hBgen V hV with ⟨A, hAB, rfl⟩
  exact (isNeutrosophicTopology_generatedTopology _).sSup_mem A
    (hAB.trans (subset_generatedTopology _))

/-- Exact necessary and sufficient condition for `nsTopologyByBaseFinset B` on an arbitrary finite
family `B` to equal `generatedTopology (↑B)`: pairwise neutrosophic intersections of elements of `B`
belong to `nsTopologyByBaseFinset B`. -/
theorem coe_nsTopologyByBaseFinset_eq_generatedTopology_iff (B : Finset (SVNSet U)) :
    (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) =
        generatedTopology (↑B : Set (SVNSet U)) ↔
      ∀ U₁ ∈ B, ∀ U₂ ∈ B, U₁ ⊓ U₂ ∈ (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) := by
  constructor
  · intro hEq U₁ hU₁ U₂ hU₂
    rw [hEq]
    exact (isNeutrosophicTopology_generatedTopology _).inf_mem
      U₁ (subset_generatedTopology _ (Finset.mem_coe.mpr hU₁))
      U₂ (subset_generatedTopology _ (Finset.mem_coe.mpr hU₂))
  · intro hB
    have hT : IsNeutrosophicTopology (↑(nsTopologyByBaseFinset B) : Set (SVNSet U)) := by
      refine
        { empty_mem := Finset.mem_coe.mpr (mem_nsTopologyByBaseFinset_iff.mpr (Or.inl rfl))
          absolute_mem := Finset.mem_coe.mpr
            (mem_nsTopologyByBaseFinset_iff.mpr (Or.inr (Or.inl rfl)))
          sSup_mem := fun M hM ↦ sSup_mem_coe_nsTopologyByBaseFinset hM
          inf_mem := ?_ }
      intro V₁ hV₁ V₂ hV₂
      have hV₁' := hV₁
      have hV₂' := hV₂
      rw [coe_nsTopologyByBaseFinset_eq_insert_top_sSup] at hV₁' hV₂'
      rcases hV₁' with rfl | ⟨A₁, hA₁, rfl⟩
      · simpa only [top_inf_eq] using hV₂
      · rcases hV₂' with rfl | ⟨A₂, hA₂, rfl⟩
        · simpa only [inf_top_eq] using hV₁
        · have heq : sSup A₁ ⊓ sSup A₂ =
              sSup { W | ∃ U₁ ∈ A₁, ∃ U₂ ∈ A₂, W = U₁ ⊓ U₂ } := by
            rw [SVNSet.sSup_inf_eq]
            refine le_antisymm
              (iSup₂_le fun U₁ hU₁ ↦ ?_)
              (sSup_le fun W ⟨U₁, hU₁, U₂, hU₂, hW⟩ ↦ ?_)
            · rw [SVNSet.inf_sSup_eq]
              exact iSup₂_le fun U₂ hU₂ ↦ le_sSup ⟨U₁, hU₁, U₂, hU₂, rfl⟩
            · rw [hW]
              calc
                U₁ ⊓ U₂ ≤ U₁ ⊓ sSup A₂ := inf_le_inf_left U₁ (le_sSup hU₂)
                _ ≤ ⨆ U₁' ∈ A₁, U₁' ⊓ sSup A₂ :=
                  le_iSup₂ (f := fun U₁' _ ↦ U₁' ⊓ sSup A₂) U₁ hU₁
          rw [heq]
          refine sSup_mem_coe_nsTopologyByBaseFinset ?_
          rintro W ⟨U₁, hU₁, U₂, hU₂, rfl⟩
          exact hB U₁ (Finset.mem_coe.mp (hA₁ hU₁)) U₂ (Finset.mem_coe.mp (hA₂ hU₂))
    refine Set.Subset.antisymm ?_ ((generatedTopology_subset_iff hT).mpr
      (subset_coe_nsTopologyByBaseFinset B))
    intro V hV
    rw [coe_nsTopologyByBaseFinset_eq_insert_top_sSup] at hV
    rcases hV with rfl | ⟨A, hAB, rfl⟩
    · exact (isNeutrosophicTopology_generatedTopology _).absolute_mem
    · exact (isNeutrosophicTopology_generatedTopology _).sSup_mem A
        (hAB.trans (subset_generatedTopology _))

/-- Finite neutrosophic topology generated from a finite subbasis `S`
(`NSfamily.getNSTopologyBySubBase`). -/
noncomputable def nsTopologyBySubBaseFinset (S : Finset (SVNSet U)) : Finset (SVNSet U) :=
  nsTopologyByBaseFinset (nsBaseFinset S)

/-- Unfolding equation for `nsTopologyBySubBaseFinset S`. -/
lemma nsTopologyBySubBaseFinset_def (S : Finset (SVNSet U)) :
    nsTopologyBySubBaseFinset S = nsTopologyByBaseFinset (nsBaseFinset S) := by
  unfold nsTopologyBySubBaseFinset
  rfl

/-- Soundness of `nsTopologyBySubBaseFinset`: for any finite family `S` of single-valued
neutrosophic sets over `U`, `nsTopologyBySubBaseFinset S` equals `generatedTopology (↑S)`. -/
theorem coe_nsTopologyBySubBaseFinset_eq_generatedTopology (S : Finset (SVNSet U)) :
    (↑(nsTopologyBySubBaseFinset S) : Set (SVNSet U)) =
      generatedTopology (↑S : Set (SVNSet U)) := by
  rw [nsTopologyBySubBaseFinset_def]
  have hclosed : ∀ U₁ ∈ nsBaseFinset S, ∀ U₂ ∈ nsBaseFinset S,
      U₁ ⊓ U₂ ∈ (↑(nsTopologyByBaseFinset (nsBaseFinset S)) : Set (SVNSet U)) := by
    intro U₁ hU₁ U₂ hU₂
    have h₁ : U₁ ∈ finiteIntersections (↑S : Set (SVNSet U)) := by
      rw [← coe_insert_top_nsBaseFinset]
      exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hU₁)
    have h₂ : U₂ ∈ finiteIntersections (↑S : Set (SVNSet U)) := by
      rw [← coe_insert_top_nsBaseFinset]
      exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hU₂)
    have h₁₂ : U₁ ⊓ U₂ ∈ insert (⊤ : SVNSet U) (↑(nsBaseFinset S) : Set (SVNSet U)) := by
      rw [coe_insert_top_nsBaseFinset]
      exact inf_mem_finiteIntersections h₁ h₂
    rcases h₁₂ with htop | hmem
    · rw [htop]
      exact Finset.mem_coe.mpr (mem_nsTopologyByBaseFinset_iff.mpr (Or.inr (Or.inl rfl)))
    · exact subset_coe_nsTopologyByBaseFinset _ hmem
  rw [(coe_nsTopologyByBaseFinset_eq_generatedTopology_iff (nsBaseFinset S)).mpr hclosed]
  have hgen : generatedTopology (↑(nsBaseFinset S) : Set (SVNSet U)) =
      generatedTopology (insert (⊤ : SVNSet U) (↑(nsBaseFinset S) : Set (SVNSet U))) := by
    refine Set.Subset.antisymm (generatedTopology_mono (Set.subset_insert _ _)) ?_
    refine (generatedTopology_subset_iff (isNeutrosophicTopology_generatedTopology _)).mpr ?_
    rintro X (rfl | hX')
    · exact (isNeutrosophicTopology_generatedTopology _).absolute_mem
    · exact subset_generatedTopology _ hX'
  rw [hgen, coe_insert_top_nsBaseFinset, generatedTopology_finiteIntersections_eq]

/-- The finite family `nsTopologyBySubBaseFinset S` forms a neutrosophic topology. -/
theorem isNeutrosophicTopology_nsTopologyBySubBaseFinset (S : Finset (SVNSet U)) :
    IsNeutrosophicTopology (↑(nsTopologyBySubBaseFinset S) : Set (SVNSet U)) := by
  rw [coe_nsTopologyBySubBaseFinset_eq_generatedTopology]
  exact isNeutrosophicTopology_generatedTopology _

end FiniteNSFamily

section FiniteCharacterization

variable {U : Type u}

/-- Equivalence characterizing when a finite family `Tau` forms a neutrosophic topology
(`NSfamily.isNeutrosophicTopology`). -/
theorem isFiniteNeutrosophicTopology_iff (Tau : Finset (SVNSet U)) :
    IsNeutrosophicTopology (↑Tau : Set (SVNSet U)) ↔
      (⊥ : SVNSet U) ∈ Tau ∧ (⊤ : SVNSet U) ∈ Tau ∧
        (∀ V₁ ∈ Tau, ∀ V₂ ∈ Tau, V₁ ⊔ V₂ ∈ Tau) ∧
        (∀ V₁ ∈ Tau, ∀ V₂ ∈ Tau, V₁ ⊓ V₂ ∈ Tau) := by
  classical
  constructor
  · intro h
    refine ⟨Finset.mem_coe.mp h.empty_mem, Finset.mem_coe.mp h.absolute_mem, ?_, ?_⟩
    · intro V₁ hV₁ V₂ hV₂
      have hsub : ({V₁, V₂} : Set (SVNSet U)) ⊆ (↑Tau : Set (SVNSet U)) := by
        intro x hx
        rcases hx with rfl | hx'
        · exact Finset.mem_coe.mpr hV₁
        · rw [Set.mem_singleton_iff] at hx'
          rw [hx']
          exact Finset.mem_coe.mpr hV₂
      have hsup : sSup ({V₁, V₂} : Set (SVNSet U)) = V₁ ⊔ V₂ := sSup_pair
      exact Finset.mem_coe.mp (hsup ▸ h.sSup_mem {V₁, V₂} hsub)
    · intro V₁ hV₁ V₂ hV₂
      exact Finset.mem_coe.mp (h.inf_mem V₁ (Finset.mem_coe.mpr hV₁) V₂ (Finset.mem_coe.mpr hV₂))
  · rintro ⟨hbot, htop, hsup, hinf⟩
    refine
      { empty_mem := Finset.mem_coe.mpr hbot
        absolute_mem := Finset.mem_coe.mpr htop
        sSup_mem := ?_
        inf_mem := fun V₁ hV₁ V₂ hV₂ ↦
          Finset.mem_coe.mpr (hinf V₁ (Finset.mem_coe.mp hV₁) V₂ (Finset.mem_coe.mp hV₂)) }
    intro A hA
    have hAfin : A.Finite := Set.Finite.subset Tau.finite_toSet hA
    let F : Finset (SVNSet U) := hAfin.toFinset
    have hFTau : F ⊆ Tau := fun x hx ↦
      Finset.mem_coe.mp (hA ((Set.Finite.mem_toFinset hAfin).mp hx))
    have hsSup : sSup A = F.sup id := by
      rw [Finset.sup_eq_iSup, sSup_eq_iSup]
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
      · exact le_iSup₂ (f := fun y (_ : y ∈ F) ↦ y) x ((Set.Finite.mem_toFinset hAfin).mpr hx)
      · exact le_iSup₂ (f := fun y (_ : y ∈ A) ↦ y) x ((Set.Finite.mem_toFinset hAfin).mp hx)
    rw [hsSup]
    revert hFTau
    induction F using Finset.induction_on with
    | empty =>
      intro _
      simpa using hbot
    | @insert a F ha ih =>
      intro hFTau
      rw [Finset.sup_insert]
      apply hsup
      · exact hFTau (Finset.mem_insert_self a F)
      · exact ih (fun x hx ↦ hFTau (Finset.mem_insert_of_mem hx))

end FiniteCharacterization

section WorkedExample

private def mkThreeSVNSet
    (p₀ p₁ p₂ : unitInterval × unitInterval × unitInterval) : SVNSet (Fin 3) where
  mem i := match i with
    | ⟨0, _⟩ => p₀.1
    | ⟨1, _⟩ => p₁.1
    | ⟨2, _⟩ => p₂.1
  indet i := match i with
    | ⟨0, _⟩ => p₀.2.1
    | ⟨1, _⟩ => p₁.2.1
    | ⟨2, _⟩ => p₂.2.1
  nonMem i := match i with
    | ⟨0, _⟩ => p₀.2.2
    | ⟨1, _⟩ => p₁.2.2
    | ⟨2, _⟩ => p₂.2.2

/-- First subbasis set `B₁` in the paper's three-element universe example (`U = {1, 2, 3}`):
`⟨(0.2, 0.4, 0.3), (0.6, 0.1, 0.1), (0.4, 0.6, 0.3)⟩`. -/
noncomputable def exampleSubbaseSet₁ : SVNSet (Fin 3) :=
  mkThreeSVNSet
    (⟨2 / 10, by norm_num, by norm_num⟩, ⟨4 / 10, by norm_num, by norm_num⟩,
      ⟨3 / 10, by norm_num, by norm_num⟩)
    (⟨6 / 10, by norm_num, by norm_num⟩, ⟨1 / 10, by norm_num, by norm_num⟩,
      ⟨1 / 10, by norm_num, by norm_num⟩)
    (⟨4 / 10, by norm_num, by norm_num⟩, ⟨6 / 10, by norm_num, by norm_num⟩,
      ⟨3 / 10, by norm_num, by norm_num⟩)

/-- Second subbasis set `B₂` in the paper's three-element universe example (`U = {1, 2, 3}`):
`⟨(0.3, 0.2, 0.9), (0.6, 0.5, 0.3), (0.2, 0.3, 0.8)⟩`. -/
noncomputable def exampleSubbaseSet₂ : SVNSet (Fin 3) :=
  mkThreeSVNSet
    (⟨3 / 10, by norm_num, by norm_num⟩, ⟨2 / 10, by norm_num, by norm_num⟩,
      ⟨9 / 10, by norm_num, by norm_num⟩)
    (⟨6 / 10, by norm_num, by norm_num⟩, ⟨5 / 10, by norm_num, by norm_num⟩,
      ⟨3 / 10, by norm_num, by norm_num⟩)
    (⟨2 / 10, by norm_num, by norm_num⟩, ⟨3 / 10, by norm_num, by norm_num⟩,
      ⟨8 / 10, by norm_num, by norm_num⟩)

/-- Finite subbasis `{B₁, B₂}` in the paper's three-element universe example (`U = {1, 2, 3}`). -/
noncomputable def exampleSubbase : Finset (SVNSet (Fin 3)) := by
  classical
  exact {exampleSubbaseSet₁, exampleSubbaseSet₂}

/-- Explicit roster of `nsBaseFinset exampleSubbase`: `{B₁, B₂, B₁ ⊓ B₂}` (without `⊤`). -/
theorem nsBaseFinset_exampleSubbase_eq :
    (↑(nsBaseFinset exampleSubbase) : Set (SVNSet (Fin 3))) =
      {exampleSubbaseSet₁, exampleSubbaseSet₂, exampleSubbaseSet₁ ⊓ exampleSubbaseSet₂} := by
  classical
  ext X
  simp only [Finset.mem_coe, mem_nsBaseFinset_iff, exampleSubbase, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨F, hFne, hFsub, rfl⟩
    have hsub2 : ∀ y ∈ F, y = exampleSubbaseSet₁ ∨ y = exampleSubbaseSet₂ := by
      intro y hy
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hFsub hy
    have hcases : F = {exampleSubbaseSet₁} ∨ F = {exampleSubbaseSet₂} ∨
        F = {exampleSubbaseSet₁, exampleSubbaseSet₂} := by
      by_cases h₁ : exampleSubbaseSet₁ ∈ F <;> by_cases h₂ : exampleSubbaseSet₂ ∈ F
      · right; right
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hy ↦ hsub2 y hy, by rintro (rfl | rfl) <;> assumption⟩
      · left
        ext y; simp only [Finset.mem_singleton]
        exact ⟨fun hy ↦ (hsub2 y hy).resolve_right (fun hy₂ ↦ h₂ (hy₂ ▸ hy)),
          fun hy ↦ hy ▸ h₁⟩
      · right; left
        ext y; simp only [Finset.mem_singleton]
        exact ⟨fun hy ↦ (hsub2 y hy).resolve_left (fun hy₁ ↦ h₁ (hy₁ ▸ hy)),
          fun hy ↦ hy ▸ h₂⟩
      · exfalso
        apply hFne
        ext y; simp only [Finset.notMem_empty, iff_false]
        intro hy
        rcases hsub2 y hy with rfl | rfl <;> contradiction
    rcases hcases with rfl | rfl | rfl
    · left; simp
    · right; left; simp
    · right; right; simp [Finset.inf_insert]
  · rintro (rfl | rfl | rfl)
    · exact ⟨{exampleSubbaseSet₁}, Finset.singleton_ne_empty _, by simp, by simp⟩
    · exact ⟨{exampleSubbaseSet₂}, Finset.singleton_ne_empty _, by simp, by simp⟩
    · exact ⟨{exampleSubbaseSet₁, exampleSubbaseSet₂}, Finset.insert_ne_empty _ _, le_rfl,
        by simp [Finset.inf_insert]⟩

/-- Counterexample documenting the `README.md#formalization-notes` note on `NSfamily.getNSBase`:
because `nsBaseFinset`
iterates only over nonempty subfamilies and omits `⊤`, `nsBaseFinset exampleSubbase` is not a
neutrosophic basis (`IsNeutrosophicBase`) for `generatedTopology ↑exampleSubbase`, whereas
`insert ⊤ ↑(nsBaseFinset exampleSubbase) = finiteIntersections ↑exampleSubbase` is. -/
theorem not_isNeutrosophicBase_nsBaseFinset_exampleSubbase :
    ¬ IsNeutrosophicBase
      (generatedTopology (↑exampleSubbase : Set (SVNSet (Fin 3))))
      (↑(nsBaseFinset exampleSubbase) : Set (SVNSet (Fin 3))) := by
  intro hBase
  rcases isNeutrosophicBase_iff.mp hBase with ⟨_, hGen⟩
  rcases hGen ⊤ (isNeutrosophicTopology_generatedTopology _).absolute_mem with ⟨A, hAsub, hTopEq⟩
  rw [nsBaseFinset_exampleSubbase_eq] at hAsub
  have hle : (sSup A).mem 0 ≤ exampleSubbaseSet₂.mem 0 := by
    refine sSup_le ?_
    rintro _ ⟨X, hXA, rfl⟩
    rcases hAsub hXA with rfl | rfl | rfl
    · change (2 / 10 : ℝ) ≤ 3 / 10
      norm_num
    · exact le_rfl
    · exact inf_le_right
  rw [← hTopEq] at hle
  change (1 : ℝ) ≤ 3 / 10 at hle
  norm_num at hle

/-- The finite neutrosophic topology generated from `{B₁, B₂}` over `Fin 3` is a valid
neutrosophic topology. -/
theorem exampleSubbase_isNeutrosophicTopology :
    IsNeutrosophicTopology
      (↑(nsTopologyBySubBaseFinset exampleSubbase) : Set (SVNSet (Fin 3))) :=
  isNeutrosophicTopology_nsTopologyBySubBaseFinset exampleSubbase

/-- The neutrosophic topology generated from `{B₁, B₂}` over `Fin 3` consists of the six open sets
`{⊥, ⊤, B₁, B₂, B₁ ⊓ B₂, B₁ ⊔ B₂}` computed in Section 3. -/
theorem exampleSubbase_topology_eq :
    (↑(nsTopologyBySubBaseFinset exampleSubbase) : Set (SVNSet (Fin 3))) =
      {⊥, ⊤, exampleSubbaseSet₁, exampleSubbaseSet₂,
        exampleSubbaseSet₁ ⊓ exampleSubbaseSet₂, exampleSubbaseSet₁ ⊔ exampleSubbaseSet₂} := by
  classical
  have hBase : nsBaseFinset exampleSubbase =
      {exampleSubbaseSet₁, exampleSubbaseSet₂, exampleSubbaseSet₁ ⊓ exampleSubbaseSet₂} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_insert, Finset.coe_singleton] using nsBaseFinset_exampleSubbase_eq
  rw [nsTopologyBySubBaseFinset_def, hBase]
  ext V
  simp only [Finset.mem_coe, mem_nsTopologyByBaseFinset_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | ⟨F, hFne, hFsub, rfl⟩)
    · left; rfl
    · right; left; rfl
    · have hsub3 : ∀ x ∈ F, x = exampleSubbaseSet₁ ∨ x = exampleSubbaseSet₂ ∨
          x = exampleSubbaseSet₁ ⊓ exampleSubbaseSet₂ := by
        intro x hx
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hFsub hx
      let b₁ := exampleSubbaseSet₁
      let b₂ := exampleSubbaseSet₂
      let b₁₂ := exampleSubbaseSet₁ ⊓ exampleSubbaseSet₂
      by_cases h₁ : b₁ ∈ F <;> by_cases h₂ : b₂ ∈ F
      · right; right; right; right; right
        refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) (sup_le ?_ ?_)
        · rcases hsub3 x hx with rfl | rfl | rfl
          · exact le_sup_left
          · exact le_sup_right
          · exact inf_le_left.trans le_sup_left
        · exact Finset.le_sup (f := id) h₁
        · exact Finset.le_sup (f := id) h₂
      · right; right; left
        refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) (Finset.le_sup (f := id) h₁)
        rcases hsub3 x hx with rfl | rfl | rfl
        · exact le_rfl
        · exact (h₂ hx).elim
        · exact inf_le_left
      · right; right; right; left
        refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) (Finset.le_sup (f := id) h₂)
        rcases hsub3 x hx with rfl | rfl | rfl
        · exact (h₁ hx).elim
        · exact le_rfl
        · exact inf_le_right
      · have h₃ : b₁₂ ∈ F := by
          rcases Finset.nonempty_iff_ne_empty.mpr hFne with ⟨x, hx⟩
          rcases hsub3 x hx with rfl | rfl | rfl
          · exact (h₁ hx).elim
          · exact (h₂ hx).elim
          · exact hx
        right; right; right; right; left
        refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) (Finset.le_sup (f := id) h₃)
        rcases hsub3 x hx with rfl | rfl | rfl
        · exact (h₁ hx).elim
        · exact (h₂ hx).elim
        · exact le_rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · left; rfl
    · right; left; rfl
    · right; right
      exact ⟨{exampleSubbaseSet₁}, Finset.singleton_ne_empty _, by simp, by simp⟩
    · right; right
      exact ⟨{exampleSubbaseSet₂}, Finset.singleton_ne_empty _, by simp, by simp⟩
    · right; right
      exact ⟨{exampleSubbaseSet₁ ⊓ exampleSubbaseSet₂}, Finset.singleton_ne_empty _,
        by simp, by simp⟩
    · right; right
      refine ⟨{exampleSubbaseSet₁, exampleSubbaseSet₂}, Finset.insert_ne_empty _ _, ?_,
        by simp [Finset.sup_insert]⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · left; rfl
      · right; left; rfl

/-- The neutrosophic topology generated from `{B₁, B₂}` over `Fin 3` has cardinality `6`, matching
the console output in Section 3. -/
theorem exampleSubbase_topology_card :
    (nsTopologyBySubBaseFinset exampleSubbase).card = 6 := by
  classical
  let s₁ := exampleSubbaseSet₁
  let s₂ := exampleSubbaseSet₂
  have hval_s₁_0 : (s₁.mem 0 : ℝ) = 2 / 10 := rfl
  have hval_s₂_0 : (s₂.mem 0 : ℝ) = 3 / 10 := rfl
  have hval_s₁_2 : (s₁.mem 2 : ℝ) = 4 / 10 := rfl
  have hval_s₂_2 : (s₂.mem 2 : ℝ) = 2 / 10 := rfl
  have hval_s₁_i0 : (s₁.indet 0 : ℝ) = 4 / 10 := rfl
  have hfinset : nsTopologyBySubBaseFinset exampleSubbase =
      {⊥, ⊤, s₁, s₂, s₁ ⊓ s₂, s₁ ⊔ s₂} := by
    apply Finset.coe_injective
    simpa [s₁, s₂] using exampleSubbase_topology_eq
  rw [hfinset]
  have hne_bot : ∀ X ∈ ({⊤, s₁, s₂, s₁ ⊓ s₂, s₁ ⊔ s₂} : Finset (SVNSet (Fin 3))),
      (⊥ : SVNSet (Fin 3)) ≠ X := by
    intro X hX h
    have hm : ((⊥ : SVNSet (Fin 3)).mem 0 : ℝ) = (X.mem 0 : ℝ) := congrArg (fun Y ↦ (Y.mem 0 : ℝ)) h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl
    · change (0 : ℝ) = 1 at hm; norm_num at hm
    · change (0 : ℝ) = 2 / 10 at hm; norm_num at hm
    · change (0 : ℝ) = 3 / 10 at hm; norm_num at hm
    · have h1 : ((s₁ ⊓ s₂).mem 0 : ℝ) = min (2 / 10 : ℝ) (3 / 10) := rfl
      change (0 : ℝ) = ((s₁ ⊓ s₂).mem 0 : ℝ) at hm; rw [h1] at hm; norm_num at hm
    · have h1 : ((s₁ ⊔ s₂).mem 0 : ℝ) = max (2 / 10 : ℝ) (3 / 10) := rfl
      change (0 : ℝ) = ((s₁ ⊔ s₂).mem 0 : ℝ) at hm; rw [h1] at hm; norm_num at hm
  have hne_top : ∀ X ∈ ({s₁, s₂, s₁ ⊓ s₂, s₁ ⊔ s₂} : Finset (SVNSet (Fin 3))),
      (⊤ : SVNSet (Fin 3)) ≠ X := by
    intro X hX h
    have hm : ((⊤ : SVNSet (Fin 3)).mem 0 : ℝ) = (X.mem 0 : ℝ) := congrArg (fun Y ↦ (Y.mem 0 : ℝ)) h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · change (1 : ℝ) = 2 / 10 at hm; norm_num at hm
    · change (1 : ℝ) = 3 / 10 at hm; norm_num at hm
    · have h1 : ((s₁ ⊓ s₂).mem 0 : ℝ) = min (2 / 10 : ℝ) (3 / 10) := rfl
      change (1 : ℝ) = ((s₁ ⊓ s₂).mem 0 : ℝ) at hm; rw [h1] at hm; norm_num at hm
    · have h1 : ((s₁ ⊔ s₂).mem 0 : ℝ) = max (2 / 10 : ℝ) (3 / 10) := rfl
      change (1 : ℝ) = ((s₁ ⊔ s₂).mem 0 : ℝ) at hm; rw [h1] at hm; norm_num at hm
  have hne_s₁ : ∀ X ∈ ({s₂, s₁ ⊓ s₂, s₁ ⊔ s₂} : Finset (SVNSet (Fin 3))), s₁ ≠ X := by
    intro X hX h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · have hm : (s₁.mem 0 : ℝ) = (s₂.mem 0 : ℝ) := congrArg (fun Y ↦ (Y.mem 0 : ℝ)) h
      rw [hval_s₁_0, hval_s₂_0] at hm; norm_num at hm
    · have hi : (s₁.indet 0 : ℝ) = ((s₁ ⊓ s₂).indet 0 : ℝ) :=
        congrArg (fun Y ↦ (Y.indet 0 : ℝ)) h
      have h1 : ((s₁ ⊓ s₂).indet 0 : ℝ) = min (4 / 10 : ℝ) (2 / 10) := rfl
      rw [hval_s₁_i0, h1] at hi; norm_num at hi
    · have hm : (s₁.mem 0 : ℝ) = ((s₁ ⊔ s₂).mem 0 : ℝ) := congrArg (fun Y ↦ (Y.mem 0 : ℝ)) h
      have h1 : ((s₁ ⊔ s₂).mem 0 : ℝ) = max (2 / 10 : ℝ) (3 / 10) := rfl
      rw [hval_s₁_0, h1] at hm; norm_num at hm
  have hne_s₂ : ∀ X ∈ ({s₁ ⊓ s₂, s₁ ⊔ s₂} : Finset (SVNSet (Fin 3))), s₂ ≠ X := by
    intro X hX h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · have hm : (s₂.mem 0 : ℝ) = ((s₁ ⊓ s₂).mem 0 : ℝ) := congrArg (fun Y ↦ (Y.mem 0 : ℝ)) h
      have h1 : ((s₁ ⊓ s₂).mem 0 : ℝ) = min (2 / 10 : ℝ) (3 / 10) := rfl
      rw [hval_s₂_0, h1] at hm; norm_num at hm
    · have hm : (s₂.mem 2 : ℝ) = ((s₁ ⊔ s₂).mem 2 : ℝ) := congrArg (fun Y ↦ (Y.mem 2 : ℝ)) h
      have h1 : ((s₁ ⊔ s₂).mem 2 : ℝ) = max (4 / 10 : ℝ) (2 / 10) := rfl
      rw [hval_s₂_2, h1] at hm; norm_num at hm
  have hne_inf_sup : s₁ ⊓ s₂ ≠ s₁ ⊔ s₂ := by
    intro h
    have hm : ((s₁ ⊓ s₂).mem 0 : ℝ) = ((s₁ ⊔ s₂).mem 0 : ℝ) :=
      congrArg (fun Y ↦ (Y.mem 0 : ℝ)) h
    have h1 : ((s₁ ⊓ s₂).mem 0 : ℝ) = min (2 / 10 : ℝ) (3 / 10) := rfl
    have h2 : ((s₁ ⊔ s₂).mem 0 : ℝ) = max (2 / 10 : ℝ) (3 / 10) := rfl
    rw [h1, h2] at hm; norm_num at hm
  rw [Finset.card_insert_of_notMem (fun h ↦ hne_bot _ h rfl),
    Finset.card_insert_of_notMem (fun h ↦ hne_top _ h rfl),
    Finset.card_insert_of_notMem (fun h ↦ hne_s₁ _ h rfl),
    Finset.card_insert_of_notMem (fun h ↦ hne_s₂ _ h rfl),
    Finset.card_insert_of_notMem (fun h ↦ hne_inf_sup (Finset.mem_singleton.mp h)),
    Finset.card_singleton]

end WorkedExample

end Papers.arxiv_2412_00047
