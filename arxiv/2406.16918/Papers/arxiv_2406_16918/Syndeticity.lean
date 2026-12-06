module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Debnath, Sayan Goswami, Sourav Kanti
   Patra, "Dynamical characterization of central sets in adequate partial semigroups",
   arXiv:2406.16918v1, https://arxiv.org/abs/2406.16918. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.BetaSemigroup.DeltaSemigroup

/-!
# Combinatorial Characterization of Syndetic Sets in Adequate Partial Semigroups

This module formalizes the syndeticity notions and combinatorial characterization from Section 2 of
Debnath, Goswami, and Patra (`arXiv:2406.16918v1`):

1. **Preliminary syndeticity notions and McLeod's separation**: bridges to
   `PartialSemigroup.IsCSyndetic`,
   `PartialSemigroup.isCSyndetic_iff_delta_subset`, `PartialSemigroup.IsSyndetic`, and McLeod's
   separation witness
   `PartialSemigroup.exists_isAdequate_isCSyndetic_not_isSyndetic`.
2. **`ǎ`-syndetic sets (`IsASyndetic`)**: Definition 2.6 (`main.tex:274-276`), requiring that
   for every nonempty finite subset `G : Finset S` there exist a nonempty finite subset
   `H ⊆ sigma G` and a nonempty finite subset `K : Finset S` such that
   `sigma (H ∪ K) ⊆ ⋃ t ∈ H, leftPreimage t A` (formulated without `[DecidableEq S]` via
   `sigma H ∩ sigma K` and bridged to `sigma (H ∪ K)` in `isASyndetic_iff_sigma_union`).
3. **Combinatorial characterization of syndetic sets (`isASyndetic_iff_isSyndetic`)**: proves that
   in any adequate partial semigroup `S`, `IsASyndetic A ↔ PartialSemigroup.IsSyndetic A`, together
   with reusable finite-intersection-property (FIP) lemmas for `sigma` families.

## Main declarations

- `Papers.arxiv_2406_16918.IsASyndetic`, `Papers.arxiv_2406_16918.isASyndetic_def`,
  `Papers.arxiv_2406_16918.isASyndetic_iff`,
  `Papers.arxiv_2406_16918.isASyndetic_iff_sigma_union`.
- `Papers.arxiv_2406_16918.isASyndetic_iff_isSyndetic`,
  `Papers.arxiv_2406_16918.isASyndetic_iff_closure_inter_nonempty`.
- `Papers.arxiv_2406_16918.hasFiniteIntersectionProp_not_isASyndetic_family`,
  `Papers.arxiv_2406_16918.exists_delta_not_isASyndetic_witness`.

## Source correspondence

- `main.tex` (`arXiv:2406.16918v1`):
  - Definition 2.2 (`main.tex:256-258`) and Lemma 2.3 (`main.tex:261-263`):
    `PartialSemigroup.IsCSyndetic`, `PartialSemigroup.isCSyndetic_iff_delta_subset`
  - Definition 2.4 (`main.tex:265-267`) and Theorem 2.5 (`main.tex:269-271`):
    `PartialSemigroup.IsSyndetic`,
    `PartialSemigroup.isSyndetic_iff_closure_inter_nonempty`,
    `PartialSemigroup.exists_isAdequate_isCSyndetic_not_isSyndetic`
  - Definition 2.6 (`main.tex:274-276`): `Papers.arxiv_2406_16918.IsASyndetic`,
    `Papers.arxiv_2406_16918.isASyndetic_iff_sigma_union`
  - Theorem 2.7 (`main.tex:279-282`):
    `Papers.arxiv_2406_16918.isASyndetic_iff_isSyndetic`,
    `Papers.arxiv_2406_16918.isASyndetic_iff_closure_inter_nonempty`
-/

public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_2406_16918

section ASyndetic

variable {S : Type*} [PartialSemigroup S]

/-- A subset `A : Set S` of a partial semigroup `S` is *`ǎ`-syndetic* if for every nonempty finite
subset `G : Finset S`, there exist a nonempty finite subset `H : Finset S` contained in
`PartialSemigroup.sigma G` and a nonempty finite subset `K : Finset S` such that
`PartialSemigroup.sigma H ∩ PartialSemigroup.sigma K ⊆ ⋃ t ∈ H, PartialSemigroup.leftPreimage t A`.
-/
@[expose] def IsASyndetic (A : Set S) : Prop :=
  ∀ G : Finset S, G.Nonempty →
    ∃ H : Finset S, H.Nonempty ∧ (H : Set S) ⊆ PartialSemigroup.sigma G ∧
      ∃ K : Finset S, K.Nonempty ∧
        PartialSemigroup.sigma H ∩ PartialSemigroup.sigma K ⊆
          ⋃ t ∈ H, PartialSemigroup.leftPreimage t A

/-- Definitional unfolding of `IsASyndetic`. -/
theorem isASyndetic_def (A : Set S) :
    IsASyndetic A =
      (∀ G : Finset S, G.Nonempty →
        ∃ H : Finset S, H.Nonempty ∧ (H : Set S) ⊆ PartialSemigroup.sigma G ∧
          ∃ K : Finset S, K.Nonempty ∧
            PartialSemigroup.sigma H ∩ PartialSemigroup.sigma K ⊆
              ⋃ t ∈ H, PartialSemigroup.leftPreimage t A) := rfl

/-- Equivalence characterization of `IsASyndetic`. -/
@[simp, grind =]
theorem isASyndetic_iff {A : Set S} :
    IsASyndetic A ↔
      ∀ G : Finset S, G.Nonempty →
        ∃ H : Finset S, H.Nonempty ∧ (H : Set S) ⊆ PartialSemigroup.sigma G ∧
          ∃ K : Finset S, K.Nonempty ∧
            PartialSemigroup.sigma H ∩ PartialSemigroup.sigma K ⊆
              ⋃ t ∈ H, PartialSemigroup.leftPreimage t A := Iff.rfl

/-- Formulation of `IsASyndetic` using `PartialSemigroup.sigma (H ∪ K)` when `[DecidableEq S]`. -/
theorem isASyndetic_iff_sigma_union [DecidableEq S] {A : Set S} :
    IsASyndetic A ↔
      ∀ G : Finset S, G.Nonempty →
        ∃ H : Finset S, H.Nonempty ∧ (H : Set S) ⊆ PartialSemigroup.sigma G ∧
          ∃ K : Finset S, K.Nonempty ∧
            PartialSemigroup.sigma (H ∪ K) ⊆ ⋃ t ∈ H, PartialSemigroup.leftPreimage t A := by
  simp only [isASyndetic_iff, PartialSemigroup.sigma_union]

section Adequate

variable [PartialSemigroup.IsAdequate S]

/-- If `A` is not `ǎ`-syndetic, witnessed by a nonempty `G : Finset S` such that for all nonempty
`H ⊆ sigma G` and nonempty `K : Finset S` we have
`((sigma H ∩ sigma K) \ ⋃ t ∈ H, leftPreimage t A).Nonempty`, then the family
`{sigma H \ ⋃ t ∈ H, leftPreimage t A | H.Nonempty ∧ ↑H ⊆ sigma G} ∪ {sigma K | K.Nonempty}`
has the finite intersection property. -/
theorem hasFiniteIntersectionProp_not_isASyndetic_family {A : Set S} {G : Finset S}
    (hG : ∀ H : Finset S, H.Nonempty → (H : Set S) ⊆ PartialSemigroup.sigma G →
      ∀ K : Finset S, K.Nonempty →
        ((PartialSemigroup.sigma H ∩ PartialSemigroup.sigma K) \
          ⋃ t ∈ H, PartialSemigroup.leftPreimage t A).Nonempty) :
    ({B : Set S | ∃ H : Finset S, H.Nonempty ∧ (H : Set S) ⊆ PartialSemigroup.sigma G ∧
        B = PartialSemigroup.sigma H \ ⋃ t ∈ H, PartialSemigroup.leftPreimage t A} ∪
      {B : Set S | ∃ K : Finset S, K.Nonempty ∧
        B = PartialSemigroup.sigma K}).HasFiniteIntersectionProp := by
  classical
  have _ : Nonempty S := PartialSemigroup.IsAdequate.nonempty S
  let ℱ₁ : Set (Set S) :=
    {B : Set S | ∃ H : Finset S, H.Nonempty ∧ (H : Set S) ⊆ PartialSemigroup.sigma G ∧
      B = PartialSemigroup.sigma H \ ⋃ t ∈ H, PartialSemigroup.leftPreimage t A}
  let ℱ₂ : Set (Set S) :=
    {B : Set S | ∃ K : Finset S, K.Nonempty ∧ B = PartialSemigroup.sigma K}
  intro T _ hT
  let pickH : Set S → Finset S := fun B ↦
    if hB : B ∈ ℱ₁ then Classical.choose hB else ∅
  let pickK : Set S → Finset S := fun B ↦
    if hB : B ∈ ℱ₂ then Classical.choose hB else ∅
  let T₁ : Finset (Set S) := T.filter (· ∈ ℱ₁)
  let T₂ : Finset (Set S) := T.filter (· ∈ ℱ₂)
  obtain ⟨s₀, hs₀⟩ := PartialSemigroup.IsAdequate.sigma_nonempty G
  let H₀ : Finset S := if T₁.Nonempty then T₁.biUnion pickH else {s₀}
  let K₀ : Finset S := if T₂.Nonempty then T₂.biUnion pickK else {s₀}
  have hH₀ne : H₀.Nonempty := by
    dsimp only [H₀]
    split_ifs with hT₁
    · obtain ⟨B, hBT₁⟩ := hT₁
      have hB : B ∈ ℱ₁ := (Finset.mem_filter.mp hBT₁).2
      obtain ⟨hHne, _, _⟩ := Classical.choose_spec hB
      have hpick : pickH B = Classical.choose hB := by dsimp only [pickH]; split_ifs; rfl
      obtain ⟨t, ht⟩ := hHne
      exact ⟨t, Finset.mem_biUnion.mpr ⟨B, hBT₁, hpick ▸ ht⟩⟩
    · exact Finset.singleton_nonempty s₀
  have hH₀sub : (H₀ : Set S) ⊆ PartialSemigroup.sigma G := by
    dsimp only [H₀]
    split_ifs with hT₁
    · intro t ht
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ht) with ⟨B, hBT₁, htB⟩
      have hB : B ∈ ℱ₁ := (Finset.mem_filter.mp hBT₁).2
      obtain ⟨_, hHsub, _⟩ := Classical.choose_spec hB
      have hpick : pickH B = Classical.choose hB := by dsimp only [pickH]; split_ifs; rfl
      exact hHsub (hpick ▸ htB)
    · intro t ht
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at ht
      exact ht ▸ hs₀
  have hK₀ne : K₀.Nonempty := by
    dsimp only [K₀]
    split_ifs with hT₂
    · obtain ⟨B, hBT₂⟩ := hT₂
      have hB : B ∈ ℱ₂ := (Finset.mem_filter.mp hBT₂).2
      obtain ⟨hKne, _⟩ := Classical.choose_spec hB
      have hpick : pickK B = Classical.choose hB := by dsimp only [pickK]; split_ifs; rfl
      obtain ⟨t, ht⟩ := hKne
      exact ⟨t, Finset.mem_biUnion.mpr ⟨B, hBT₂, hpick ▸ ht⟩⟩
    · exact Finset.singleton_nonempty s₀
  obtain ⟨y, hyHK, hyU⟩ := hG H₀ hH₀ne hH₀sub K₀ hK₀ne
  refine ⟨y, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
  rcases hT hBT with hB₁ | hB₂
  · have hBT₁ : B ∈ T₁ := Finset.mem_filter.mpr ⟨hBT, hB₁⟩
    obtain ⟨_, _, hBeq⟩ := Classical.choose_spec hB₁
    have hpick : pickH B = Classical.choose hB₁ := by dsimp only [pickH]; split_ifs <;> rfl
    have hsub : Classical.choose hB₁ ⊆ H₀ := by
      dsimp only [H₀]
      split_ifs with hne
      · rw [← hpick]
        exact Finset.subset_biUnion_of_mem pickH hBT₁
      · exact absurd ⟨B, hBT₁⟩ hne
    rw [hBeq]
    refine ⟨PartialSemigroup.sigma_antitone hsub hyHK.1, fun hyi ↦ hyU ?_⟩
    exact Set.biUnion_subset_biUnion_left hsub hyi
  · have hBT₂ : B ∈ T₂ := Finset.mem_filter.mpr ⟨hBT, hB₂⟩
    obtain ⟨_, hBeq⟩ := Classical.choose_spec hB₂
    have hpick : pickK B = Classical.choose hB₂ := by dsimp only [pickK]; split_ifs <;> rfl
    have hsub : Classical.choose hB₂ ⊆ K₀ := by
      dsimp only [K₀]
      split_ifs with hne
      · rw [← hpick]
        exact Finset.subset_biUnion_of_mem pickK hBT₂
      · exact absurd ⟨B, hBT₂⟩ hne
    rw [hBeq]
    exact PartialSemigroup.sigma_antitone hsub hyHK.2

/-- Whenever `A : Set S` is not `ǎ`-syndetic in an adequate partial semigroup `S`, there exist a
nonempty `G : Finset S` and an ultrafilter `r : PartialSemigroup.delta S` such that for every
`x ∈ PartialSemigroup.sigma G`, `PartialSemigroup.leftPreimage x A ∉ r.1`. -/
theorem exists_delta_not_isASyndetic_witness {A : Set S} (hnot : ¬ IsASyndetic A) :
    ∃ (G : Finset S) (r : PartialSemigroup.delta S), G.Nonempty ∧
      ∀ x ∈ PartialSemigroup.sigma G, PartialSemigroup.leftPreimage x A ∉ r.1 := by
  classical
  have _ : Nonempty S := PartialSemigroup.IsAdequate.nonempty S
  rw [isASyndetic_iff] at hnot
  push Not at hnot
  obtain ⟨G, hGne, hG⟩ := hnot
  have hG' : ∀ H : Finset S, H.Nonempty → (H : Set S) ⊆ PartialSemigroup.sigma G →
      ∀ K : Finset S, K.Nonempty →
        ((PartialSemigroup.sigma H ∩ PartialSemigroup.sigma K) \
          ⋃ t ∈ H, PartialSemigroup.leftPreimage t A).Nonempty := by
    intro H hHne hHsub K hKne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hG H hHne hHsub K hKne hemp
  have hFIP := hasFiniteIntersectionProp_not_isASyndetic_family hG'
  obtain ⟨r₀, hr₀⟩ := Ultrafilter.exists_mem_of_hasFiniteIntersectionProp hFIP
  have hr_delta : r₀ ∈ PartialSemigroup.delta S := by
    intro x
    have hmem := hr₀ (PartialSemigroup.sigma {x})
      (Or.inr ⟨{x}, Finset.singleton_nonempty x, rfl⟩)
    rwa [PartialSemigroup.sigma_singleton] at hmem
  refine ⟨G, ⟨r₀, hr_delta⟩, hGne, fun x hxG hxA ↦ ?_⟩
  have hxsub : (({x} : Finset S) : Set S) ⊆ PartialSemigroup.sigma G := by simp [hxG]
  have hmem :=
    hr₀ (PartialSemigroup.sigma {x} \ ⋃ t ∈ ({x} : Finset S), PartialSemigroup.leftPreimage t A)
      (Or.inl ⟨{x}, Finset.singleton_nonempty x, hxsub, rfl⟩)
  simp only [PartialSemigroup.sigma_singleton, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    at hmem
  have hcompl : (PartialSemigroup.leftPreimage x A)ᶜ ∈ r₀ :=
    Filter.mem_of_superset hmem fun _ h ↦ h.2
  exact (Ultrafilter.compl_mem_iff_notMem.mp hcompl) hxA

/-- **Combinatorial characterization of syndetic sets**: in any adequate partial semigroup `S`, a
subset `A : Set S` is `ǎ`-syndetic if and only if it is (algebraically) syndetic. -/
theorem isASyndetic_iff_isSyndetic {A : Set S} :
    IsASyndetic A ↔ PartialSemigroup.IsSyndetic A := by
  classical
  have _ : Nonempty S := PartialSemigroup.IsAdequate.nonempty S
  constructor
  · intro hA L hL
    obtain ⟨p, hpL⟩ := hL.nonempty
    have ht_exists : ∀ G : Finset S, G.Nonempty →
        ∃ t ∈ PartialSemigroup.sigma G, PartialSemigroup.leftPreimage t A ∈ p.1 := by
      intro G hG
      obtain ⟨H, _, hHsub, K, _, hHKsub⟩ := hA G hG
      have hsigH : PartialSemigroup.sigma H ∈ p.1 := by
        rw [PartialSemigroup.sigma_def]
        exact (Filter.biInter_finset_mem H).mpr fun s _ ↦ p.2 s
      have hsigK : PartialSemigroup.sigma K ∈ p.1 := by
        rw [PartialSemigroup.sigma_def]
        exact (Filter.biInter_finset_mem K).mpr fun s _ ↦ p.2 s
      have hunion : (⋃ t ∈ H, PartialSemigroup.leftPreimage t A) ∈ p.1 :=
        Filter.mem_of_superset (Filter.inter_mem hsigH hsigK) hHKsub
      obtain ⟨t, htH, htp⟩ := (Ultrafilter.finite_biUnion_mem_iff H.finite_toSet).mp hunion
      exact ⟨t, hHsub htH, htp⟩
    let tOf : Finset S → S := fun G ↦
      if hG : G.Nonempty then Classical.choose (ht_exists G hG) else Classical.arbitrary S
    have htOf_spec : ∀ G : Finset S, G.Nonempty →
        tOf G ∈ PartialSemigroup.sigma G ∧ PartialSemigroup.leftPreimage (tOf G) A ∈ p.1 := by
      intro G hG
      dsimp only [tOf]
      split_ifs
      exact Classical.choose_spec (ht_exists G hG)
    let Tset : Set S := {s : S | ∃ G : Finset S, G.Nonempty ∧ s = tOf G}
    let ℱ₂ : Set (Set S) :=
      {B : Set S | ∃ G : Finset S, G.Nonempty ∧ B = PartialSemigroup.sigma G}
    let ℰ : Set (Set S) := {Tset} ∪ ℱ₂
    have hFIP : ℰ.HasFiniteIntersectionProp := by
      intro F _ hF
      let F₂ : Finset (Set S) := F.filter (· ∈ ℱ₂)
      let pickG : Set S → Finset S := fun B ↦
        if hB : B ∈ ℱ₂ then Classical.choose hB else ∅
      obtain ⟨s₀⟩ := ‹Nonempty S›
      let G₀ : Finset S := if F₂.Nonempty then F₂.biUnion pickG else {s₀}
      have hG₀ne : G₀.Nonempty := by
        dsimp only [G₀]
        split_ifs with hF₂
        · obtain ⟨B, hBF₂⟩ := hF₂
          have hB : B ∈ ℱ₂ := (Finset.mem_filter.mp hBF₂).2
          obtain ⟨hGne, _⟩ := Classical.choose_spec hB
          have hpick : pickG B = Classical.choose hB := by dsimp only [pickG]; split_ifs; rfl
          obtain ⟨g, hg⟩ := hGne
          exact ⟨g, Finset.mem_biUnion.mpr ⟨B, hBF₂, hpick ▸ hg⟩⟩
        · exact Finset.singleton_nonempty s₀
      refine ⟨tOf G₀, Set.mem_sInter.mpr fun B hBF ↦ ?_⟩
      rcases hF hBF with hB₁ | hB₂
      · rw [Set.mem_singleton_iff.mp hB₁]
        exact ⟨G₀, hG₀ne, rfl⟩
      · have hBF₂ : B ∈ F₂ := Finset.mem_filter.mpr ⟨hBF, hB₂⟩
        obtain ⟨_, hBeq⟩ := Classical.choose_spec hB₂
        have hpick : pickG B = Classical.choose hB₂ := by dsimp only [pickG]; split_ifs; rfl
        have hsub : Classical.choose hB₂ ⊆ G₀ := by
          dsimp only [G₀]
          split_ifs with hne
          · rw [← hpick]
            exact Finset.subset_biUnion_of_mem pickG hBF₂
          · exact absurd ⟨B, hBF₂⟩ hne
        rw [hBeq]
        exact PartialSemigroup.sigma_antitone hsub (htOf_spec G₀ hG₀ne).1
    obtain ⟨q₀, hq₀⟩ := Ultrafilter.exists_mem_of_hasFiniteIntersectionProp hFIP
    have hq_delta : q₀ ∈ PartialSemigroup.delta S := by
      intro x
      have hmem := hq₀ (PartialSemigroup.sigma {x})
        (Or.inr ⟨{x}, Finset.singleton_nonempty x, rfl⟩)
      rwa [PartialSemigroup.sigma_singleton] at hmem
    let q : PartialSemigroup.delta S := ⟨q₀, hq_delta⟩
    refine ⟨q * p, hL.mul_mem q hpL, ?_⟩
    rw [Set.mem_ofPred_eq, PartialSemigroup.mem_mul_delta_iff]
    refine Filter.mem_of_superset (hq₀ Tset (Or.inl rfl)) ?_
    rintro _ ⟨G, hGne, rfl⟩
    exact (htOf_spec G hGne).2
  · intro hsyn
    by_contra hnot
    obtain ⟨G, r, hGne, hrG⟩ := exists_delta_not_isASyndetic_witness hnot
    let Lr : Set (PartialSemigroup.delta S) := Set.range (fun q : PartialSemigroup.delta S ↦ q * r)
    have hLr : Semigroup.IsLeftIdeal (PartialSemigroup.delta S) Lr := by
      refine ⟨⟨r * r, r, rfl⟩, fun s _ ⟨q, hq⟩ ↦ ?_⟩
      rw [← hq, ← mul_assoc]
      exact ⟨s * q, rfl⟩
    obtain ⟨_, ⟨q, rfl⟩, hqrA⟩ := hsyn Lr hLr
    rw [Set.mem_ofPred_eq, PartialSemigroup.mem_mul_delta_iff] at hqrA
    have hsig : PartialSemigroup.sigma G ∈ q.1 := by
      rw [PartialSemigroup.sigma_def]
      exact (Filter.biInter_finset_mem G).mpr fun s _ ↦ q.2 s
    obtain ⟨x, hxA, hxG⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hqrA hsig)
    exact hrG x hxG hxA

/-- Characterization of `IsASyndetic` in terms of `closure (pure '' A)` meeting every left ideal
of `PartialSemigroup.delta S`. -/
theorem isASyndetic_iff_closure_inter_nonempty {A : Set S} :
    IsASyndetic A ↔
      ∀ L : Set (PartialSemigroup.delta S), Semigroup.IsLeftIdeal (PartialSemigroup.delta S) L →
        (Subtype.val '' L ∩ closure ((pure : S → Ultrafilter S) '' A)).Nonempty :=
  isASyndetic_iff_isSyndetic.trans PartialSemigroup.isSyndetic_iff_closure_inter_nonempty

end Adequate

end ASyndetic

end Papers.arxiv_2406_16918

end
