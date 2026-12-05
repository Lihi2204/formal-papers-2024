module

public import PaperLib.Topology.DomainTopology.OmegaWellFiltered
public import PaperLib.Topology.DomainTopology.Skula
public import Papers.arxiv_2409_01551.ForbiddenSubspaces

/-!
# The $\mathrm{strong}_*$ Topology and Characterization of $\omega$-Well-Filterification (Section 5)

This module formalizes Section 5 (Lemma 5.1, Theorem 5.2, Remark 5.3, and Theorem 5.4) of
Hualin Miao, Xiaodong Jia, Ao Shen, and Qingguo Li, *$\omega$-well-filtered spaces, revisited*
(`arXiv:2409.01551`).

Given a topological space $X$, a subset $A \subseteq X$ is *$\mathrm{strong}_*$-closed*
(`Papers.arxiv_2409_01551.IsStrongStarClosed A`) if for every $\mathrm{KF}_\omega$-subset $B$ of
the subspace $A$ whose specialization supremum $\sup_X B$ exists in $X$, one has $\sup_X B \in A$.
For every $T_0$ space $X$, the $\mathrm{strong}_*$-closed sets form the closed sets of a topology
`Papers.arxiv_2409_01551.strongStarTopology X` (Lemma 5.1). In an $\omega$-well-filtered $T_0$
space $X$, a subspace is $\omega$-well-filtered if and only if it is $\mathrm{strong}_*$-closed
(Theorem 5.2), and the strong (Skula) topology is coarser than the $\mathrm{strong}_*$ topology
(Remark 5.3). Finally, for every $T_0$ space $X$, the standard $\omega$-well-filterification
$\mathbf{WD}_\omega(X)$ coincides with the $\mathrm{strong}_*$-closure of $\eta_X^{\omega-w}(X)$
inside the standard sobrification $X^s$ (Theorem 5.4).

## Main declarations

- `Papers.arxiv_2409_01551.IsStrongStarClosed`,
  `Papers.arxiv_2409_01551.isStrongStarClosed_def`,
  `Papers.arxiv_2409_01551.isStrongStarClosed_iff`,
  `Papers.arxiv_2409_01551.isStrongStarClosed_iff_exists_isLUB`:
  $\mathrm{strong}_*$-closed subsets of a topological space.
- `Papers.arxiv_2409_01551.isStrongStarClosed_empty`,
  `Papers.arxiv_2409_01551.isStrongStarClosed_univ`,
  `Papers.arxiv_2409_01551.isStrongStarClosed_sInter`,
  `Papers.arxiv_2409_01551.IsStrongStarClosed.union`:
  closed-set axioms for $\mathrm{strong}_*$-closed subsets of a $T_0$ space (Lemma 5.1).
- `Papers.arxiv_2409_01551.strongStarTopology`,
  `Papers.arxiv_2409_01551.strongStarTopology_def`,
  `Papers.arxiv_2409_01551.isOpen_strongStarTopology_iff`,
  `Papers.arxiv_2409_01551.isClosed_strongStarTopology_iff`:
  the $\mathrm{strong}_*$ topology and Lemma 5.1.
- `Papers.arxiv_2409_01551.IsOmegaWellFilteredSpace.isStrongStarClosed`,
  `Papers.arxiv_2409_01551.isOmegaWellFilteredSpace_subtype_iff_isStrongStarClosed`:
  characterization of $\omega$-well-filtered subspaces via $\mathrm{strong}_*$-closedness
  (Theorem 5.2).
- `Papers.arxiv_2409_01551.IsSkulaClosed.isStrongStarClosed`,
  `Papers.arxiv_2409_01551.strongStarTopology_le_skulaTopology`:
  comparison between the strong (Skula) topology and the $\mathrm{strong}_*$ topology in an
  $\omega$-well-filtered $T_0$ space (Remark 5.3), together with a sharpness witness
  `Papers.arxiv_2409_01551.exists_t0Space_not_strongStarTopology_le_skulaTopology` showing that
  $\omega$-well-filteredness of the ambient space cannot be omitted.
- `Papers.arxiv_2409_01551.omegaWellFilterificationToSobrification`,
  `Papers.arxiv_2409_01551.isEmbedding_omegaWellFilterificationToSobrification`,
  `Papers.arxiv_2409_01551.wdOmega_eq_strongStarClosure_range_unit`,
  `Papers.arxiv_2409_01551.range_omegaWellFilterificationToSobrification_eq_strongStarClosure`:
  identification of $\mathbf{WD}_\omega(X)$ with the $\mathrm{strong}_*$-closure of
  $\eta_X^{\omega-w}(X)$ in $X^s$ (Theorem 5.4).

## Source correspondence

- `w-well-filtered-spaces,_revisited.tex`:
  - Section 5, Lemma 5.1 (lines 601–613): `IsStrongStarClosed`, `isStrongStarClosed_empty`,
    `isStrongStarClosed_univ`, `isStrongStarClosed_sInter`, `IsStrongStarClosed.union`,
    `strongStarTopology`, `isClosed_strongStarTopology_iff`.
  - Section 5, Theorem 5.2 (lines 615–622):
    `isOmegaWellFilteredSpace_subtype_iff_isStrongStarClosed`.
  - Section 5, Remark 5.3 (lines 624–626):
    `IsSkulaClosed.isStrongStarClosed`, `strongStarTopology_le_skulaTopology`,
    `exists_t0Space_not_strongStarTopology_le_skulaTopology`.
  - Section 5, Theorem 5.4 (lines 630–632):
    `wdOmega_eq_strongStarClosure_range_unit`,
    `range_omegaWellFilterificationToSobrification_eq_strongStarClosure`.

## Formalization Notes

None. (Remark 5.3 immediately follows Theorem 5.2 and applies in the standing context where the
ambient $T_0$ space $X$ is $\omega$-well-filtered, in particular for $X = Y^s$ in Theorem 5.4;
`exists_t0Space_not_strongStarTopology_le_skulaTopology` records that for non-$\omega$-well-filtered
$T_0$ spaces, a closed hence Skula-closed subspace can fail to be $\mathrm{strong}_*$-closed.)
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace
open scoped Papers.arxiv_2409_01551

universe u

namespace Papers.arxiv_2409_01551

/-! ### $\mathrm{strong}_*$-closed subsets and Lemma 5.1 -/

section StrongStarClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is *$\mathrm{strong}_*$-closed* if for every $\mathrm{KF}_\omega$-set
$B$ of the subspace $A$ whose specialization supremum $\sup_X B$ exists in $X$, that supremum
belongs to $A$. -/
def IsStrongStarClosed (A : Set X) : Prop :=
  ∀ ⦃B : Set A⦄, IsKFOmegaSet B →
    ∀ ⦃x : X⦄, IsLUB (Specialization.toEquiv '' ((Subtype.val : A → X) '' B))
      (Specialization.toEquiv x) → x ∈ A

/-- Definitional unfolding of `TopologicalSpace.IsStrongStarClosed`. -/
theorem isStrongStarClosed_def (A : Set X) :
    IsStrongStarClosed A =
      (∀ ⦃B : Set A⦄, IsKFOmegaSet B →
        ∀ ⦃x : X⦄, IsLUB (Specialization.toEquiv '' ((Subtype.val : A → X) '' B))
          (Specialization.toEquiv x) → x ∈ A) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsStrongStarClosed`. -/
@[simp, grind =]
theorem isStrongStarClosed_iff {A : Set X} :
    IsStrongStarClosed A ↔
      ∀ ⦃B : Set A⦄, IsKFOmegaSet B →
        ∀ ⦃x : X⦄, IsLUB (Specialization.toEquiv '' ((Subtype.val : A → X) '' B))
          (Specialization.toEquiv x) → x ∈ A :=
  Iff.rfl

/-- In a $T_0$ space, `IsStrongStarClosed A` is equivalent to requiring that whenever a
$\mathrm{KF}_\omega$-subset $B \subseteq A$ has a specialization supremum in $X$, that unique
supremum lies in $A$. -/
theorem isStrongStarClosed_iff_exists_isLUB [T0Space X] {A : Set X} :
    IsStrongStarClosed A ↔
      ∀ ⦃B : Set A⦄, IsKFOmegaSet B →
        (∃ x : X, IsLUB (Specialization.toEquiv '' ((Subtype.val : A → X) '' B))
          (Specialization.toEquiv x)) →
        ∃ a : A, IsLUB (Specialization.toEquiv '' ((Subtype.val : A → X) '' B))
          (Specialization.toEquiv a.1) := by
  constructor
  · intro hA B hB ⟨x, hx⟩
    exact ⟨⟨x, hA hB hx⟩, hx⟩
  · intro h B hB x hx
    obtain ⟨a, ha⟩ := h hB ⟨x, hx⟩
    have heq : Specialization.toEquiv x = Specialization.toEquiv a.1 := hx.unique ha
    exact (Specialization.toEquiv.injective heq) ▸ a.2

/-- The empty set is $\mathrm{strong}_*$-closed in any topological space. -/
theorem isStrongStarClosed_empty : IsStrongStarClosed (∅ : Set X) := by
  intro B hB _ _
  obtain ⟨⟨x, hx⟩, -⟩ := hB.nonempty
  exact False.elim hx

/-- The whole space is $\mathrm{strong}_*$-closed in any topological space. -/
theorem isStrongStarClosed_univ : IsStrongStarClosed (Set.univ : Set X) :=
  fun _ _ _ _ ↦ mem_univ _

/-- Arbitrary intersections of $\mathrm{strong}_*$-closed subsets are $\mathrm{strong}_*$-closed. -/
theorem isStrongStarClosed_sInter {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, IsStrongStarClosed A) :
    IsStrongStarClosed (⋂₀ 𝒜) := by
  intro B hB x hx A hA
  let incl : ↥(⋂₀ 𝒜) → ↥A := fun y ↦ ⟨y.1, y.2 A hA⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  have himg_eq : (Subtype.val : ↥A → X) '' (incl '' B) = (Subtype.val : ↥(⋂₀ 𝒜) → X) '' B := by
    rw [← Set.image_comp]
    rfl
  exact h𝒜 A hA (hB.image hincl) (himg_eq.symm ▸ hx)

private lemma upperBounds_specialization_eq_of_closure_eq {Y : Set X} {E F : Set Y}
    (hcl : closure E = closure F) :
    upperBounds (Specialization.toEquiv '' ((Subtype.val : Y → X) '' E)) =
      upperBounds (Specialization.toEquiv '' ((Subtype.val : Y → X) '' F)) := by
  have hchar : ∀ (S : Set Y) (z : Specialization X),
      z ∈ upperBounds (Specialization.toEquiv '' ((Subtype.val : Y → X) '' S)) ↔
        closure S ⊆ (Subtype.val : Y → X) ⁻¹' closure ({Specialization.ofEquiv z} : Set X) := by
    intro S z
    have hclosed :
        IsClosed ((Subtype.val : Y → X) ⁻¹' closure ({Specialization.ofEquiv z} : Set X)) :=
      isClosed_closure.preimage continuous_subtype_val
    rw [hclosed.closure_subset_iff]
    constructor
    · intro hz y hy
      have hle : Specialization.toEquiv y.1 ≤ z :=
        hz ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
      have hsp : Specialization.ofEquiv z ⤳ y.1 := by
        have hle' :
            Specialization.toEquiv y.1 ≤ Specialization.toEquiv (Specialization.ofEquiv z) := by
          simpa only [Specialization.toEquiv_ofEquiv] using hle
        exact Specialization.toEquiv_le_toEquiv.mp hle'
      exact specializes_iff_mem_closure.mp hsp
    · rintro hsub _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hsp : Specialization.ofEquiv z ⤳ y.1 := specializes_iff_mem_closure.mpr (hsub hy)
      have hle : Specialization.toEquiv y.1 ≤ Specialization.toEquiv (Specialization.ofEquiv z) :=
        Specialization.toEquiv_le_toEquiv.mpr hsp
      simpa only [Specialization.toEquiv_ofEquiv] using hle
  ext z
  rw [hchar E z, hchar F z, hcl]

private lemma eq_of_isGenericPoint_subtype_of_isLUB [T0Space X] {Y : Set X} {E : Set Y}
    {z : Y} (hz : IsGenericPoint z (closure E)) {x : X}
    (hx : IsLUB (Specialization.toEquiv '' ((Subtype.val : Y → X) '' E))
      (Specialization.toEquiv x)) :
    x = z.1 := by
  have hz_ub : Specialization.toEquiv z.1 ∈
      upperBounds (Specialization.toEquiv '' ((Subtype.val : Y → X) '' E)) := by
    rintro _ ⟨_, ⟨e, heE, rfl⟩, rfl⟩
    have hsp_Y : z ⤳ e := hz.specializes (subset_closure heE)
    exact Specialization.toEquiv_le_toEquiv.mpr (hsp_Y.map continuous_subtype_val)
  have hxz : z.1 ⤳ x := Specialization.toEquiv_le_toEquiv.mp (hx.2 hz_ub)
  have hsub : (Subtype.val : Y → X) '' E ⊆ closure ({x} : Set X) := by
    rintro _ ⟨e, heE, rfl⟩
    have hle : Specialization.toEquiv e.1 ≤ Specialization.toEquiv x :=
      hx.1 ⟨e.1, ⟨e, heE, rfl⟩, rfl⟩
    exact specializes_iff_mem_closure.mp (Specialization.toEquiv_le_toEquiv.mp hle)
  have hz_cl : z.1 ∈ closure ({x} : Set X) :=
    (closure_minimal hsub isClosed_closure)
      (image_closure_subset_closure_image continuous_subtype_val ⟨z, hz.def ▸ hz.mem, rfl⟩)
  have hzx : x ⤳ z.1 := specializes_iff_mem_closure.mpr hz_cl
  exact (hzx.antisymm hxz).eq

private lemma exists_mem_of_isIrreducible_subset_biUnion_isClosed {Y : Type*} [TopologicalSpace Y]
    {A : Set Y} (hA : IsIrreducible A) (s : Finset Y) {f : Y → Set Y}
    (hf : ∀ y ∈ s, IsClosed (f y)) (hsub : A ⊆ ⋃ y ∈ s, f y) :
    ∃ y ∈ s, A ⊆ f y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := hA.nonempty
    have hmem := hsub ha
    simp at hmem
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at hsub
    have hcl_a : IsClosed (f a) := hf a (Finset.mem_insert_self a s)
    have hcl_s : IsClosed (⋃ y ∈ s, f y) :=
      s.finite_toSet.isClosed_biUnion fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hA.isPreirreducible
        (f a) (⋃ y ∈ s, f y) hcl_a hcl_s hsub with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨y, hys, hyA⟩ := ih (fun z hz ↦ hf z (Finset.mem_insert_of_mem hz)) h2
      exact ⟨y, Finset.mem_insert_of_mem hys, hyA⟩

private lemma mem_of_infinite_inter_strongStarClosed {A B S : Set X}
    (hSub : S ⊆ A ∪ B) (hS : IsStrongStarClosed S)
    {E : Set ↥(A ∪ B)} {K : ℕ → Set ↥(A ∪ B)} (hKant : Antitone K)
    (hEmin : closure E ∈ minimalHitCloseds (Set.range K))
    {p : ℕ → ↥(A ∪ B)} (hpK : ∀ n, p n ∈ K n)
    (hcompact_H : ∀ F ⊆ Set.range p, IsCompact F)
    (hcl_inf : ∀ F ⊆ Set.range p, F.Infinite → closure F = closure E)
    (hHS_inf : (Set.range p ∩ (Subtype.val : ↥(A ∪ B) → X) ⁻¹' S).Infinite)
    {x : X}
    (hx : IsLUB (Specialization.toEquiv '' ((Subtype.val : ↥(A ∪ B) → X) '' E))
      (Specialization.toEquiv x)) :
    x ∈ S := by
  let Y := ↥(A ∪ B)
  let j : ↥S → Y := fun s ↦ ⟨s.1, hSub s.2⟩
  have hj_cont : Continuous j := continuous_subtype_val.subtype_mk _
  have hj_ind : IsInducing j :=
    IsInducing.of_comp hj_cont continuous_subtype_val IsInducing.subtypeVal
  let HS : Set Y := Set.range p ∩ (Subtype.val : Y → X) ⁻¹' S
  let HS₀ : Set ↥S := j ⁻¹' HS
  have hj_HS₀ : j '' HS₀ = HS := by
    ext y
    simp only [HS₀, HS, j, mem_image, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨s, ⟨hsp, _⟩, rfl⟩
      exact ⟨hsp, s.2⟩
    · rintro ⟨hyp, hyS⟩
      exact ⟨⟨y.1, hyS⟩, ⟨hyp, hyS⟩, Subtype.ext rfl⟩
  have hcl_HS : closure HS = closure E := hcl_inf HS inter_subset_left hHS_inf
  have hx_HS₀ : IsLUB (Specialization.toEquiv '' ((Subtype.val : ↥S → X) '' HS₀))
      (Specialization.toEquiv x) := by
    have himg : (Subtype.val : ↥S → X) '' HS₀ = (Subtype.val : Y → X) '' HS := by
      rw [← hj_HS₀, ← Set.image_comp]
      rfl
    rw [himg]
    have hub := upperBounds_specialization_eq_of_closure_eq hcl_HS
    rw [IsLUB, IsLeast, hub]
    exact hx
  let tail : ℕ → Set ↥S := fun n ↦ {s : ↥S | ∃ m : ℕ, n ≤ m ∧ j s = p m}
  have hT_sub : ∀ n, tail n ⊆ HS₀ := by
    intro n s hs
    obtain ⟨m, -, hm⟩ := hs
    exact ⟨⟨m, hm.symm⟩, s.2⟩
  have hT_ne : ∀ n, (tail n).Nonempty := fun n ↦ by
    have hfin : (p '' Set.Iio n).Finite := (finite_lt_nat n).image p
    obtain ⟨y, hyHS, hynot⟩ := (hHS_inf.sdiff hfin).nonempty
    obtain ⟨⟨m, rfl⟩, hyS⟩ := hyHS
    have hnm : n ≤ m := Nat.le_of_not_lt fun hlt ↦ hynot ⟨m, hlt, rfl⟩
    exact ⟨⟨(p m).1, hyS⟩, m, hnm, Subtype.ext rfl⟩
  have hT_comp : ∀ n, IsCompact (tail n) := fun n ↦ by
    rw [hj_ind.isCompact_iff]
    refine hcompact_H (j '' tail n) ?_
    rintro _ ⟨s, ⟨m, -, hm⟩, rfl⟩
    exact ⟨m, hm.symm⟩
  let M : ℕ → Set ↥S := fun n ↦ nhdsKer (tail n)
  have hMant : Antitone M := fun n₁ n₂ hle ↦
    nhdsKer_mono fun s hs ↦ by
      obtain ⟨m, hm, hjm⟩ := hs
      exact ⟨m, hle.trans hm, hjm⟩
  have hMsat : ∀ n, IsCompactSaturated (M n) := fun n ↦ (hT_comp n).isCompactSaturated_nhdsKer
  have hKFO : IsKFOmegaSet HS₀ := by
    rw [isKFOmegaSet_iff_exists_antitone]
    refine ⟨(hT_ne 0).mono (hT_sub 0), M, hMant, hMsat, ⟨isClosed_closure, ?_⟩, fun R hR hRsub ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      obtain ⟨s, hs⟩ := hT_ne n
      exact ⟨s, subset_closure (hT_sub n hs), subset_nhdsKer hs⟩
    · have hclR_sub : closure (j '' R) ⊆ closure E := by
        refine closure_minimal ?_ isClosed_closure
        calc j '' R ⊆ j '' closure HS₀ := image_mono hRsub
          _ ⊆ closure (j '' HS₀) := image_closure_subset_closure_image hj_cont
          _ = closure E := by rw [hj_HS₀, hcl_HS]
      have hclR_hit : closure (j '' R) ∈ hitCloseds (Set.range K) := by
        refine ⟨isClosed_closure, ?_⟩
        rintro _ ⟨n, rfl⟩
        obtain ⟨r, hrR, hrMn⟩ := hR.2 (M n) (mem_range_self n)
        obtain ⟨t, htTn, htr⟩ := mem_nhdsKer_iff_specializes.mp hrMn
        obtain ⟨m, hnm, hjt⟩ := htTn
        have htR : t ∈ R := hR.1.stableUnderSpecialization htr hrR
        exact ⟨p m, subset_closure ⟨t, htR, hjt⟩, hKant hnm (hpK m)⟩
      have hclR_eq : closure (j '' R) = closure E := hEmin.eq_of_subset hclR_hit hclR_sub
      have hR_eq : R = closure HS₀ := by
        calc R = closure R := hR.1.closure_eq.symm
          _ = j ⁻¹' closure (j '' R) := hj_ind.closure_eq_preimage_closure_image R
          _ = j ⁻¹' closure (j '' HS₀) := by rw [hclR_eq, hj_HS₀, hcl_HS]
          _ = closure HS₀ := (hj_ind.closure_eq_preimage_closure_image HS₀).symm
      exact hR_eq.symm.subset
  exact hS hKFO hx_HS₀

/-- Binary unions of $\mathrm{strong}_*$-closed subsets of a $T_0$ space are
$\mathrm{strong}_*$-closed. -/
theorem IsStrongStarClosed.union [T0Space X] {A B : Set X}
    (hA : IsStrongStarClosed A) (hB : IsStrongStarClosed B) :
    IsStrongStarClosed (A ∪ B) := by
  intro E hE x hx
  by_cases hgen : ∃ z : ↥(A ∪ B), IsGenericPoint z (closure E)
  · obtain ⟨z, hz⟩ := hgen
    exact (eq_of_isGenericPoint_subtype_of_isLUB hz hx).symm ▸ z.2
  · have hE_cl : IsKFOmegaSet (closure E) := hE.closure
    obtain ⟨-, K, hKant, -, hEmin⟩ := isKFOmegaSet_iff_exists_antitone.mp hE_cl
    rw [closure_closure] at hEmin
    choose p hpE hpK using fun n : ℕ ↦ hEmin.prop.2 (K n) (mem_range_self n)
    let H : Set ↥(A ∪ B) := Set.range p
    have hcl_inf : ∀ F ⊆ H, F.Infinite → closure F = closure E := fun F hFH hFinf ↦ by
      refine hEmin.eq_of_subset ⟨isClosed_closure, ?_⟩
        (closure_minimal (hFH.trans (range_subset_iff.mpr hpE)) isClosed_closure)
      rintro _ ⟨n, rfl⟩
      obtain ⟨y, hyF, hynot⟩ := (hFinf.sdiff ((finite_lt_nat n).image p)).nonempty
      obtain ⟨m, rfl⟩ := hFH hyF
      have hnm : n ≤ m := Nat.le_of_not_lt fun hlt ↦ hynot ⟨m, hlt, rfl⟩
      exact ⟨p m, subset_closure hyF, hKant hnm (hpK m)⟩
    have hH_inf : H.Infinite := by
      intro hHfin
      have hclH : closure H = closure E := by
        refine hEmin.eq_of_subset ⟨isClosed_closure, ?_⟩
          (closure_minimal (range_subset_iff.mpr hpE) isClosed_closure)
        rintro _ ⟨n, rfl⟩
        exact ⟨p n, subset_closure (mem_range_self n), hpK n⟩
      have hcov : closure E ⊆ ⋃ z ∈ hHfin.toFinset, closure ({z} : Set ↥(A ∪ B)) := by
        rw [← hclH]
        refine closure_minimal (fun y hy ↦ ?_)
          (hHfin.toFinset.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
        exact mem_biUnion (hHfin.mem_toFinset.mpr hy) (subset_closure (mem_singleton y))
      obtain ⟨z, hzH, hEz⟩ := exists_mem_of_isIrreducible_subset_biUnion_isClosed
        hE.isIrreducible.closure hHfin.toFinset (fun _ _ ↦ isClosed_closure) hcov
      have hzE : z ∈ closure E := (range_subset_iff.mpr hpE) (hHfin.mem_toFinset.mp hzH)
      exact hgen ⟨z, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hzE)
        isClosed_closure) hEz⟩
    have hcof_H : ∀ U : Set ↥(A ∪ B), IsOpen U → (U ∩ H).Nonempty → (H \ U).Finite := by
      intro U hU hUne
      by_contra hinf
      have hcl_diff : closure (H \ U) = closure E := hcl_inf (H \ U) sdiff_subset hinf
      have hE_Uc : closure E ⊆ Uᶜ := hcl_diff ▸ closure_minimal (fun _ hy ↦ hy.2) hU.isClosed_compl
      obtain ⟨y, hyU, hyH⟩ := hUne
      exact hE_Uc (range_subset_iff.mpr hpE hyH) hyU
    have hcompact_H : ∀ F ⊆ H, IsCompact F := fun F hFH ↦ by
      refine isCompact_of_finite_subcover fun V hVopen hVcov ↦ ?_
      rcases F.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
      · exact ⟨∅, by simp⟩
      · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hVcov hy₀)
        have hfin : (F \ V i₀).Finite :=
          (hcof_H (V i₀) (hVopen i₀) ⟨y₀, hi₀, hFH hy₀⟩).subset (sdiff_subset_sdiff_left hFH)
        obtain ⟨t, ht⟩ := hfin.isCompact.elim_finite_subcover V hVopen
          (sdiff_subset.trans hVcov)
        classical
        refine ⟨insert i₀ t, fun y hyF ↦ ?_⟩
        by_cases hyi₀ : y ∈ V i₀
        · exact mem_biUnion (Finset.mem_insert_self i₀ t) hyi₀
        · exact (biUnion_mono (Finset.subset_insert i₀ t) fun _ _ ↦ Subset.rfl) (ht ⟨hyF, hyi₀⟩)
    have hH_union : H = (H ∩ (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) ∪
        (H ∩ (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) := by
      ext y
      simp only [mem_union, mem_inter_iff, mem_preimage]
      exact ⟨fun hyH ↦ y.2.elim (fun hyA ↦ Or.inl ⟨hyH, hyA⟩) (fun hyB ↦ Or.inr ⟨hyH, hyB⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hor : (H ∩ (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A).Infinite ∨
        (H ∩ (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B).Infinite := by
      by_contra hboth
      push Not at hboth
      exact hH_inf (hH_union ▸ hboth.1.union hboth.2)
    rcases hor with hHA_inf | hHB_inf
    · exact Or.inl (mem_of_infinite_inter_strongStarClosed subset_union_left hA hKant hEmin
        hpK hcompact_H hcl_inf hHA_inf hx)
    · exact Or.inr (mem_of_infinite_inter_strongStarClosed subset_union_right hB hKant hEmin
        hpK hcompact_H hcl_inf hHB_inf hx)

end StrongStarClosed

/-- The **$\mathrm{strong}_*$ topology** on a topological space $X$, generated by complements of
$\mathrm{strong}_*$-closed subsets. For every $T_0$ space $X$, its closed sets are precisely
the $\mathrm{strong}_*$-closed subsets. -/
@[instance_reducible]
def strongStarTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace X :=
  generateFrom {U : Set X | IsStrongStarClosed Uᶜ}

/-- Definitional unfolding of `TopologicalSpace.strongStarTopology`. -/
theorem strongStarTopology_def (X : Type*) [TopologicalSpace X] :
    strongStarTopology X = generateFrom {U : Set X | IsStrongStarClosed Uᶜ} :=
  rfl

section StrongStarOpen

variable {X : Type*} [TopologicalSpace X]

/-- In a $T_0$ space $X$, a subset $U \subseteq X$ is open in the $\mathrm{strong}_*$ topology if
and only if $U^c$ is $\mathrm{strong}_*$-closed. -/
theorem isOpen_strongStarTopology_iff [T0Space X] {U : Set X} :
    @IsOpen X (strongStarTopology X) U ↔ IsStrongStarClosed Uᶜ := by
  have hopen_univ : IsStrongStarClosed (Set.univ : Set X)ᶜ := by
    simpa using isStrongStarClosed_empty (X := X)
  have hopen_inter : ∀ V W : Set X,
      IsStrongStarClosed Vᶜ → IsStrongStarClosed Wᶜ → IsStrongStarClosed (V ∩ W)ᶜ :=
    fun _ _ hV hW ↦ by rw [compl_inter]; exact hV.union hW
  have hopen_sUnion : ∀ 𝒰 : Set (Set X),
      (∀ V ∈ 𝒰, IsStrongStarClosed Vᶜ) → IsStrongStarClosed (⋃₀ 𝒰)ᶜ := fun 𝒰 h𝒰 ↦ by
    rw [compl_sUnion]
    refine isStrongStarClosed_sInter ?_
    rintro _ ⟨V, hV, rfl⟩
    exact h𝒰 V hV
  refine ⟨fun h ↦ ?_, fun h ↦ GenerateOpen.basic U h⟩
  induction h with
  | basic _ hV => exact hV
  | univ => exact hopen_univ
  | inter _ _ _ _ ih1 ih2 => exact hopen_inter _ _ ih1 ih2
  | sUnion _ _ ih => exact hopen_sUnion _ ih

/-- In a $T_0$ space $X$, the closed sets of `TopologicalSpace.strongStarTopology X` are precisely
the $\mathrm{strong}_*$-closed subsets `TopologicalSpace.IsStrongStarClosed`. -/
@[simp, grind =]
theorem isClosed_strongStarTopology_iff [T0Space X] {A : Set X} :
    @IsClosed X (strongStarTopology X) A ↔ IsStrongStarClosed A := by
  rw [← @isOpen_compl_iff X A (strongStarTopology X), isOpen_strongStarTopology_iff, compl_compl]

end StrongStarOpen

/-! ### Theorem 5.2 and Remark 5.3 -/

section SubspacesAndSkula

variable {X : Type*} [TopologicalSpace X]

/-- Every $\omega$-well-filtered subspace of a $T_0$ space $X$ is $\mathrm{strong}_*$-closed in
$X$. -/
theorem IsOmegaWellFilteredSpace.isStrongStarClosed [T0Space X] {Y : Set X}
    (hY : IsOmegaWellFilteredSpace Y) : IsStrongStarClosed Y := by
  intro B hB x hx
  obtain ⟨y, hy⟩ := (isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet.mp hY) hB
  exact (eq_of_isGenericPoint_subtype_of_isLUB hy hx).symm ▸ y.2

/-- In an $\omega$-well-filtered $T_0$ space $X$, a subspace $Y \subseteq X$ is
$\omega$-well-filtered if and only if $Y$ is $\mathrm{strong}_*$-closed in $X$. -/
theorem isOmegaWellFilteredSpace_subtype_iff_isStrongStarClosed [T0Space X]
    [IsOmegaWellFilteredSpace X] (Y : Set X) :
    IsOmegaWellFilteredSpace Y ↔ IsStrongStarClosed Y := by
  refine ⟨IsOmegaWellFilteredSpace.isStrongStarClosed, fun hY ↦ ?_⟩
  rw [isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet]
  intro B hB
  obtain ⟨x, hx⟩ := (isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet.mp ‹_›)
    (hB.image continuous_subtype_val)
  have hx_lub : IsLUB (Specialization.toEquiv '' ((Subtype.val : Y → X) '' B))
      (Specialization.toEquiv x) := by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact Specialization.toEquiv_le_toEquiv.mpr (hx.specializes (subset_closure ⟨b, hb, rfl⟩))
    · have hsub : (Subtype.val : Y → X) '' B ⊆ closure ({Specialization.ofEquiv z} : Set X) := by
        rintro _ ⟨b, hb, rfl⟩
        have hle : Specialization.toEquiv b.1 ≤ z := hz ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
        have hle' :
            Specialization.toEquiv b.1 ≤ Specialization.toEquiv (Specialization.ofEquiv z) := by
          simpa only [Specialization.toEquiv_ofEquiv] using hle
        exact specializes_iff_mem_closure.mp (Specialization.toEquiv_le_toEquiv.mp hle')
      have hxcl : x ∈ closure ({Specialization.ofEquiv z} : Set X) :=
        (closure_minimal hsub isClosed_closure) (hx.def ▸ hx.mem)
      have hle : Specialization.toEquiv x ≤ Specialization.toEquiv (Specialization.ofEquiv z) :=
        Specialization.toEquiv_le_toEquiv.mpr (specializes_iff_mem_closure.mpr hxcl)
      simpa only [Specialization.toEquiv_ofEquiv] using hle
  have hxY : x ∈ Y := hY hB hx_lub
  refine ⟨⟨x, hxY⟩, ?_⟩
  rw [isGenericPoint_def, IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_singleton, hx.def]

/-- In an $\omega$-well-filtered $T_0$ space, every Skula-closed subset is
$\mathrm{strong}_*$-closed. -/
theorem IsSkulaClosed.isStrongStarClosed [T0Space X] [IsOmegaWellFilteredSpace X] {Y : Set X}
    (hY : IsSkulaClosed Y) : IsStrongStarClosed Y :=
  IsOmegaWellFilteredSpace.isStrongStarClosed (IsOmegaWellFilteredSpace.of_isSkulaClosed hY)

/-- In an $\omega$-well-filtered $T_0$ space $X$, the strong (Skula) topology is coarser than the
$\mathrm{strong}_*$ topology (`strongStarTopology X ≤ skulaTopology X`). -/
theorem strongStarTopology_le_skulaTopology [T0Space X] [IsOmegaWellFilteredSpace X] :
    strongStarTopology X ≤ skulaTopology X := by
  intro U hU
  rw [isOpen_strongStarTopology_iff]
  exact IsSkulaClosed.isStrongStarClosed
    (isSkulaClosed_iff_isSkulaOpen_compl.mpr (by simpa [compl_compl] using hU))

@[instance_reducible]
private def withTopNatTop : TopologicalSpace (WithTop ℕ) where
  IsOpen U := U = ∅ ∨ U = {⊤} ∨ ∃ k : ℕ, U = Set.Ici (k : WithTop ℕ)
  isOpen_univ := Or.inr (Or.inr ⟨0, by
    ext x
    cases x with
    | top => simp
    | coe n => simp⟩)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | ⟨k₁, rfl⟩
    · exact Or.inl (empty_inter V)
    · rcases hV with rfl | rfl | ⟨k₂, rfl⟩
      · exact Or.inl (inter_empty _)
      · exact Or.inr (Or.inl (inter_self _))
      · exact Or.inr (Or.inl (inter_eq_left.mpr (singleton_subset_iff.mpr (mem_Ici.mpr le_top))))
    · rcases hV with rfl | rfl | ⟨k₂, rfl⟩
      · exact Or.inl (inter_empty _)
      · exact Or.inr (Or.inl (inter_eq_right.mpr (singleton_subset_iff.mpr (mem_Ici.mpr le_top))))
      · refine Or.inr (Or.inr ⟨max k₁ k₂, ?_⟩)
        ext x
        simp only [mem_inter_iff, mem_Ici]
        cases x with
        | top => simp
        | coe n =>
          change (k₁ : WithTop ℕ) ≤ (n : WithTop ℕ) ∧ (k₂ : WithTop ℕ) ≤ (n : WithTop ℕ) ↔
            ((max k₁ k₂ : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)
          simp only [Nat.cast_le, max_le_iff]
  isOpen_sUnion 𝒮 h𝒮 := by
    classical
    by_cases hex : ∃ k : ℕ, Set.Ici (k : WithTop ℕ) ∈ 𝒮
    · refine Or.inr (Or.inr ⟨Nat.find hex, Subset.antisymm ?_ ?_⟩)
      · rintro x ⟨U, hU𝒮, hxU⟩
        rcases h𝒮 U hU𝒮 with rfl | rfl | ⟨k, rfl⟩
        · exact False.elim hxU
        · exact mem_Ici.mpr ((mem_singleton_iff.mp hxU) ▸ le_top)
        · exact mem_Ici.mpr (le_trans (Nat.cast_le.mpr (Nat.find_min' hex hU𝒮)) (mem_Ici.mp hxU))
      · exact subset_sUnion_of_mem (Nat.find_spec hex)
    · by_cases htop : ({⊤} : Set (WithTop ℕ)) ∈ 𝒮
      · refine Or.inr (Or.inl (Subset.antisymm ?_ (subset_sUnion_of_mem htop)))
        rintro x ⟨U, hU𝒮, hxU⟩
        rcases h𝒮 U hU𝒮 with rfl | rfl | ⟨k, rfl⟩
        · exact False.elim hxU
        · exact hxU
        · exact False.elim (hex ⟨k, hU𝒮⟩)
      · refine Or.inl (eq_empty_of_forall_notMem fun x hx ↦ ?_)
        obtain ⟨U, hU𝒮, hxU⟩ := hx
        rcases h𝒮 U hU𝒮 with rfl | rfl | ⟨k, rfl⟩
        · exact hxU
        · exact htop hU𝒮
        · exact hex ⟨k, hU𝒮⟩

/-- Without assuming that the ambient $T_0$ space $X$ is $\omega$-well-filtered, the strong
(Skula) topology need not be coarser than the $\mathrm{strong}_*$ topology. -/
theorem exists_t0Space_not_strongStarTopology_le_skulaTopology :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @T0Space X tX ∧ ¬ (@strongStarTopology X tX ≤ @skulaTopology X tX) := by
  let _ : TopologicalSpace (WithTop ℕ) := withTopNatTop
  have hspec : ∀ x y : WithTop ℕ, x ⤳ y ↔ y ≤ x := fun x y ↦ by
    rw [specializes_iff_forall_open]
    constructor
    · intro h
      cases y with
      | top =>
        have hxtop : x ∈ ({⊤} : Set (WithTop ℕ)) := h {⊤} (Or.inr (Or.inl rfl)) rfl
        exact (mem_singleton_iff.mp hxtop) ▸ le_rfl
      | coe n =>
        exact mem_Ici.mp
          (h (Set.Ici (n : WithTop ℕ)) (Or.inr (Or.inr ⟨n, rfl⟩)) (mem_Ici.mpr le_rfl))
    · intro hyx U hU hyU
      rcases hU with rfl | rfl | ⟨k, rfl⟩
      · exact hyU
      · rw [mem_singleton_iff] at hyU ⊢
        exact top_unique (hyU ▸ hyx)
      · exact mem_Ici.mpr (le_trans (mem_Ici.mp hyU) hyx)
  have hT0 : T0Space (WithTop ℕ) := by
    refine (t0Space_iff_inseparable (WithTop ℕ)).mpr fun x y hxy ↦ ?_
    exact le_antisymm ((hspec y x).mp hxy.symm.specializes) ((hspec x y).mp hxy.specializes)
  refine ⟨WithTop ℕ, withTopNatTop, hT0, fun hle ↦ ?_⟩
  let Y : Set (WithTop ℕ) := ({⊤} : Set (WithTop ℕ))ᶜ
  have htop_open : IsOpen ({⊤} : Set (WithTop ℕ)) := Or.inr (Or.inl rfl)
  have htop_ss_open : @IsOpen (WithTop ℕ) (strongStarTopology (WithTop ℕ)) {⊤} :=
    hle {⊤} (isSkulaOpen_of_isOpen htop_open)
  have hY_ss_closed : IsStrongStarClosed Y := isOpen_strongStarTopology_iff.mp htop_ss_open
  let e : Topology.WithScott ℕ ≃ₜ Y :=
    { toFun := fun n ↦ ⟨((Topology.WithScott.ofScott n : ℕ) : WithTop ℕ), WithTop.coe_ne_top⟩
      invFun := fun y ↦ Topology.WithScott.toScott (WithTop.untop y.1 y.2)
      left_inv := fun n ↦ by
        change Topology.WithScott.toScott
          (WithTop.untop (WithTop.some (Topology.WithScott.ofScott n)) WithTop.coe_ne_top) = n
        rw [WithTop.untop_coe]
        exact Topology.WithScott.toScott_ofScott n
      right_inv := fun y ↦ Subtype.ext (WithTop.coe_untop y.1 y.2)
      continuous_toFun := by
        rw [continuous_def]
        intro V hV
        rw [isOpen_induced_iff] at hV
        obtain ⟨U, hU, rfl⟩ := hV
        rcases hU with rfl | rfl | ⟨k, rfl⟩
        · exact Topology.WithScott.isOpen_iff_nat.mpr (Or.inl rfl)
        · refine Topology.WithScott.isOpen_iff_nat.mpr (Or.inl ?_)
          ext n
          simp
        · refine Topology.WithScott.isOpen_iff_nat.mpr (Or.inr ⟨k, ?_⟩)
          ext n
          change (k : WithTop ℕ) ≤ ((Topology.WithScott.ofScott n : ℕ) : WithTop ℕ) ↔
            k ≤ Topology.WithScott.ofScott n
          exact Nat.cast_le
      continuous_invFun := by
        rw [continuous_def]
        intro W hW
        rcases Topology.WithScott.isOpen_iff_nat.mp hW with rfl | ⟨k, rfl⟩
        · exact isOpen_empty
        · rw [isOpen_induced_iff]
          refine ⟨Set.Ici (k : WithTop ℕ), Or.inr (Or.inr ⟨k, rfl⟩), ?_⟩
          ext ⟨y, hy⟩
          cases y with
          | top => exact False.elim (hy rfl)
          | coe n =>
            change (k : WithTop ℕ) ≤ (n : WithTop ℕ) ↔ k ≤ n
            exact Nat.cast_le }
  have hKFO_Y : IsKFOmegaSet (Set.univ : Set Y) := by
    have h1 := isKFOmegaSet_univ_sD.image e.continuous
    simpa [Set.image_univ, e.surjective.range_eq] using h1
  have htop_lub : IsLUB (Specialization.toEquiv '' ((Subtype.val : Y → WithTop ℕ) '' Set.univ))
      (Specialization.toEquiv (⊤ : WithTop ℕ)) := by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
      exact Specialization.toEquiv_le_toEquiv.mpr ((hspec ⊤ y.1).mpr le_top)
    · have htop_eq : Specialization.ofEquiv z = (⊤ : WithTop ℕ) := by
        cases hz_val : Specialization.ofEquiv z with
        | top => rfl
        | coe n =>
          have hle := hz ⟨((n + 1 : ℕ) : WithTop ℕ),
            ⟨⟨((n + 1 : ℕ) : WithTop ℕ), WithTop.coe_ne_top⟩, mem_univ _, rfl⟩, rfl⟩
          have hle' : Specialization.toEquiv (((n + 1 : ℕ) : WithTop ℕ)) ≤
              Specialization.toEquiv (Specialization.ofEquiv z) := by
            simpa only [Specialization.toEquiv_ofEquiv] using hle
          have hsp : Specialization.ofEquiv z ⤳ ((n + 1 : ℕ) : WithTop ℕ) :=
            Specialization.toEquiv_le_toEquiv.mp hle'
          rw [hz_val, hspec] at hsp
          exact False.elim (Nat.not_succ_le_self n (Nat.cast_le.mp hsp))
      have hz_eq : z = Specialization.toEquiv (⊤ : WithTop ℕ) := by
        rw [← htop_eq]
        simp
      exact hz_eq ▸ le_rfl
  exact hY_ss_closed hKFO_Y htop_lub rfl

end SubspacesAndSkula

/-! ### Theorem 5.4: $\mathbf{WD}_\omega(X) = \cl_{s_*}(\eta_X^{\omega-w}(X))$ in $X^s$ -/

section OmegaWellFilterificationClosure

variable {X : Type u} [TopologicalSpace X] [T0Space X]

/-- Every $\mathrm{KF}_\omega$-set is irreducible ($\mathcal{KF}_\omega \le \mathcal{R}$). -/
theorem kfOmega_le_irreducible :
    SubsetSelection.kfOmega.{u} ≤ SubsetSelection.irreducible.{u} :=
  fun Y _ _ _ hA ↦ SubsetSelection.kf_le_irreducible Y (SubsetSelection.kfOmega_le_kf Y hA)

/-- The canonical embedding of the standard $\omega$-well-filterification
`SubsetSelection.kfOmega.Completion X` ($X^{\omega-w}$) into the standard sobrification
`SubsetSelection.irreducible.Completion X` ($X^s$). -/
def omegaWellFilterificationToSobrification :
    SubsetSelection.kfOmega.Completion X → SubsetSelection.irreducible.Completion X :=
  fun A ↦ ⟨A.carrier, A.isClosed, A.isHDetermined.mono kfOmega_le_irreducible⟩

/-- Definitional unfolding of `TopologicalSpace.omegaWellFilterificationToSobrification`. -/
theorem omegaWellFilterificationToSobrification_def (A : SubsetSelection.kfOmega.Completion X) :
    omegaWellFilterificationToSobrification A =
      ⟨A.carrier, A.isClosed, A.isHDetermined.mono kfOmega_le_irreducible⟩ :=
  rfl

/-- Carrier preservation for `TopologicalSpace.omegaWellFilterificationToSobrification`. -/
@[simp, grind =]
theorem omegaWellFilterificationToSobrification_carrier
    (A : SubsetSelection.kfOmega.Completion X) :
    (omegaWellFilterificationToSobrification A).carrier = A.carrier :=
  rfl

/-- Compatibility of `omegaWellFilterificationToSobrification` with the completion unit maps. -/
@[simp, grind =]
theorem omegaWellFilterificationToSobrification_unit (x : X) :
    omegaWellFilterificationToSobrification
      (SubsetSelection.Completion.unit SubsetSelection.kfOmega x) =
      SubsetSelection.Completion.unit SubsetSelection.irreducible x :=
  SubsetSelection.Completion.ext rfl

/-- The range of `omegaWellFilterificationToSobrification` inside $X^s$ consists precisely of the
closed $\mathrm{WD}_\omega$-subsets of $X$. -/
theorem range_omegaWellFilterificationToSobrification :
    Set.range (omegaWellFilterificationToSobrification (X := X)) =
      {A : SubsetSelection.irreducible.Completion X |
        SubsetSelection.kfOmega.IsHDetermined A.carrier} := by
  ext A
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨B, rfl⟩
    exact B.isHDetermined
  · intro hA
    exact ⟨⟨A.carrier, A.isClosed, hA⟩, SubsetSelection.Completion.ext rfl⟩

/-- `omegaWellFilterificationToSobrification` is a topological embedding
$X^{\omega-w} \hookrightarrow X^s$. -/
theorem isEmbedding_omegaWellFilterificationToSobrification :
    IsEmbedding (omegaWellFilterificationToSobrification (X := X)) := by
  have hinj : Function.Injective (omegaWellFilterificationToSobrification (X := X)) :=
    fun _ _ hAB ↦ SubsetSelection.Completion.ext
      (congrArg (SubsetSelection.Completion.carrier (H := SubsetSelection.irreducible)) hAB)
  have hind : IsInducing (omegaWellFilterificationToSobrification (X := X)) := by
    refine ⟨le_antisymm ?_ ?_⟩
    · intro S hS
      rw [isOpen_induced_iff] at hS
      obtain ⟨T, hT, rfl⟩ := hS
      obtain ⟨U, hU, rfl⟩ :=
        (SubsetSelection.Completion.isOpen_iff_exists_isOpen
          SubsetSelection.isIrreducible_irreducible).mp hT
      have hpre : omegaWellFilterificationToSobrification ⁻¹'
          SubsetSelection.Completion.diamond SubsetSelection.irreducible U =
          SubsetSelection.Completion.diamond SubsetSelection.kfOmega U := by
        ext A; rfl
      rw [hpre]
      exact SubsetSelection.Completion.isOpen_diamond hU
    · intro S hS
      obtain ⟨U, hU, rfl⟩ :=
        (SubsetSelection.Completion.isOpen_iff_exists_isOpen
          SubsetSelection.isIrreducible_kfOmega).mp hS
      rw [isOpen_induced_iff]
      refine ⟨SubsetSelection.Completion.diamond SubsetSelection.irreducible U,
        SubsetSelection.Completion.isOpen_diamond hU, ?_⟩
      ext A; rfl
  exact ⟨hind, hinj⟩

end OmegaWellFilterificationClosure

section Theorem54

/-- For every $T_0$ space $X$, the family $\mathbf{WD}_\omega(X)$ inside the standard sobrification
$X^s$ equals the $\mathrm{strong}_*$-closure of $\eta_X^s(X) = \eta_X^{\omega-w}(X)$ in $X^s$. -/
theorem wdOmega_eq_strongStarClosure_range_unit (X : Type u) [TopologicalSpace X] [T0Space X] :
    {A : SubsetSelection.irreducible.Completion X |
      SubsetSelection.kfOmega.IsHDetermined A.carrier} =
      @closure (SubsetSelection.irreducible.Completion X)
        (strongStarTopology (SubsetSelection.irreducible.Completion X))
        (Set.range (SubsetSelection.Completion.unit SubsetSelection.irreducible)) := by
  let Z := SubsetSelection.irreducible.Completion X
  let W : Set Z := {A : Z | SubsetSelection.kfOmega.IsHDetermined A.carrier}
  let C : Set Z := @closure Z (strongStarTopology Z)
    (Set.range (SubsetSelection.Completion.unit SubsetSelection.irreducible))
  have hZ_sober : QuasiSober Z :=
    SubsetSelection.isHSober_irreducible_iff_quasiSober.mp
      (SubsetSelection.isHSober_completion SubsetSelection.irreducible
        SubsetSelection.isIrreducible_irreducible X)
  have hZ_owf : IsOmegaWellFilteredSpace Z := IsOmegaWellFilteredSpace.of_quasiSober
  have hZ_hsob : SubsetSelection.kfOmega.IsHSober Z :=
    SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr hZ_owf
  refine Subset.antisymm ?_ ?_
  · have hC_ss_closed : IsStrongStarClosed C :=
      isClosed_strongStarTopology_iff.mp (@isClosed_closure Z (strongStarTopology Z) _)
    have hC_owf : IsOmegaWellFilteredSpace C :=
      (isOmegaWellFilteredSpace_subtype_iff_isStrongStarClosed C).mpr hC_ss_closed
    have hC_hsob : SubsetSelection.kfOmega.IsHSober C :=
      SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr hC_owf
    let uC : X → C := fun x ↦
      ⟨SubsetSelection.Completion.unit SubsetSelection.irreducible x,
        @subset_closure Z (strongStarTopology Z)
          (Set.range (SubsetSelection.Completion.unit SubsetSelection.irreducible)) _
          (Set.mem_range_self x)⟩
    have huC : Continuous uC :=
      (SubsetSelection.Completion.continuous_unit SubsetSelection.irreducible).subtype_mk _
    let r : SubsetSelection.kfOmega.Completion X → C :=
      SubsetSelection.Completion.lift hC_hsob uC huC
    have hr_cont : Continuous r := SubsetSelection.Completion.continuous_lift hC_hsob uC huC
    have hg1 : Subtype.val ∘ r =
        SubsetSelection.Completion.lift hZ_hsob
          (SubsetSelection.Completion.unit SubsetSelection.irreducible)
          (SubsetSelection.Completion.continuous_unit SubsetSelection.irreducible) :=
      SubsetSelection.Completion.eq_lift_of_comp_unit SubsetSelection.isIrreducible_kfOmega
        hZ_hsob (SubsetSelection.Completion.continuous_unit SubsetSelection.irreducible)
        (continuous_subtype_val.comp hr_cont) fun x ↦
          congrArg Subtype.val (SubsetSelection.Completion.lift_unit hC_hsob uC huC x)
    have hg2 : omegaWellFilterificationToSobrification (X := X) =
        SubsetSelection.Completion.lift hZ_hsob
          (SubsetSelection.Completion.unit SubsetSelection.irreducible)
          (SubsetSelection.Completion.continuous_unit SubsetSelection.irreducible) :=
      SubsetSelection.Completion.eq_lift_of_comp_unit SubsetSelection.isIrreducible_kfOmega
        hZ_hsob (SubsetSelection.Completion.continuous_unit SubsetSelection.irreducible)
        isEmbedding_omegaWellFilterificationToSobrification.continuous
        omegaWellFilterificationToSobrification_unit
    have hcomp : Subtype.val ∘ r = omegaWellFilterificationToSobrification (X := X) :=
      hg1.trans hg2.symm
    intro A hA
    let B : SubsetSelection.kfOmega.Completion X := ⟨A.carrier, A.isClosed, hA⟩
    have hBA : omegaWellFilterificationToSobrification B = A := SubsetSelection.Completion.ext rfl
    have hval : (r B).1 = A := (congrFun hcomp B).trans hBA
    exact hval ▸ (r B).2
  · have hW_eq : W = Set.range (omegaWellFilterificationToSobrification (X := X)) :=
      range_omegaWellFilterificationToSobrification.symm
    let e : SubsetSelection.kfOmega.Completion X ≃ₜ
        Set.range (omegaWellFilterificationToSobrification (X := X)) :=
      isEmbedding_omegaWellFilterificationToSobrification.toHomeomorph
    have hOWF_dom : SubsetSelection.kfOmega.IsHSober (SubsetSelection.kfOmega.Completion X) :=
      SubsetSelection.isHSober_completion SubsetSelection.kfOmega
        SubsetSelection.isIrreducible_kfOmega X
    have hOWF_rng : IsOmegaWellFilteredSpace
        (Set.range (omegaWellFilterificationToSobrification (X := X))) :=
      SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mp
        ((SubsetSelection.isHSober_congr e).mp hOWF_dom)
    have hW_ss_closed : IsStrongStarClosed W :=
      hW_eq ▸ @IsOmegaWellFilteredSpace.isStrongStarClosed Z _ _ _ hOWF_rng
    have hW_closed : @IsClosed Z (strongStarTopology Z) W :=
      isClosed_strongStarTopology_iff.mpr hW_ss_closed
    refine @closure_minimal Z (strongStarTopology Z) _ W ?_ hW_closed
    rintro _ ⟨x, rfl⟩
    exact SubsetSelection.isHDetermined_closure_singleton SubsetSelection.kfOmega x

/-- The range of `omegaWellFilterificationToSobrification` inside the standard sobrification $X^s$
equals the $\mathrm{strong}_*$-closure of the image of $\eta_X^{\omega-w}(X)$. -/
theorem range_omegaWellFilterificationToSobrification_eq_strongStarClosure
    (X : Type u) [TopologicalSpace X] [T0Space X] :
    Set.range (omegaWellFilterificationToSobrification (X := X)) =
      @closure (SubsetSelection.irreducible.Completion X)
        (strongStarTopology (SubsetSelection.irreducible.Completion X))
        (omegaWellFilterificationToSobrification ''
          Set.range (SubsetSelection.Completion.unit SubsetSelection.kfOmega)) := by
  have himg : omegaWellFilterificationToSobrification ''
      Set.range (SubsetSelection.Completion.unit SubsetSelection.kfOmega (X := X)) =
      Set.range (SubsetSelection.Completion.unit SubsetSelection.irreducible (X := X)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext omegaWellFilterificationToSobrification_unit)
  rw [range_omegaWellFilterificationToSobrification, himg]
  exact wdOmega_eq_strongStarClosure_range_unit X

end Theorem54

end Papers.arxiv_2409_01551
