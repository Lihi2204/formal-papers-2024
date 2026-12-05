module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice
public import Papers.arxiv_2401_16210.UnionLattice

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Full and Tight Intersection Lattices

This module formalizes full and tight intersection lattices, the tight formulation of the
Non-Cancelling Intersections ($\mathrm{NCI}$) conjecture, its equivalence with the general
$\mathrm{NCI}$ conjecture, the leaf-multiplicity theorem on full intersection lattices, and
full dot-algebra generation from non-trivial intersections on tight intersection lattices from
`tight.tex` (`arXiv:2401.16210`).

## Main declarations

- `Papers.arxiv_2401_16210.IsFull`, `Papers.arxiv_2401_16210.IsTight`: full and tight finite set
  families (`def:tight`), together
  with finiteness of $\bigcup \mathcal{F}$ for non-trivial tight families.
- `Papers.arxiv_2401_16210.TightNonCancellingIntersectionsConjecture`: the tight $\mathrm{NCI}$
  conjecture
  (`conj:tight`).
- `Papers.arxiv_2401_16210.isTight_principalDownsetFamily_of_isNonTrivial`,
  `Papers.arxiv_2401_16210.exists_tight_orderIso`:
  every intersection lattice is order-isomorphic to a tight intersection lattice (`lem:to-tight`).
- `Papers.arxiv_2401_16210.memDotAlgebra_nci_of_orderIso_of_isFull`: full intersection lattices
  transfer
  dot-algebra expressibility across order isomorphisms (`lem:from-full`).
- `Papers.arxiv_2401_16210.nonCancellingIntersectionsConjecture_iff_tight`: equivalence of
  `conj:general` and
  `conj:tight`.
- `Papers.arxiv_2401_16210.muCheck`,
  `Papers.arxiv_2401_16210.DotTree.mult_eq_muCheck_of_isValid_nti`,
`Papers.arxiv_2401_16210.mult_eq_neg_posetMu_of_isFull`: leaf multiplicity in any witnessing tree
  over
  $\mathrm{NTI}(L)$ for a full intersection lattice equals $-\mu_L(U, \hat{1})$
  (`prp:full-multiplicity`).
- `Papers.arxiv_2401_16210.memDotAlgebra_nti_of_subsingleton_minFiber`,
  `Papers.arxiv_2401_16210.memDotAlgebra_nti_of_isTight`:
  when every non-top element has at most one minimal point (in particular, on tight lattices),
  $\bullet(\mathrm{NTI}(L)) = 2^{\hat{1}_L}$ (`fact:annoyingfact`).

## Source correspondence

Source file: `tight.tex` (`arXiv:2401.16210`):

- `\label{def:tight}`: `Papers.arxiv_2401_16210.IsFull`, `Papers.arxiv_2401_16210.IsTight`,
  `Papers.arxiv_2401_16210.IsTight.isFull`,
  `Papers.arxiv_2401_16210.IsTight.finite_sUnion`, `Papers.arxiv_2401_16210.IsTight.finite_mem`.
- `\label{conj:tight}`: `Papers.arxiv_2401_16210.TightNonCancellingIntersectionsConjecture`.
- `\label{lem:to-tight}`:
  `Papers.arxiv_2401_16210.isTight_principalDownsetFamily_of_isNonTrivial`,
  `Papers.arxiv_2401_16210.exists_tight_orderIso`.
- `\label{lem:from-full}`: `Papers.arxiv_2401_16210.memDotAlgebra_nci_of_orderIso_of_isFull`,
  `Papers.arxiv_2401_16210.nonCancellingIntersectionsConjecture_iff_tight`.
- `\label{prp:full-multiplicity}`: `Papers.arxiv_2401_16210.muCheck`,
`Papers.arxiv_2401_16210.DotTree.mult_eq_muCheck_of_isValid_nti`,
  `Papers.arxiv_2401_16210.mult_eq_neg_posetMu_of_isFull`.
- `\label{fact:annoyingfact}`:
  `Papers.arxiv_2401_16210.memDotAlgebra_nti_of_subsingleton_minFiber`,
  `Papers.arxiv_2401_16210.memDotAlgebra_nti_of_isTight`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. Full and tight intersection lattices -/

section FullAndTight

variable {α : Type*} {F : Finset (Set α)}

/-- A finite set family $\mathcal{F}$ (or its intersection lattice $\mathbb{L}_{\mathcal{F}}$)
is *full* if every non-top element $U \neq \hat{1}$ has at least one element
$x \in \bigcup \mathcal{F}$ with $\min_{\mathbb{L}_{\mathcal{F}}}(x) = U$. -/
def IsFull (F : Finset (Set α)) : Prop :=
  ∀ U : IntersectionLattice F, U ≠ ⊤ → (minFiber F U).Nonempty

theorem isFull_def :
    IsFull F ↔ ∀ U : IntersectionLattice F, U ≠ ⊤ → (minFiber F U).Nonempty :=
  Iff.rfl

/-- A finite set family $\mathcal{F}$ (or its intersection lattice $\mathbb{L}_{\mathcal{F}}$)
is *tight* if every non-top element $U \neq \hat{1}$ has a unique element
$x \in \bigcup \mathcal{F}$ with $\min_{\mathbb{L}_{\mathcal{F}}}(x) = U$. -/
def IsTight (F : Finset (Set α)) : Prop :=
  ∀ U : IntersectionLattice F, U ≠ ⊤ → ∃! x : α, x ∈ minFiber F U

theorem isTight_def :
    IsTight F ↔ ∀ U : IntersectionLattice F, U ≠ ⊤ → ∃! x : α, x ∈ minFiber F U :=
  Iff.rfl

theorem IsTight.isFull (hT : IsTight F) : IsFull F :=
  fun U hU ↦ (hT U hU).exists

theorem IsTight.subsingleton_minFiber (hT : IsTight F) (U : IntersectionLattice F) (hU : U ≠ ⊤) :
    (minFiber F U).Subsingleton := by
  obtain ⟨x, _, hx_uniq⟩ := hT U hU
  intro y hy z hz
  exact (hx_uniq y hy).trans (hx_uniq z hz).symm

theorem finite_sUnion_of_subsingleton_minFiber (hF : IsNonTrivialFamily F)
    (hsub : ∀ U : IntersectionLattice F, U ≠ ⊤ → (minFiber F U).Subsingleton) :
    (⋃₀ (F : Set (Set α))).Finite := by
  have htop : (⋃₀ (F : Set (Set α))) =
      ⋃ U ∈ (Finset.univ : Finset (IntersectionLattice F)), minFiber F U := by
    have h := union_minFiber_eq (⊤ : IntersectionLattice F)
    rw [IntersectionLattice.top_val] at h
    rw [h]
    ext x
    simp
  rw [htop]
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun U _ ↦ ?_
  by_cases hU : U = ⊤
  · subst hU
    rw [minFiber_top_eq_empty hF]
    exact Set.finite_empty
  · exact (hsub U hU).finite

theorem IsTight.finite_sUnion (hF : IsNonTrivialFamily F) (hT : IsTight F) :
    (⋃₀ (F : Set (Set α))).Finite :=
  finite_sUnion_of_subsingleton_minFiber hF hT.subsingleton_minFiber

theorem IsTight.finite_mem (hF : IsNonTrivialFamily F) (hT : IsTight F) {X : Set α}
    (hX : X ∈ F) : X.Finite :=
  (hT.finite_sUnion hF).subset (Set.subset_sUnion_of_mem hX)

end FullAndTight

/-! ### 2. Tight formulation of the $\mathrm{NCI}$ conjecture -/

section TightConjecture

universe u in
/-- **The Non-Cancelling Intersections Conjecture (Formulation II)**: for every tight
intersection lattice $\mathbb{L}_{\mathcal{F}}$ (with $\mathcal{F}$ non-trivial),
$\hat{1}_{\mathbb{L}_{\mathcal{F}}} \in \bullet(\mathrm{NCI}(\mathbb{L}_{\mathcal{F}}))$. -/
def TightNonCancellingIntersectionsConjecture : Prop :=
  ∀ {α : Type u} {F : Finset (Set α)},
    IsNonTrivialFamily F → IsTight F →
      MemDotAlgebra (nci F : Set (Set α)) (⋃₀ (F : Set (Set α)))

universe u in
theorem tightNonCancellingIntersectionsConjecture_def :
    TightNonCancellingIntersectionsConjecture.{u} ↔
      ∀ {α : Type u} {F : Finset (Set α)},
        IsNonTrivialFamily F → IsTight F →
          MemDotAlgebra (nci F : Set (Set α)) (⋃₀ (F : Set (Set α))) :=
  Iff.rfl

end TightConjecture

/-! ### 3. Reduction to tight intersection lattices (`lem:to-tight` and `lem:from-full`) -/

section ReductionToTight

/-- The principal downset family `principalDownsetFamily` of the intersection lattice of a
non-trivial set family `F` is non-trivial and tight (`lem:to-tight`). -/
theorem isTight_principalDownsetFamily_of_isNonTrivial {α : Type*} {F : Finset (Set α)}
    (hF : IsNonTrivialFamily F) :
    IsTight (principalDownsetFamily (L := IntersectionLattice F)) := by
  have hsup := IntersectionLattice.exists_sup_eq_top_of_isNonTrivial hF
  let F' := principalDownsetFamily (L := IntersectionLattice F)
  have hF' : IsNonTrivialFamily F' := isNonTrivialFamily_principalDownsetFamily_iff.2 hsup
  let e := orderIsoPrincipalDownsetIntersectionLattice hsup
  have hmin_eq : ∀ U : IntersectionLattice F, U ≠ ⊤ → minContaining F' U = e U := by
    intro U hU
    have hx : U ∈ ⋃₀ (F' : Set (Set (IntersectionLattice F))) := by
      rw [sUnion_principalDownsetFamily]
      exact hU
    refine le_antisymm ?_ ?_
    · rw [minContaining_le_iff hx (e U),
        orderIsoPrincipalDownsetIntersectionLattice_apply_of_ne_top hsup hU]
      exact Set.mem_Iic.2 le_rfl
    · have hne : minContaining F' U ≠ ⊤ := minContaining_ne_top hF' hx
      let W := e.symm (minContaining F' U)
      have hWne : W ≠ ⊤ := fun hW ↦ hne (by
        have heq := congrArg e hW
        rw [e.apply_symm_apply, orderIsoPrincipalDownsetIntersectionLattice_top] at heq
        exact heq)
      have hmem : U ∈ (minContaining F' U).1 := mem_minContaining hx
      have heW : minContaining F' U = e W := (e.apply_symm_apply _).symm
      rw [heW, orderIsoPrincipalDownsetIntersectionLattice_apply_of_ne_top hsup hWne] at hmem
      have hle : U ≤ W := Set.mem_Iic.1 hmem
      simpa only [heW] using e.monotone hle
  intro V hV
  let U := e.symm V
  have hU : U ≠ ⊤ := fun hUtop ↦ hV (by
    have heq := congrArg e hUtop
    rw [e.apply_symm_apply, orderIsoPrincipalDownsetIntersectionLattice_top] at heq
    exact heq)
  have heU : e U = V := e.apply_symm_apply V
  refine ⟨U, mem_minFiber.2 ⟨?_, ?_⟩, ?_⟩
  · rw [sUnion_principalDownsetFamily]
    exact hU
  · rw [hmin_eq U hU, heU]
  · intro U' hU'mem
    rw [mem_minFiber, sUnion_principalDownsetFamily] at hU'mem
    rcases hU'mem with ⟨hxU', hminU'⟩
    rw [hmin_eq U' hxU'] at hminU'
    exact e.injective (hminU'.trans heU.symm)

/-- **Lemma `lem:to-tight`**: for every non-trivial set family `F`, there exists a non-trivial tight
set family `F'` (in the same universe) whose intersection lattice is order-isomorphic to
`IntersectionLattice F`. -/
theorem exists_tight_orderIso {α : Type*} {F : Finset (Set α)} (hF : IsNonTrivialFamily F) :
    ∃ F' : Finset (Set (IntersectionLattice F)),
      IsNonTrivialFamily F' ∧ IsTight F' ∧
        Nonempty (IntersectionLattice F ≃o IntersectionLattice F') :=
  have hsup := IntersectionLattice.exists_sup_eq_top_of_isNonTrivial hF
  ⟨principalDownsetFamily (L := IntersectionLattice F),
    isNonTrivialFamily_principalDownsetFamily_iff.2 hsup,
    isTight_principalDownsetFamily_of_isNonTrivial hF,
    ⟨orderIsoPrincipalDownsetIntersectionLattice hsup⟩⟩

/-- **Lemma `lem:from-full`**: if two intersection-lattice carriers `IntersectionLattice F` and
`IntersectionLattice F'` are order-isomorphic, `F` is non-trivial, `F'` is full, and
$\hat{1}_{L'} \in \bullet(\mathrm{NCI}(L'))$, then $\hat{1}_L \in \bullet(\mathrm{NCI}(L))$. -/
theorem memDotAlgebra_nci_of_orderIso_of_isFull {α β : Type*} {F : Finset (Set α)}
    {F' : Finset (Set β)} (hF : IsNonTrivialFamily F)
    (hfull : IsFull F') (e : IntersectionLattice F ≃o IntersectionLattice F')
    (hmem : MemDotAlgebra (nci F' : Set (Set β)) (⋃₀ (F' : Set (Set β)))) :
    MemDotAlgebra (nci F : Set (Set α)) (⋃₀ (F : Set (Set α))) := by
  classical
  let g : α → Option β := fun x ↦
    if hx : x ∈ ⋃₀ (F : Set (Set α)) then
      let V : IntersectionLattice F' := e (minContaining F x)
      have hVne : V ≠ ⊤ :=
        fun heq ↦ minContaining_ne_top hF hx (e.injective (heq.trans e.map_top.symm))
      Option.some (Classical.choose (hfull V hVne))
    else none
  have hpre : ∀ U' : IntersectionLattice F',
      g ⁻¹' (Option.some '' U'.1) = (e.symm U').1 := by
    intro U'
    ext x
    simp only [Set.mem_preimage, Set.mem_image, g]
    split_ifs with hx
    · constructor
      · rintro ⟨y, hyU', hy⟩
        have hVne : e (minContaining F x) ≠ ⊤ :=
          fun heq ↦ minContaining_ne_top hF hx (e.injective (heq.trans e.map_top.symm))
        have hyeq : y = Classical.choose (hfull (e (minContaining F x)) hVne) :=
          Option.some.inj hy
        subst hyeq
        have hspec := Classical.choose_spec (hfull (e (minContaining F x)) hVne)
        rw [mem_minFiber] at hspec
        have hle' : e (minContaining F x) ≤ U' := by
          rw [← hspec.2]
          exact (minContaining_le_iff hspec.1 U').2 hyU'
        have hle : minContaining F x ≤ e.symm U' := by
          simpa using e.symm.monotone hle'
        exact (minContaining_le_iff hx (e.symm U')).1 hle
      · intro hxU
        have hspec := Classical.choose_spec (hfull (e (minContaining F x))
          (fun heq ↦ minContaining_ne_top hF hx (e.injective (heq.trans e.map_top.symm))))
        rw [mem_minFiber] at hspec
        have hle : minContaining F x ≤ e.symm U' := (minContaining_le_iff hx (e.symm U')).2 hxU
        have hle' : e (minContaining F x) ≤ U' := by
          simpa using e.monotone hle
        rw [← hspec.2] at hle'
        exact ⟨_, (minContaining_le_iff hspec.1 U').1 hle', rfl⟩
    · constructor
      · rintro ⟨_, _, hnone⟩
        cases hnone
      · intro hxU
        exfalso
        exact hx (subset_sUnion_of_mem_intersectionLatticeCarrier (e.symm U').2 hxU)
  have himg : MemDotAlgebra (Set.image Option.some '' (nci F' : Set (Set β)))
      (Option.some '' ⋃₀ (F' : Set (Set β))) :=
    hmem.image (f := Option.some) (fun _ _ ↦ Option.some.inj)
  have hpre_mem : MemDotAlgebra
      (Set.preimage g '' (Set.image Option.some '' (nci F' : Set (Set β))))
      (g ⁻¹' (Option.some '' ⋃₀ (F' : Set (Set β)))) :=
    himg.preimage g
  have hsUnion_eq : g ⁻¹' (Option.some '' ⋃₀ (F' : Set (Set β))) = ⋃₀ (F : Set (Set α)) := by
    have h := hpre ⊤
    rw [IntersectionLattice.top_val, e.symm.map_top, IntersectionLattice.top_val] at h
    exact h
  rw [hsUnion_eq] at hpre_mem
  refine hpre_mem.mono ?_
  rintro S ⟨Y, ⟨U', hU'mem, rfl⟩, rfl⟩
  obtain ⟨hU'car, hU'ne, hU'mu⟩ := mem_nci_iff.1 (Finset.mem_coe.1 hU'mem)
  let U'L : IntersectionLattice F' := ⟨U', hU'car⟩
  have hU_eq := hpre U'L
  change g ⁻¹' (Option.some '' U') = (e.symm U'L).1 at hU_eq
  rw [hU_eq]
  refine Finset.mem_coe.2 (coe_mem_nci_iff.2 ⟨?_, ?_⟩)
  · intro htop
    apply hU'ne
    have heq := congrArg e htop
    rw [e.apply_symm_apply, e.map_top] at heq
    exact congrArg Subtype.val heq
  · have hmap := posetMu_orderIso_map e.symm U'L ⊤
    rw [e.symm.map_top] at hmap
    rw [hmap]
    exact hU'mu

universe u in
/-- **Equivalence of Formulations I and II**: the $\mathrm{NCI}$ conjecture holds in general
if and only if it holds for tight intersection lattices. -/
theorem nonCancellingIntersectionsConjecture_iff_tight :
    NonCancellingIntersectionsConjecture.{u} ↔ TightNonCancellingIntersectionsConjecture.{u} := by
  rw [nonCancellingIntersectionsConjecture_def, tightNonCancellingIntersectionsConjecture_def]
  constructor
  · intro hNCI α F hF _
    exact hNCI hF
  · intro hTight α F hF
    obtain ⟨F', hF', hT', ⟨e⟩⟩ := exists_tight_orderIso hF
    exact memDotAlgebra_nci_of_orderIso_of_isFull hF hT'.isFull e (hTight hF' hT')

end ReductionToTight

/-! ### 4. Leaf multiplicities on full intersection lattices (`prp:full-multiplicity`) -/

section FullMultiplicity

variable {α : Type*} {F : Finset (Set α)}

/-- Auxiliary function $\check{\mu}_{L, X} : L \to \mathbb{Z}$ from the proof of
`prp:full-multiplicity`, defined by top-down recursion on a full intersection lattice `F`. -/
noncomputable def muCheck (F : Finset (Set α)) (hfull : IsFull F) (X : Set α) :
    IntersectionLattice F → ℤ :=
  let : DecidableEq (IntersectionLattice F) := Classical.decEq _
  WellFounded.fix (measure fun U : IntersectionLattice F ↦ (Finset.Ioi U).card).wf fun U rec ↦
    if hU : U = ⊤ then 0
    else
      let xU := Classical.choose (isFull_def.1 hfull U hU)
      let : Decidable (xU ∈ X) := Classical.propDecidable _
      (if xU ∈ X then 1 else 0) -
        ∑ U' ∈ (Finset.Ioi U).attach,
          rec U'.1 (Finset.card_lt_card (Finset.Ioi_ssubset_Ioi (Finset.mem_Ioi.1 U'.2)))

theorem muCheck_top (F : Finset (Set α)) (hfull : IsFull F) (X : Set α) :
    muCheck F hfull X ⊤ = 0 := by
  classical
  dsimp only [muCheck]
  rw [WellFounded.fix_eq]
  simp

theorem muCheck_eq_of_ne_top (F : Finset (Set α)) (hfull : IsFull F) (X : Set α)
    {U : IntersectionLattice F} (hU : U ≠ ⊤) :
    let : Decidable (Classical.choose (isFull_def.1 hfull U hU) ∈ X) := Classical.propDecidable _
    muCheck F hfull X U =
      (if Classical.choose (isFull_def.1 hfull U hU) ∈ X then 1 else 0) -
        ∑ U' ∈ Finset.Ioi U, muCheck F hfull X U' := by
  classical
  dsimp only [muCheck]
  rw [WellFounded.fix_eq, dite_eq_right hU]
  congr 1
  exact Finset.sum_attach (Finset.Ioi U) fun U' ↦ muCheck F hfull X U'

private lemma muCheck_induct {F : Finset (Set α)} {P : IntersectionLattice F → Prop}
    (hstep : ∀ U : IntersectionLattice F, (∀ U' ∈ Finset.Ioi U, P U') → P U)
    (U : IntersectionLattice F) : P U := by
  classical
  induction hn : (Finset.Ioi U).card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    refine hstep U fun U' hU' ↦ ?_
    have hlt : (Finset.Ioi U').card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.Ioi_ssubset_Ioi (Finset.mem_Ioi.1 hU'))
    exact ih _ hlt U' rfl

/-- Property (1) of $\check{\mu}$: $\check{\mu}_{L, \emptyset}(U) = 0$ for all $U$. -/
theorem muCheck_empty (F : Finset (Set α)) (hfull : IsFull F) (U : IntersectionLattice F) :
    muCheck F hfull ∅ U = 0 := by
  classical
  refine muCheck_induct (P := fun U ↦ muCheck F hfull ∅ U = 0) (fun U ih ↦ ?_) U
  by_cases hU : U = ⊤
  · subst hU
    exact muCheck_top F hfull ∅
  · rw [muCheck_eq_of_ne_top F hfull ∅ hU]
    simp [Finset.sum_eq_zero ih]

/-- Property (2) of $\check{\mu}$: $\check{\mu}_{L, \hat{1}}(U) = -\mu_L(U, \hat{1})$ for every
$U \in \mathrm{NTI}(L)$. -/
theorem muCheck_sUnion_eq_neg_posetMu (F : Finset (Set α)) (hfull : IsFull F)
    {U : IntersectionLattice F} (hU : U ≠ ⊤) :
    muCheck F hfull (⋃₀ (F : Set (Set α))) U = -posetMu U ⊤ := by
  classical
  have hgen : ∀ V : IntersectionLattice F, V ≠ ⊤ →
      muCheck F hfull (⋃₀ (F : Set (Set α))) V = -posetMu V ⊤ := by
    refine muCheck_induct
      (P := fun V ↦ V ≠ ⊤ → muCheck F hfull (⋃₀ (F : Set (Set α))) V = -posetMu V ⊤)
      (fun V ih hV ↦ ?_)
    rw [muCheck_eq_of_ne_top F hfull _ hV]
    have hspec := Classical.choose_spec (isFull_def.1 hfull V hV)
    rw [mem_minFiber] at hspec
    rw [ite_eq_left hspec.1]
    have hIoi : Finset.Ioi V = insert ⊤ (Finset.Ioo V ⊤) := by
      ext W
      simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_Ioo]
      constructor
      · intro hVW
        rcases eq_or_lt_of_le (le_top : W ≤ ⊤) with rfl | hW
        · exact Or.inl rfl
        · exact Or.inr ⟨hVW, hW⟩
      · rintro (rfl | ⟨hVW, _⟩)
        · exact lt_of_le_of_ne le_top hV
        · exact hVW
    have htop_not : (⊤ : IntersectionLattice F) ∉ Finset.Ioo V ⊤ := by simp
    rw [hIoi, Finset.sum_insert htop_not, muCheck_top, zero_add]
    have hsum : ∑ W ∈ Finset.Ioo V ⊤, muCheck F hfull (⋃₀ (F : Set (Set α))) W =
        ∑ W ∈ Finset.Ioo V ⊤, (-posetMu W ⊤) := by
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      have hWtop : W ≠ ⊤ := (Finset.mem_Ioo.1 hW).2.ne
      exact ih W (Finset.mem_Ioi.2 (Finset.mem_Ioo.1 hW).1) hWtop
    rw [hsum, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [posetMu_eq_neg_sum_Ioc_of_ne hV]
    have hIoc : Finset.Ioc V ⊤ = insert ⊤ (Finset.Ioo V ⊤) := by
      ext W
      simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
      constructor
      · rintro ⟨hVW, _⟩
        rcases eq_or_lt_of_le (le_top : W ≤ ⊤) with rfl | hW
        · exact Or.inl rfl
        · exact Or.inr ⟨hVW, hW⟩
      · rintro (rfl | ⟨hVW, hW⟩)
        · exact ⟨lt_of_le_of_ne le_top hV, le_rfl⟩
        · exact ⟨hVW, hW.le⟩
    rw [hIoc, Finset.sum_insert htop_not, posetMu_self]
    ring
  exact hgen U hU

/-- Property (3a) of $\check{\mu}$: linearity under disjoint union. -/
theorem muCheck_union_of_disjoint (F : Finset (Set α)) (hfull : IsFull F)
    {X₁ X₂ : Set α} (hdisj : Disjoint X₁ X₂) (U : IntersectionLattice F) :
    muCheck F hfull (X₁ ∪ X₂) U = muCheck F hfull X₁ U + muCheck F hfull X₂ U := by
  classical
  refine muCheck_induct
    (P := fun U ↦ muCheck F hfull (X₁ ∪ X₂) U = muCheck F hfull X₁ U + muCheck F hfull X₂ U)
    (fun U ih ↦ ?_) U
  by_cases hU : U = ⊤
  · subst hU
    simp [muCheck_top]
  · rw [muCheck_eq_of_ne_top F hfull _ hU, muCheck_eq_of_ne_top F hfull X₁ hU,
      muCheck_eq_of_ne_top F hfull X₂ hU]
    have hsum : ∑ U' ∈ Finset.Ioi U, muCheck F hfull (X₁ ∪ X₂) U' =
        ∑ U' ∈ Finset.Ioi U, (muCheck F hfull X₁ U' + muCheck F hfull X₂ U') :=
      Finset.sum_congr rfl ih
    rw [hsum, Finset.sum_add_distrib]
    set x := Classical.choose (isFull_def.1 hfull U hU)
    by_cases hx1 : x ∈ X₁ <;> by_cases hx2 : x ∈ X₂
    · exfalso
      exact Set.disjoint_left.mp hdisj hx1 hx2
    · simp [hx1, hx2]
      ring
    · simp [hx1, hx2]
      ring
    · simp [hx1, hx2]
      ring

/-- Property (3b) of $\check{\mu}$: linearity under subset complement. -/
theorem muCheck_sdiff_of_subset (F : Finset (Set α)) (hfull : IsFull F)
    {X₁ X₂ : Set α} (hsub : X₂ ⊆ X₁) (U : IntersectionLattice F) :
    muCheck F hfull (X₁ \ X₂) U = muCheck F hfull X₁ U - muCheck F hfull X₂ U := by
  classical
  refine muCheck_induct
    (P := fun U ↦ muCheck F hfull (X₁ \ X₂) U = muCheck F hfull X₁ U - muCheck F hfull X₂ U)
    (fun U ih ↦ ?_) U
  by_cases hU : U = ⊤
  · subst hU
    simp [muCheck_top]
  · rw [muCheck_eq_of_ne_top F hfull _ hU, muCheck_eq_of_ne_top F hfull X₁ hU,
      muCheck_eq_of_ne_top F hfull X₂ hU]
    have hsum : ∑ U' ∈ Finset.Ioi U, muCheck F hfull (X₁ \ X₂) U' =
        ∑ U' ∈ Finset.Ioi U, (muCheck F hfull X₁ U' - muCheck F hfull X₂ U') :=
      Finset.sum_congr rfl ih
    rw [hsum, Finset.sum_sub_distrib]
    set x := Classical.choose (isFull_def.1 hfull U hU)
    by_cases hx1 : x ∈ X₁ <;> by_cases hx2 : x ∈ X₂
    · simp [hx1, hx2]
    · simp [hx1, hx2]
      ring
    · exfalso
      exact hx1 (hsub hx2)
    · simp [hx1, hx2]
      ring

/-- Property (4) of $\check{\mu}$: for every non-top element $V \in \mathrm{NTI}(L)$ and every
$U \in L$, $\check{\mu}_{L, V}(U)$ equals $1$ if $U = V$ and $0$ otherwise. -/
theorem muCheck_mem_nti (F : Finset (Set α)) (hfull : IsFull F)
    {V : IntersectionLattice F} (hV : V ≠ ⊤) (U : IntersectionLattice F) :
    muCheck F hfull V.1 U = if U = V then 1 else 0 := by
  classical
  refine muCheck_induct
    (P := fun U ↦ muCheck F hfull V.1 U = if U = V then 1 else 0) (fun U ih ↦ ?_) U
  by_cases hU : U = ⊤
  · subst hU
    rw [muCheck_top, ite_eq_right hV.symm]
  · rw [muCheck_eq_of_ne_top F hfull V.1 hU]
    have hspec := Classical.choose_spec (isFull_def.1 hfull U hU)
    rw [mem_minFiber] at hspec
    have hxV : Classical.choose (isFull_def.1 hfull U hU) ∈ V.1 ↔ U ≤ V := by
      have hmin_eq : minContaining F (Classical.choose (isFull_def.1 hfull U hU)) = U := hspec.2
      rw [← minContaining_le_iff hspec.1 V, hmin_eq]
    have hsum : ∑ U' ∈ Finset.Ioi U, muCheck F hfull V.1 U' =
        ∑ U' ∈ Finset.Ioi U, if U' = V then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl ih
    rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_Ioi]
    by_cases hUV : U = V
    · subst hUV
      simp [hxV.2 le_rfl]
    · rw [ite_eq_right hUV]
      by_cases hlt : U < V
      · have hle : U ≤ V := hlt.le
        simp [hxV.2 hle, hlt]
      · have hnle : ¬ U ≤ V := fun h ↦ hlt (lt_of_le_of_ne h hUV)
        simp [hxV, hnle, hlt]

/-- Bottom-up tree invariant for `prp:full-multiplicity`: for any valid witnessing tree `T` over
$\mathrm{NTI}(L)$ on a full intersection lattice, `T.mult U.1 = muCheck F hfull T.eval U` for all
$U \in \mathrm{NTI}(L)$. -/
theorem DotTree.mult_eq_muCheck_of_isValid_nti {F : Finset (Set α)} (hfull : IsFull F)
    {T : DotTree α} (hT : T.IsValid (nti F : Set (Set α)))
    {U : IntersectionLattice F} (hU : U ≠ ⊤) :
    T.mult U.1 = muCheck F hfull T.eval U := by
  match T with
  | .empty =>
      rw [DotTree.mult_empty, DotTree.eval_empty, muCheck_empty]
      classical
      rw [ite_eq_right]
      intro h0
      have hspec := Classical.choose_spec (isFull_def.1 hfull U hU)
      have hmem : Classical.choose (isFull_def.1 hfull U hU) ∈ U.1 := minFiber_subset_val U hspec
      rw [← h0] at hmem
      exact hmem
  | .leaf V =>
      rw [DotTree.eval_leaf, DotTree.mult_leaf]
      have hV := (DotTree.isValid_leaf (nti F : Set (Set α)) V).1 hT
      obtain ⟨hVcar, hVne⟩ := mem_nti_iff.1 (Finset.mem_coe.1 hV)
      let VL : IntersectionLattice F := ⟨V, hVcar⟩
      have hVLne : VL ≠ ⊤ := fun heq ↦ hVne (congrArg Subtype.val heq)
      rw [muCheck_mem_nti F hfull hVLne U]
      classical
      have heq_iff : V = U.1 ↔ U = VL := by
        constructor
        · intro h
          exact Subtype.ext h.symm
        · intro h
          exact (congrArg Subtype.val h).symm
      simp [heq_iff]
  | .disjUnion cs =>
      rw [DotTree.isValid_disjUnion] at hT
      rw [DotTree.mult_disjUnion, DotTree.eval_disjUnion]
      rcases hT with ⟨hcs, hpair⟩
      have hih : ∀ t ∈ cs, t.mult U.1 = muCheck F hfull t.eval U :=
        fun t ht ↦ DotTree.mult_eq_muCheck_of_isValid_nti hfull (hcs t ht) hU
      have hfold : ∀ (l : List (DotTree α)),
          (∀ t ∈ l, t.IsValid (nti F : Set (Set α))) →
          (l.map DotTree.eval).Pairwise Disjoint →
          (∀ t ∈ l, t.mult U.1 = muCheck F hfull t.eval U) →
          (l.map (fun t ↦ t.mult U.1)).sum =
            muCheck F hfull ((l.map DotTree.eval).foldr (· ∪ ·) ∅) U := by
        intro l hl hp htl
        induction l with
        | nil =>
            simp [muCheck_empty]
        | cons t ts ih =>
            rw [List.map_cons, List.pairwise_cons] at hp
            rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons]
            have hdisj : Disjoint t.eval ((ts.map DotTree.eval).foldr (· ∪ ·) ∅) := by
              rw [Set.disjoint_left]
              intro x hxt hxfold
              have hex : ∃ s ∈ ts, x ∈ s.eval := by
                clear hl htl ih hp
                induction ts with
                | nil => cases hxfold
                | cons r rs ihr =>
                    rcases hxfold with hxr | hxrs
                    · exact ⟨r, List.mem_cons_self, hxr⟩
                    · obtain ⟨s, hs, hxs⟩ := ihr hxrs
                      exact ⟨s, List.mem_cons_of_mem r hs, hxs⟩
              obtain ⟨s, hs, hxs⟩ := hex
              exact Set.disjoint_left.mp (hp.1 s.eval (List.mem_map_of_mem hs)) hxt hxs
            rw [muCheck_union_of_disjoint F hfull hdisj,
              htl t List.mem_cons_self,
              ih (fun r hr ↦ hl r (List.mem_cons_of_mem t hr)) hp.2
                (fun r hr ↦ htl r (List.mem_cons_of_mem t hr))]
      exact hfold cs hcs hpair hih
  | .sdiff l r =>
      rw [DotTree.isValid_sdiff] at hT
      rw [DotTree.mult_sdiff, DotTree.eval_sdiff,
        muCheck_sdiff_of_subset F hfull hT.2.2,
        DotTree.mult_eq_muCheck_of_isValid_nti hfull hT.1 hU,
        DotTree.mult_eq_muCheck_of_isValid_nti hfull hT.2.1 hU]

/-- **Proposition `prp:full-multiplicity`**: if $L = \mathbb{L}_{\mathcal{F}}$ is a full
intersection lattice and $T$ is a valid witnessing tree over $\mathrm{NTI}(L)$ evaluating to
$\hat{1}_L = \bigcup \mathcal{F}$, then $\mathrm{mult}_T(U) = -\mu_L(U, \hat{1})$ for every
$U \in \mathrm{NTI}(L)$. -/
theorem mult_eq_neg_posetMu_of_isFull {F : Finset (Set α)} (hfull : IsFull F)
    {T : DotTree α} (hT : T.IsValid (nti F : Set (Set α)))
    (heval : T.eval = ⋃₀ (F : Set (Set α))) {U : Set α} (hU : U ∈ nti F) :
    T.mult U = -posetMu (⟨U, (mem_nti_iff.1 hU).1⟩ : IntersectionLattice F) ⊤ := by
  let UL : IntersectionLattice F := ⟨U, (mem_nti_iff.1 hU).1⟩
  have hULne : UL ≠ ⊤ := fun heq ↦ (mem_nti_iff.1 hU).2 (congrArg Subtype.val heq)
  change T.mult UL.1 = -posetMu UL ⊤
  rw [DotTree.mult_eq_muCheck_of_isValid_nti hfull hT hULne, heval,
    muCheck_sUnion_eq_neg_posetMu F hfull hULne]

end FullMultiplicity

/-! ### 5. Full generation from $\mathrm{NTI}(L)$ on tight lattices (`fact:annoyingfact`) -/

section TightGeneration

variable {α : Type*} {F : Finset (Set α)}

private lemma memDotAlgebra_lower_aux
    (hsub : ∀ U : IntersectionLattice F, U ≠ ⊤ → (minFiber F U).Subsingleton) :
    ∀ (n : ℕ) (D : Finset (IntersectionLattice F)),
      D.card ≤ n → IsLowerSet (D : Set (IntersectionLattice F)) →
      (⊤ : IntersectionLattice F) ∉ D →
      ∀ X : Set α, X ⊆ ⋃ U ∈ D, minFiber F U →
        MemDotAlgebra ((D.image Subtype.val : Finset (Set α)) : Set (Set α)) X := by
  classical
  intro n
  induction n with
  | zero =>
      intro D hcard _ _ X hX
      have hD0 : D = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      subst hD0
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at hX
      subst hX
      exact .empty
  | succ n ih =>
      intro D hcard hlower htop X hX
      by_cases hDe : D = ∅
      · subst hDe
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.subset_empty_iff] at hX
        subst hX
        exact .empty
      · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.2 hDe
        obtain ⟨U, hUD, hUmax⟩ :=
          D.exists_max_image (fun V : IntersectionLattice F ↦ (Finset.Iic V).card) hDne
        have hUmax_poset : ∀ V ∈ D, U ≤ V → V = U := by
          intro V hVD hUV
          by_contra hne
          have hlt : Finset.Iic U ⊂ Finset.Iic V :=
            Finset.ssubset_iff_subset_ne.2 ⟨Finset.Iic_subset_Iic.2 hUV, fun heq ↦ by
              have hmem : V ∈ Finset.Iic U := heq ▸ Finset.mem_Iic.2 le_rfl
              exact hne (le_antisymm (Finset.mem_Iic.1 hmem) hUV)⟩
          have hcard_lt : (Finset.Iic U).card < (Finset.Iic V).card := Finset.card_lt_card hlt
          exact absurd (hUmax V hVD) (not_le_of_gt hcard_lt)
        let D' := D.erase U
        have hD'card : D'.card ≤ n := by
          have hcard_eq : D'.card = D.card - 1 := Finset.card_erase_of_mem hUD
          omega
        have hD'lower : IsLowerSet (D' : Set (IntersectionLattice F)) := by
          intro V W hWV hVD'
          rw [Finset.mem_coe, Finset.mem_erase] at hVD' ⊢
          refine ⟨fun hWU ↦ hVD'.1 (hUmax_poset V hVD'.2 (hWU ▸ hWV)), hlower hWV hVD'.2⟩
        have hD'top : (⊤ : IntersectionLattice F) ∉ D' := fun h ↦ htop (Finset.erase_subset _ _ h)
        have hD'sub : ((D'.image Subtype.val : Finset (Set α)) : Set (Set α)) ⊆
            ((D.image Subtype.val : Finset (Set α)) : Set (Set α)) := by
          intro Y hY
          rw [Finset.mem_coe, Finset.mem_image] at hY ⊢
          obtain ⟨V, hVD', rfl⟩ := hY
          exact ⟨V, Finset.erase_subset _ _ hVD', rfl⟩
        have hUne : U ≠ ⊤ := fun heq ↦ htop (heq ▸ hUD)
        by_cases hfib : (minFiber F U).Nonempty
        · obtain ⟨x, hxU⟩ := hfib
          have hU_sdiff : U.1 \ {x} ⊆ ⋃ V ∈ D', minFiber F V := by
            intro y ⟨hyU, hyx⟩
            have hy_union : y ∈ ⋃₀ (F : Set (Set α)) :=
              subset_sUnion_of_mem_intersectionLatticeCarrier U.2 hyU
            let V := minContaining F y
            have hVU : V ≤ U := (minContaining_le_iff hy_union U).2 hyU
            have hVne : V ≠ U :=
              fun heq ↦ hyx (hsub U hUne (mem_minFiber.2 ⟨hy_union, heq⟩) hxU)
            have hVD' : V ∈ D' := Finset.mem_erase.2 ⟨hVne, hlower hVU hUD⟩
            exact Set.mem_biUnion hVD' (mem_minFiber.2 ⟨hy_union, rfl⟩)
          have hU_sdiff_mem : MemDotAlgebra
              ((D.image Subtype.val : Finset (Set α)) : Set (Set α)) (U.1 \ {x}) :=
            (ih D' hD'card hD'lower hD'top (U.1 \ {x}) hU_sdiff).mono hD'sub
          have hU_mem : MemDotAlgebra
              ((D.image Subtype.val : Finset (Set α)) : Set (Set α)) U.1 :=
            .mem (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hUD))
          have hsing : MemDotAlgebra
              ((D.image Subtype.val : Finset (Set α)) : Set (Set α)) {x} := by
            have hxUval : x ∈ U.1 := minFiber_subset_val U hxU
            have heq : U.1 \ (U.1 \ {x}) = {x} := by
              ext y
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun ⟨hyU, hy⟩ ↦ by by_contra hne; exact hy ⟨hyU, hne⟩,
                fun hy ↦ ⟨hy ▸ hxUval, fun h ↦ h.2 hy⟩⟩
            rw [← heq]
            exact .sdiff hU_mem hU_sdiff_mem Set.sdiff_subset
          have hXsdiff : X \ {x} ⊆ ⋃ V ∈ D', minFiber F V := by
            intro y ⟨hyX, hyx⟩
            have hyUnion := hX hyX
            rw [Set.mem_iUnion] at hyUnion
            obtain ⟨V, hV⟩ := hyUnion
            rw [Set.mem_iUnion] at hV
            obtain ⟨hVD, hyV⟩ := hV
            have hVU : V ≠ U := fun heq ↦ hyx (hsub U hUne (heq ▸ hyV) hxU)
            exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hVU, hVD⟩) hyV
          have hXsdiff_mem : MemDotAlgebra
              ((D.image Subtype.val : Finset (Set α)) : Set (Set α)) (X \ {x}) :=
            (ih D' hD'card hD'lower hD'top (X \ {x}) hXsdiff).mono hD'sub
          by_cases hxX : x ∈ X
          · have heq : (X \ {x}) ∪ {x} = X :=
              Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 hxX)
            rw [← heq]
            exact .disjUnion hXsdiff_mem hsing Set.disjoint_sdiff_left
          · have heq : X \ {x} = X := Set.sdiff_singleton_eq_self hxX
            rwa [heq] at hXsdiff_mem
        · rw [Set.not_nonempty_iff_eq_empty] at hfib
          have hXD' : X ⊆ ⋃ V ∈ D', minFiber F V := by
            intro y hyX
            obtain ⟨V, hV⟩ := Set.mem_iUnion.1 (hX hyX)
            obtain ⟨hVD, hyV⟩ := Set.mem_iUnion.1 hV
            have hVU : V ≠ U := fun heq ↦ by
              rw [heq, hfib] at hyV
              exact hyV
            exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hVU, hVD⟩) hyV
          exact (ih D' hD'card hD'lower hD'top X hXD').mono hD'sub

/-- **Fact `fact:annoyingfact` (subsingleton-fiber generalization)**: if `F` is a non-trivial set
family such that at most one element of $\bigcup \mathcal{F}$ has $\min_L(x) = U$ for every
$U \neq \hat{1}$, then every subset of $\bigcup \mathcal{F}$ belongs to $\bullet(\mathrm{NTI}(L))$.
-/
theorem memDotAlgebra_nti_of_subsingleton_minFiber (hF : IsNonTrivialFamily F)
    (hsub : ∀ U : IntersectionLattice F, U ≠ ⊤ → (minFiber F U).Subsingleton)
    {X : Set α} (hX : X ⊆ ⋃₀ (F : Set (Set α))) :
    MemDotAlgebra (nti F : Set (Set α)) X := by
  classical
  have hlower : IsLowerSet (nonTopElems F : Set (IntersectionLattice F)) := by
    intro U V hVU hU
    rw [Finset.mem_coe, mem_nonTopElems] at hU ⊢
    exact fun hVtop ↦ hU (top_unique (hVtop ▸ hVU))
  have htop : (⊤ : IntersectionLattice F) ∉ nonTopElems F := top_notMem_nonTopElems F
  have hXsub : X ⊆ ⋃ U ∈ nonTopElems F, minFiber F U := by
    intro x hxX
    have hx := hX hxX
    exact Set.mem_biUnion (mem_nonTopElems.2 (minContaining_ne_top hF hx))
      (mem_minFiber.2 ⟨hx, rfl⟩)
  have hmem := memDotAlgebra_lower_aux hsub (nonTopElems F).card (nonTopElems F) le_rfl
    hlower htop X hXsub
  have himg : (nonTopElems F).image Subtype.val = nti F := by
    ext U
    rw [Finset.mem_image, mem_nti_iff]
    constructor
    · rintro ⟨V, hV, rfl⟩
      rw [mem_nonTopElems] at hV
      exact ⟨V.2, fun heq ↦ hV (Subtype.ext heq)⟩
    · rintro ⟨hU, hUne⟩
      refine ⟨⟨U, hU⟩, mem_nonTopElems.2 (fun heq ↦ hUne (congrArg Subtype.val heq)), rfl⟩
  rwa [himg] at hmem

/-- **Fact `fact:annoyingfact`**: for every tight intersection lattice
$L = \mathbb{L}_{\mathcal{F}}$ (with $\mathcal{F}$ non-trivial), every subset of
$\hat{1}_L = \bigcup \mathcal{F}$ belongs to $\bullet(\mathrm{NTI}(L))$. -/
theorem memDotAlgebra_nti_of_isTight (hF : IsNonTrivialFamily F) (hT : IsTight F)
    {X : Set α} (hX : X ⊆ ⋃₀ (F : Set (Set α))) :
    MemDotAlgebra (nti F : Set (Set α)) X :=
  memDotAlgebra_nti_of_subsingleton_minFiber hF hT.subsingleton_minFiber hX

end TightGeneration

end

end Papers.arxiv_2401_16210
