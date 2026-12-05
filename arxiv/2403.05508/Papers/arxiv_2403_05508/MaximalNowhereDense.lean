module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mbekezeli Nxumalo, "On maximal nowhere
   dense sublocales", arXiv:2403.05508, https://arxiv.org/abs/2403.05508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05508.RelativeSublocales
public import Papers.arxiv_2403_05508.SpatialSublocales

/-!
# Maximal Nowhere Dense Sublocales

Spatial and pointfree maximal nowhere dense objects, closure and elementwise characterizations,
$T_D$-space conservativity, upward closure and supplement criteria, strongly maximal nowhere dense
sublocales, and homogeneous maximal nowhere dense definitions under standard Lean axioms for
Mbekezeli Nxumalo, *On maximal nowhere dense sublocales* (`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».IsNowhereDenseSetIn`,
  `Papers.«arxiv-2403.05508».IsMaximalNowhereDenseSet`,
  `Papers.«arxiv-2403.05508».IsMaximalNowhereDense`: spatial and localic maximal nowhere density.
- `Papers.«arxiv-2403.05508».isNowhereDenseSublocale_nowhereDenseJoin_of_isStronglySubmaximal`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDense_nowhereDenseJoin_of_isStronglySubmaximal`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDense_sdiff_booleanization_of_isStronglySubmaximal`,
  `Papers.«arxiv-2403.05508».not_exists_isMaximalNowhereDense_of_isBooleanFrame`,
  `Papers.«arxiv-2403.05508».IsMaximalNowhereDense.not_isOpenSublocale`: strongly submaximal and
  `Fin 3` examples, and Boolean/open exclusions.
- `Papers.«arxiv-2403.05508».coe_compl_closedSublocale`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDense_closure_iff`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDense_tfae`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDense_closedSublocale_iff`: five-way equivalence and
  closed-sublocale characterization of maximal nowhere density.
- `Papers.«arxiv-2403.05508».isNowhereDenseSetIn_iff_isNowhereDenseIn_inducedSublocale`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDenseSet_iff_inducedSublocale`,
  `Papers.«arxiv-2403.05508».exists_isNowhereDenseIn_closure_not_isNowhereDenseIn_opens_real`:
  $T_D$-space conservativity and the `Opens ℝ` closure counterexample.
- `Papers.«arxiv-2403.05508».IsMaximalNowhereDense.mono_of_isNowhereDenseSublocale`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDense_of_forall_nowhereDenseIn_sdiff`,
  `Papers.«arxiv-2403.05508».IsMaximalNowhereDense.finsetSup`,
  `Papers.«arxiv-2403.05508».IsStronglyMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».exists_isStronglyMaximalNowhereDense_iff`,
  `Papers.«arxiv-2403.05508».IsHomogeneousMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».IsWeaklyHomogeneousMaximalNowhereDense`: upward closure, supplement
  sufficient condition, finite joins, strong maximality, and homogeneous variants.

## Source correspondence

- Section 2 (`\label{mndsection}`, lines 170–387) of `main.tex`
  (`arXiv:2403.05508v1`): Definitions 2.1–2.2 (`\label{mnddefspaces}`, `\label{mnddef}`),
  Example 2.3 (`\label{mndexample}`), Lemma 2.4 (`\label{mndcmndlemma}`), Proposition 2.5
  (`\label{mndcmnd}`), Corollary 2.6, Lemma 2.9 (`\label{lembinaryintersection}`), Proposition 2.10
  (`\label{mnd}`), Observation 2.11 (`\label{obsndsubspace}`), Proposition 2.12
  (`\label{mndprop}`), Observation 2.13, and Proposition 2.14.
- Section 3, Definition 3.1 (`\label{hmnd}`, lines 399–403) of
  `main.tex` (`arXiv:2403.05508v1`).

## Formalization notes

In Lemma 2.4 (`\label{mndcmndlemma}`, line 211), the reverse implication from nowhere density of
`N` in $\overline{K}$ to nowhere density of `N` in `K` requires $N \subseteq K$
(`isNowhereDenseIn_closure_right_iff` in `RelativeSublocales.lean`), witnessed on
`TopologicalSpace.Opens ℝ` by `exists_isNowhereDenseIn_closure_not_isNowhereDenseIn_opens_real`.
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Spatial nowhere dense subsets in subspaces and maximal nowhere dense subsets -/

section SpatialMaximalNowhereDense
variable {X : Type*} [TopologicalSpace X]

/-- A subset `N` is nowhere dense in `K` (`IsNowhereDenseSetIn N K`) if `N ⊆ K` and the preimage of
`N` in the subspace `K` is nowhere dense. -/
def IsNowhereDenseSetIn (N K : Set X) : Prop :=
  N ⊆ K ∧ IsNowhereDense ((Subtype.val : K → X) ⁻¹' N)
theorem isNowhereDenseSetIn_def (N K : Set X) :
    IsNowhereDenseSetIn N K = (N ⊆ K ∧ IsNowhereDense ((Subtype.val : K → X) ⁻¹' N)) := by rfl
theorem isNowhereDenseSetIn_iff {N K : Set X} :
    IsNowhereDenseSetIn N K ↔ N ⊆ K ∧ IsNowhereDense ((Subtype.val : K → X) ⁻¹' N) := by rfl
/-- Every `K`-nowhere dense subset is contained in `K`. -/
theorem IsNowhereDenseSetIn.subset {N K : Set X} (h : IsNowhereDenseSetIn N K) : N ⊆ K := h.1
/-- Ambient open-set characterization of `IsNowhereDenseSetIn N K`: `N ⊆ K` and every open set `U`
satisfying `U ∩ K ⊆ closure N` is disjoint from `K`. -/
theorem isNowhereDenseSetIn_iff_forall_isOpen {N K : Set X} :
    IsNowhereDenseSetIn N K ↔
      N ⊆ K ∧ ∀ U : Set X, IsOpen U → U ∩ K ⊆ closure N → U ∩ K = ∅ := by
  rw [isNowhereDenseSetIn_iff]
  refine and_congr_right fun hNK ↦ ?_
  have himg : Subtype.val '' ((Subtype.val : K → X) ⁻¹' N) = N := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right, and_iff_left_iff_imp]
    exact fun hx ↦ hNK hx
  have hcl : closure ((Subtype.val : K → X) ⁻¹' N) = (Subtype.val : K → X) ⁻¹' closure N := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
  rw [IsNowhereDense, hcl, interior_eq_empty_iff_dense_compl, dense_iff_inter_open]
  refine ⟨fun h U hU hUK ↦ ?_, fun h W hW hne ↦ ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x ⟨hxU, hxK⟩
    obtain ⟨y, hyW, hyc⟩ :=
      h ((Subtype.val : K → X) ⁻¹' U) (hU.preimage continuous_subtype_val) ⟨⟨x, hxK⟩, hxU⟩
    exact hyc (hUK ⟨hyW, y.2⟩)
  · obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hW
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : U ∩ K ⊆ closure N := fun x ⟨hxU, hxK⟩ ↦ by
      by_contra hxn
      have hmem : (⟨x, hxK⟩ : K) ∈
          (Subtype.val : K → X) ⁻¹' U ∩ ((Subtype.val : K → X) ⁻¹' closure N)ᶜ := ⟨hxU, hxn⟩
      rw [hdisj] at hmem; exact hmem
    obtain ⟨⟨x, hxK⟩, hxU⟩ := hne
    have hx_mem : x ∈ U ∩ K := ⟨hxU, hxK⟩
    rw [h U hU hsub] at hx_mem; exact hx_mem
@[simp] theorem isNowhereDenseSetIn_empty_left (K : Set X) : IsNowhereDenseSetIn ∅ K :=
  ⟨Set.empty_subset K, by simp⟩
@[simp] theorem isNowhereDenseSetIn_self_iff {K : Set X} : IsNowhereDenseSetIn K K ↔ K = ∅ := by
  rw [isNowhereDenseSetIn_iff_forall_isOpen, and_iff_right Set.Subset.rfl]
  refine ⟨fun h ↦ ?_, fun h U _ _ ↦ by rw [h, Set.inter_empty]⟩
  have hsub : Set.univ ∩ K ⊆ closure K := by rw [Set.univ_inter]; exact subset_closure
  simpa [Set.univ_inter] using h Set.univ isOpen_univ hsub

/-- A subset `N : Set X` is *maximal nowhere dense* if `N` is nowhere dense in `X` and there is no
nowhere dense subset `K : Set X` in which `N` is nowhere dense. -/
def IsMaximalNowhereDenseSet (N : Set X) : Prop :=
  IsNowhereDense N ∧ ¬ ∃ K : Set X, IsNowhereDense K ∧ IsNowhereDenseSetIn N K
theorem isMaximalNowhereDenseSet_def (N : Set X) :
    IsMaximalNowhereDenseSet N =
      (IsNowhereDense N ∧ ¬ ∃ K : Set X, IsNowhereDense K ∧ IsNowhereDenseSetIn N K) := by rfl
theorem isMaximalNowhereDenseSet_iff {N : Set X} :
    IsMaximalNowhereDenseSet N ↔
      IsNowhereDense N ∧ ¬ ∃ K : Set X, IsNowhereDense K ∧ IsNowhereDenseSetIn N K := by rfl
/-- Every maximal nowhere dense subset is nowhere dense. -/
theorem IsMaximalNowhereDenseSet.isNowhereDense {N : Set X} (hN : IsMaximalNowhereDenseSet N) :
    IsNowhereDense N := hN.1
/-- The empty subset of any topological space is not maximal nowhere dense. -/
@[simp] theorem not_isMaximalNowhereDenseSet_empty : ¬ IsMaximalNowhereDenseSet (∅ : Set X) :=
  fun h ↦ h.2 ⟨∅, isNowhereDense_empty, isNowhereDenseSetIn_empty_left ∅⟩
/-- Every maximal nowhere dense subset of a topological space is nonempty. -/
theorem IsMaximalNowhereDenseSet.nonempty {N : Set X} (hN : IsMaximalNowhereDenseSet N) :
    N.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ not_isMaximalNowhereDenseSet_empty (h ▸ hN)
end SpatialMaximalNowhereDense

/-! ### Maximal nowhere dense sublocales and fundamental examples -/

section MaximalNowhereDense
variable {L : Type*} [Order.Frame L]

/-- A sublocale `N : Sublocale L` is *maximal nowhere dense* if `N` is nowhere dense in `L` and
there is no nowhere dense sublocale `S : Sublocale L` in which `N` is nowhere dense. -/
def IsMaximalNowhereDense (N : Sublocale L) : Prop :=
  IsNowhereDenseSublocale N ∧ ¬ ∃ S : Sublocale L, IsNowhereDenseSublocale S ∧ IsNowhereDenseIn N S
theorem isMaximalNowhereDense_def (N : Sublocale L) :
    IsMaximalNowhereDense N =
      (IsNowhereDenseSublocale N ∧
        ¬ ∃ S : Sublocale L, IsNowhereDenseSublocale S ∧ IsNowhereDenseIn N S) := by rfl
theorem isMaximalNowhereDense_iff {N : Sublocale L} :
    IsMaximalNowhereDense N ↔
      IsNowhereDenseSublocale N ∧
        ¬ ∃ S : Sublocale L, IsNowhereDenseSublocale S ∧ IsNowhereDenseIn N S := by rfl
/-- Every maximal nowhere dense sublocale is nowhere dense. -/
theorem IsMaximalNowhereDense.isNowhereDenseSublocale {N : Sublocale L}
    (hN : IsMaximalNowhereDense N) : IsNowhereDenseSublocale N := hN.1
/-- The top sublocale `⊤ : Sublocale L` is nowhere dense in `L` if and only if `Subsingleton L`. -/
theorem isNowhereDenseSublocale_top_iff_subsingleton :
    IsNowhereDenseSublocale (⊤ : Sublocale L) ↔ Subsingleton L := by
  rw [isNowhereDenseSublocale_top_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ Sublocale.ext fun x ↦ by simp [Subsingleton.elim x ⊤]⟩
  exact (Sublocale.mem_bot_iff.mp (h ▸ Sublocale.mem_top x)).trans
    (Sublocale.mem_bot_iff.mp (h ▸ Sublocale.mem_top y)).symm
/-- In a strongly submaximal frame `L`, `nowhereDenseJoin L` is itself nowhere dense. -/
theorem isNowhereDenseSublocale_nowhereDenseJoin_of_isStronglySubmaximal
    (hL : IsStronglySubmaximal L) : IsNowhereDenseSublocale (nowhereDenseJoin L) := by
  have hopen : IsOpenSublocale (Sublocale.booleanization : Sublocale L) :=
    isOpenSublocale_iff.mpr
      ((isStronglySubmaximal_iff L).mp hL Sublocale.booleanization Sublocale.isDense_booleanization)
  have hlin := hopen.isComplementedSublocale.isLinearSublocale
  rw [isNowhereDenseSublocale_iff, inf_comm, nowhereDenseJoin_def, isLinearSublocale_iff.mp hlin]
  exact le_bot_iff.mp (iSup₂_le fun S hS ↦ by rw [inf_comm, isNowhereDenseSublocale_iff.mp hS])
/-- In a non-Boolean strongly submaximal frame `L`, `nowhereDenseJoin L` is maximal nowhere
dense. -/
theorem isMaximalNowhereDense_nowhereDenseJoin_of_isStronglySubmaximal
    (hL : IsStronglySubmaximal L) (hnb : ¬ IsBooleanFrame L) :
    IsMaximalNowhereDense (nowhereDenseJoin L) := by
  refine ⟨isNowhereDenseSublocale_nowhereDenseJoin_of_isStronglySubmaximal hL, ?_⟩
  rintro ⟨A, hA, hNA⟩
  have hAe : A = nowhereDenseJoin L := le_antisymm (le_nowhereDenseJoin hA) hNA.le
  rw [hAe, isNowhereDenseIn_self_iff, nowhereDenseJoin_eq_bot_iff_isBooleanFrame] at hNA
  exact hnb hNA
/-- In a non-Boolean strongly submaximal frame `L`, `(⊤ : Sublocale L) \ Sublocale.booleanization`
is maximal nowhere dense. -/
theorem isMaximalNowhereDense_sdiff_booleanization_of_isStronglySubmaximal
    (hL : IsStronglySubmaximal L) (hnb : ¬ IsBooleanFrame L) :
    IsMaximalNowhereDense ((⊤ : Sublocale L) \ Sublocale.booleanization) := by
  rw [top_sdiff', ← nowhereDenseJoin_eq_hnot_booleanization
    (isNowhereDenseSublocale_nowhereDenseJoin_of_isStronglySubmaximal hL)]
  exact isMaximalNowhereDense_nowhereDenseJoin_of_isStronglySubmaximal hL hnb
/-- The void sublocale `⊥ : Sublocale L` is never maximal nowhere dense. -/
@[simp] theorem not_isMaximalNowhereDense_bot : ¬ IsMaximalNowhereDense (⊥ : Sublocale L) :=
  fun h ↦ h.2 ⟨⊥, isNowhereDenseSublocale_bot, isNowhereDenseIn_bot ⊥⟩
/-- Every maximal nowhere dense sublocale is non-void (`N ≠ ⊥`). -/
theorem IsMaximalNowhereDense.ne_bot {N : Sublocale L} (hN : IsMaximalNowhereDense N) : N ≠ ⊥ :=
  fun h ↦ not_isMaximalNowhereDense_bot (h ▸ hN)
/-- A Boolean frame admits no maximal nowhere dense sublocales. -/
theorem not_exists_isMaximalNowhereDense_of_isBooleanFrame (hB : IsBooleanFrame L) :
    ¬ ∃ N : Sublocale L, IsMaximalNowhereDense N :=
  not_exists.mpr fun N hN ↦ hN.ne_bot ((le_bot_iff (a := N)).mp
    ((le_nowhereDenseJoin hN.isNowhereDenseSublocale).trans_eq
      (nowhereDenseJoin_eq_bot_iff_isBooleanFrame.mpr hB)))
/-- No maximal nowhere dense sublocale of a frame `L` is open in `L`. -/
theorem IsMaximalNowhereDense.not_isOpenSublocale {N : Sublocale L}
    (hN : IsMaximalNowhereDense N) : ¬ IsOpenSublocale N := by
  intro hopen
  have hdense : (￢N).IsDense :=
    hnot_anti N.le_closure (isNowhereDenseSublocale_hnot_closure_iff.mp hN.isNowhereDenseSublocale)
  obtain ⟨a, rfl⟩ := isOpenSublocale_iff.mp hopen
  rw [supplement_openSublocale] at hdense
  exact hN.ne_bot (by rw [le_bot_iff.mp (Sublocale.mem_closedSublocale_iff.mp hdense),
    openSublocale_bot])
end MaximalNowhereDense

/-! ### Non-vacuity witness on the three-element chain `Fin 3` -/

section FinThreeWitness

/-- The three-element chain `Fin 3` is a strongly submaximal frame. -/
theorem isStronglySubmaximal_fin_three : IsStronglySubmaximal (Fin 3) := by
  rw [isStronglySubmaximal_iff]
  intro S hS
  have h0 : (0 : Fin 3) ∈ S := hS
  have h2 : (2 : Fin 3) ∈ S := S.top_mem
  by_cases h1 : (1 : Fin 3) ∈ S
  · refine ⟨2, Sublocale.ext fun x ↦ ?_⟩
    have hxS : x ∈ S := by fin_cases x <;> assumption
    change x ∈ S ↔ x ∈ Sublocale.openSublocale (⊤ : Fin 3)
    rw [openSublocale_top]
    exact ⟨fun _ ↦ Sublocale.mem_top x, fun _ ↦ hxS⟩
  · refine ⟨1, Sublocale.ext fun x ↦ ?_⟩
    rw [Sublocale.mem_openSublocale_iff]
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h0⟩
    · exact ⟨fun hx ↦ (h1 hx).elim, fun hx ↦ absurd hx (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h2⟩

/-- The three-element chain `Fin 3` is not a Boolean frame. -/
theorem not_isBooleanFrame_fin_three : ¬ IsBooleanFrame (Fin 3) := by
  intro hB
  have h1 : (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ = ⊤ :=
    isComplementedElement_iff.mp ((isBooleanFrame_iff (Fin 3)).mp hB 1)
  revert h1; decide
/-- On `Fin 3`, `nowhereDenseJoin (Fin 3)` is a concrete maximal nowhere dense sublocale. -/
theorem isMaximalNowhereDense_nowhereDenseJoin_fin_three :
    IsMaximalNowhereDense (nowhereDenseJoin (Fin 3)) :=
  isMaximalNowhereDense_nowhereDenseJoin_of_isStronglySubmaximal
    isStronglySubmaximal_fin_three not_isBooleanFrame_fin_three

end FinThreeWitness

/-! ### Closure and elementwise characterizations of maximal nowhere dense sublocales -/

section Characterizations
variable {L : Type*} [Order.Frame L]

/-- Relative pseudocomplement formula in a closed sublocale: for `b ≤ a`, the pseudocomplement of
`a` computed in `Sublocale.closedSublocale b` equals `a ⇨ b`. -/
theorem coe_compl_closedSublocale {a b : L} (hba : b ≤ a) :
    (((⟨a, Sublocale.mem_closedSublocale_iff.mpr hba⟩ : Sublocale.closedSublocale b)ᶜ :
        Sublocale.closedSublocale b) : L) = a ⇨ b := by
  rw [Sublocale.coe_compl_carrier, Sublocale.toNucleus_closedSublocale,
    Nucleus.closedNucleus_apply, sup_bot_eq]
/-- A nowhere dense sublocale `N` is maximal nowhere dense if and only if no closed nowhere dense
sublocale of `L` contains `N` as a nowhere dense sublocale. -/
theorem isMaximalNowhereDense_iff_not_exists_isClosedSublocale {N : Sublocale L}
    (hN : IsNowhereDenseSublocale N) :
    IsMaximalNowhereDense N ↔
      ¬ ∃ K : Sublocale L, IsClosedSublocale K ∧ IsNowhereDenseSublocale K ∧
        IsNowhereDenseIn N K where
  mp h := fun ⟨K, _, hKnd, hNK⟩ ↦ h.2 ⟨K, hKnd, hNK⟩
  mpr h := ⟨hN, fun ⟨K, hKnd, hNK⟩ ↦
    h ⟨K.closure, isClosedSublocale_closure K, isNowhereDenseSublocale_closure_iff.mpr hKnd,
      hNK.to_closure⟩⟩
/-- For every sublocale `N : Sublocale L`, `N.closure` is maximal nowhere dense if and only if `N`
is maximal nowhere dense. -/
@[simp] theorem isMaximalNowhereDense_closure_iff {N : Sublocale L} :
    IsMaximalNowhereDense N.closure ↔ IsMaximalNowhereDense N where
  mp hcl := by
    have hN := isNowhereDenseSublocale_closure_iff.mp hcl.isNowhereDenseSublocale
    refine (isMaximalNowhereDense_iff_not_exists_isClosedSublocale hN).mpr ?_
    rintro ⟨K, hKcl, hKnd, hNK⟩
    refine hcl.2 ⟨K, hKnd, ?_⟩
    rw [isNowhereDenseIn_iff_isDenseElementIn_toNucleus_bot] at hNK ⊢
    have hbot : N.closure.toNucleus ⊥ = N.toNucleus ⊥ := by
      rw [Sublocale.closure_eq_closedSublocale_toNucleus_bot, Sublocale.toNucleus_closedSublocale,
        Nucleus.closedNucleus_apply, sup_bot_eq]
    exact ⟨(Sublocale.closure_mono hNK.1).trans_eq (isClosedSublocale_iff_closure_eq.mp hKcl),
      hbot ▸ hNK.2⟩
  mpr h := ⟨isNowhereDenseSublocale_closure_iff.mpr h.isNowhereDenseSublocale,
    fun ⟨K, hKnd, hclK⟩ ↦ h.2 ⟨K.closure, isNowhereDenseSublocale_closure_iff.mpr hKnd,
      (hclK.mono_left N.le_closure).to_closure⟩⟩
/-- A nowhere dense sublocale `N` is maximal nowhere dense if and only if `N.closure` is not
nowhere dense in any closed nowhere dense sublocale of `L`. -/
theorem isMaximalNowhereDense_iff_not_exists_isClosedSublocale_closure {N : Sublocale L}
    (hN : IsNowhereDenseSublocale N) :
    IsMaximalNowhereDense N ↔
      ¬ ∃ K : Sublocale L, IsClosedSublocale K ∧ IsNowhereDenseSublocale K ∧
        IsNowhereDenseIn N.closure K := by
  rw [← isMaximalNowhereDense_closure_iff,
    isMaximalNowhereDense_iff_not_exists_isClosedSublocale
      (isNowhereDenseSublocale_closure_iff.mpr hN)]
/-- Elementwise Heyting characterization: a nowhere dense sublocale `N` is maximal nowhere dense if
and only if there is no dense element `y : L` with `y ≤ sInf (N : Set L)` and
`sInf (N : Set L) ⇨ y = y`. -/
theorem isMaximalNowhereDense_iff_not_exists_isDenseElement {N : Sublocale L}
    (hN : IsNowhereDenseSublocale N) :
    IsMaximalNowhereDense N ↔
      ¬ ∃ y : L, IsDenseElement y ∧ y ≤ sInf (N : Set L) ∧ sInf (N : Set L) ⇨ y = y := by
  rw [isMaximalNowhereDense_iff_not_exists_isClosedSublocale_closure hN]
  have hbot : N.closure.toNucleus ⊥ = sInf (N : Set L) := by
    rw [Sublocale.closure_eq_closedSublocale_sInf, Sublocale.toNucleus_closedSublocale,
      Nucleus.closedNucleus_apply, sup_bot_eq]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨K, hKcl, hKnd, hclK⟩
    obtain ⟨y, rfl⟩ := isClosedSublocale_iff.mp hKcl
    rw [isNowhereDenseSublocale_closedSublocale_iff] at hKnd
    rw [isNowhereDenseIn_closedSublocale_iff, hbot] at hclK
    exact ⟨y, hKnd, hclK.1, hclK.2⟩
  · rintro ⟨y, hy, hle, hhimp⟩
    refine ⟨Sublocale.closedSublocale y, isClosedSublocale_closedSublocale y,
      isNowhereDenseSublocale_closedSublocale_iff.mpr hy, ?_⟩
    rw [isNowhereDenseIn_closedSublocale_iff, hbot]
    exact ⟨hle, hhimp⟩
/-- Literal relative-pseudocomplement form of the elementwise characterization of
`IsMaximalNowhereDense N` in `Sublocale.closedSublocale y`. -/
theorem isMaximalNowhereDense_iff_not_exists_compl_closedSublocale {N : Sublocale L}
    (hN : IsNowhereDenseSublocale N) :
    IsMaximalNowhereDense N ↔
      ¬ ∃ y : L, IsDenseElement y ∧ ∃ hy : y ≤ sInf (N : Set L),
        (((⟨sInf (N : Set L), Sublocale.mem_closedSublocale_iff.mpr hy⟩ :
            Sublocale.closedSublocale y)ᶜ : Sublocale.closedSublocale y) : L) = y := by
  rw [isMaximalNowhereDense_iff_not_exists_isDenseElement hN]
  refine not_congr (exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
  exact ⟨fun ⟨hy, hh⟩ ↦ ⟨hy, (coe_compl_closedSublocale hy).trans hh⟩,
    fun ⟨hy, hh⟩ ↦ ⟨hy, (coe_compl_closedSublocale hy).symm.trans hh⟩⟩
/-- Five-way equivalence of maximal nowhere density for a nowhere dense sublocale `N`. -/
theorem isMaximalNowhereDense_tfae {N : Sublocale L} (hN : IsNowhereDenseSublocale N) :
    List.TFAE
      [IsMaximalNowhereDense N,
       ¬ ∃ K : Sublocale L, IsClosedSublocale K ∧ IsNowhereDenseSublocale K ∧
         IsNowhereDenseIn N K,
       IsMaximalNowhereDense N.closure,
       ¬ ∃ K : Sublocale L, IsClosedSublocale K ∧ IsNowhereDenseSublocale K ∧
         IsNowhereDenseIn N.closure K,
       ¬ ∃ y : L, IsDenseElement y ∧ y ≤ sInf (N : Set L) ∧ sInf (N : Set L) ⇨ y = y] := by
  tfae_have 1 ↔ 2 := isMaximalNowhereDense_iff_not_exists_isClosedSublocale hN
  tfae_have 3 ↔ 1 := isMaximalNowhereDense_closure_iff
  tfae_have 1 ↔ 4 := isMaximalNowhereDense_iff_not_exists_isClosedSublocale_closure hN
  tfae_have 1 ↔ 5 := isMaximalNowhereDense_iff_not_exists_isDenseElement hN
  tfae_finish
/-- A closed sublocale `Sublocale.closedSublocale x` is maximal nowhere dense if and only if `x` is
dense in `L` and there is no dense element `y : L` with `y ≤ x` and `x ⇨ y = y`. -/
theorem isMaximalNowhereDense_closedSublocale_iff {x : L} :
    IsMaximalNowhereDense (Sublocale.closedSublocale x) ↔
      IsDenseElement x ∧ ¬ ∃ y : L, IsDenseElement y ∧ y ≤ x ∧ x ⇨ y = y := by
  have hsInf : sInf (Sublocale.closedSublocale x : Set L) = x := by
    rw [← Sublocale.toNucleus_bot_eq_sInf, Sublocale.toNucleus_closedSublocale,
      Nucleus.closedNucleus_apply, sup_bot_eq]
  by_cases hx : IsDenseElement x
  · rw [isMaximalNowhereDense_iff_not_exists_isDenseElement
      (isNowhereDenseSublocale_closedSublocale_iff.mpr hx), hsInf, and_iff_right hx]
  · exact ⟨fun h ↦ False.elim (hx (isNowhereDenseSublocale_closedSublocale_iff.mp h.1)),
      fun h ↦ False.elim (hx h.1)⟩
end Characterizations

/-! ### Conservativity on $T_D$-spaces and the `Opens ℝ` closure counterexample -/

section SpatialConservativity

theorem isNowhereDense_iff_isNowhereDenseSublocale_inducedSublocale {X : Type*}
    [TopologicalSpace X] {A : Set X} :
    IsNowhereDense A ↔ IsNowhereDenseSublocale (inducedSublocale A) :=
  (isNowhereDense_iff_inducedSublocale A).trans isNowhereDenseSublocale_iff.symm

/-- On a `TDSpace`, a subset `A` is nowhere dense in `F` (`IsNowhereDenseSetIn A F`) if and only if
`inducedSublocale A` is nowhere dense in `inducedSublocale F`. -/
theorem isNowhereDenseSetIn_iff_isNowhereDenseIn_inducedSublocale {X : Type*}
    [TopologicalSpace X] [TDSpace X] {A F : Set X} :
    IsNowhereDenseSetIn A F ↔ IsNowhereDenseIn (inducedSublocale A) (inducedSublocale F) := by
  rw [isNowhereDenseSetIn_iff_forall_isOpen, isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot,
    inducedSublocale_le_inducedSublocale_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h U hU hUF ↦ ?_⟩
  · rw [interiorIn_def]
    refine le_bot_iff.mp (sSup_le fun W ⟨hWopen, hWle⟩ ↦ ?_)
    obtain ⟨V, hW⟩ := isOpenSublocaleIn_iff.mp hWopen
    have hVo : Sublocale.openSublocale V = inducedSublocale (V : Set X) :=
      (inducedSublocale_of_isOpen V.isOpen).symm
    have hW_eq : W = inducedSublocale ((V : Set X) ∩ F) := by
      rw [hW, hVo, ← inducedSublocale_inter_of_isOpen_right F V.isOpen, Set.inter_comm]
    have hsub : (V : Set X) ∩ F ⊆ closure A := by
      rw [← inducedSublocale_le_inducedSublocale_iff, ← closure_inducedSublocale]
      rw [closureIn_apply] at hWle
      exact (hW_eq ▸ hWle).trans inf_le_right
    rw [hW_eq, h (V : Set X) V.isOpen hsub, inducedSublocale_empty]
  · let Uo : TopologicalSpace.Opens X := ⟨U, hU⟩
    let W : Sublocale (TopologicalSpace.Opens X) :=
      inducedSublocale F ⊓ Sublocale.openSublocale Uo
    have hW_open : IsOpenSublocaleIn W (inducedSublocale F) := isOpenSublocaleIn_iff.mpr ⟨Uo, rfl⟩
    have hW_eq : W = inducedSublocale (U ∩ F) := by
      change inducedSublocale F ⊓ Sublocale.openSublocale Uo = inducedSublocale (U ∩ F)
      rw [← inducedSublocale_of_isOpen hU, ← inducedSublocale_inter_of_isOpen_right F hU,
        Set.inter_comm]
    have hW_le : W ≤ closureIn (inducedSublocale F) (inducedSublocale A) := by
      rw [closureIn_apply]
      refine le_inf inf_le_left ?_
      rw [hW_eq, closure_inducedSublocale]; exact inducedSublocale_mono hUF
    have hW_bot : W = ⊥ :=
      le_bot_iff.mp (((le_interiorIn_iff hW_open).mpr hW_le).trans_eq h)
    exact inducedSublocale_eq_bot_iff.mp (hW_eq ▸ hW_bot)

/-- Conservativity of maximal nowhere density on a `TDSpace`: a subset `F : Set X` is maximal
nowhere dense in `X` if and only if `inducedSublocale F` is maximal nowhere dense in
`TopologicalSpace.Opens X`. -/
theorem isMaximalNowhereDenseSet_iff_inducedSublocale {X : Type*} [TopologicalSpace X]
    [TDSpace X] {F : Set X} :
    IsMaximalNowhereDenseSet F ↔ IsMaximalNowhereDense (inducedSublocale F) := by
  by_cases hF : IsNowhereDense F
  · have hF_nd := isNowhereDense_iff_isNowhereDenseSublocale_inducedSublocale.mp hF
    rw [isMaximalNowhereDenseSet_iff, and_iff_right hF,
      isMaximalNowhereDense_iff_not_exists_isClosedSublocale hF_nd]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨K, hK_nd, hFK⟩
      exact ⟨(inducedSublocale K).closure, isClosedSublocale_closure _,
        isNowhereDenseSublocale_closure_iff.mpr
          (isNowhereDense_iff_isNowhereDenseSublocale_inducedSublocale.mp hK_nd),
        (isNowhereDenseSetIn_iff_isNowhereDenseIn_inducedSublocale.mp hFK).to_closure⟩
    · rintro ⟨𝒦, h𝒦_cl, h𝒦_nd, hF𝒦⟩
      obtain ⟨U, rfl⟩ := isClosedSublocale_iff.mp h𝒦_cl
      let K : Set X := (U : Set X)ᶜ
      have hK_closed : IsClosed K := U.isOpen.isClosed_compl
      have h𝒦_eq : Sublocale.closedSublocale U = inducedSublocale K := by
        have hU : (⟨Kᶜ, hK_closed.isOpen_compl⟩ : TopologicalSpace.Opens X) = U := by
          ext x; simp [K]
        rw [inducedSublocale_of_isClosed hK_closed, hU]
      rw [h𝒦_eq] at h𝒦_nd hF𝒦
      exact ⟨K, isNowhereDense_iff_isNowhereDenseSublocale_inducedSublocale.mpr h𝒦_nd,
        isNowhereDenseSetIn_iff_isNowhereDenseIn_inducedSublocale.mpr hF𝒦⟩
  · exact ⟨fun h ↦ False.elim (hF h.1),
      fun h ↦ False.elim (hF (isNowhereDense_iff_isNowhereDenseSublocale_inducedSublocale.mpr h.1))⟩

/-- Counterexample on `TopologicalSpace.Opens ℝ` showing that `IsNowhereDenseIn N K.closure` does
not imply `IsNowhereDenseIn N K` without `N ≤ K`: taking $S = \{1 / (n + 1) : n \in \mathbb{N}\}$,
$K = \widetilde{S}$, and $N = \widetilde{\{0\}}$, one has `IsNowhereDenseIn N K.closure` while
`¬ N ≤ K` and `¬ IsNowhereDenseIn N K`. -/
theorem exists_isNowhereDenseIn_closure_not_isNowhereDenseIn_opens_real :
    ∃ N K : Sublocale (TopologicalSpace.Opens ℝ),
      IsNowhereDenseIn N K.closure ∧ ¬ N ≤ K ∧ ¬ IsNowhereDenseIn N K := by
  let S : Set ℝ := Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  let N : Sublocale (TopologicalSpace.Opens ℝ) := inducedSublocale ({0} : Set ℝ)
  let K : Sublocale (TopologicalSpace.Opens ℝ) := inducedSublocale S
  have h0_notMem : (0 : ℝ) ∉ S := fun ⟨n, hn⟩ ↦ one_div_ne_zero (Nat.cast_add_one_pos n).ne' hn
  have h0_cl : (0 : ℝ) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    exact ⟨(1 : ℝ) / ((n : ℝ) + 1), ⟨n, rfl⟩,
      by rwa [dist_zero_left, Real.norm_eq_abs, abs_of_pos hpos]⟩
  have hN_in_cl : IsNowhereDenseIn N K.closure := by
    change IsNowhereDenseIn (inducedSublocale ({0} : Set ℝ)) (inducedSublocale S).closure
    rw [closure_inducedSublocale, ← isNowhereDenseSetIn_iff_isNowhereDenseIn_inducedSublocale,
      isNowhereDenseSetIn_iff_forall_isOpen]
    refine ⟨Set.singleton_subset_iff.mpr h0_cl, fun U hU hsub ↦ ?_⟩
    rw [isClosed_singleton.closure_eq] at hsub
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h0U : (0 : ℝ) ∈ U := (Set.mem_singleton_iff.mp (hsub hx)) ▸ hx.1
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp h0_cl U hU h0U
    exact h0_notMem ((Set.mem_singleton_iff.mp (hsub ⟨hyU, subset_closure hyS⟩)) ▸ hyS)
  have hnot_le : ¬ N ≤ K := by
    change ¬ inducedSublocale ({0} : Set ℝ) ≤ inducedSublocale S
    rw [inducedSublocale_le_inducedSublocale_iff, Set.singleton_subset_iff]; exact h0_notMem
  exact ⟨N, K, hN_in_cl, hnot_le, fun hNK ↦ hnot_le hNK.le⟩

end SpatialConservativity

/-! ### Upward closure, supplement criterion, finite joins, and strong maximality -/

section FurtherProperties

variable {L : Type*} [Order.Frame L]

theorem isNowhereDenseIn_iff_le_closure_inf_sdiff_closure {F A : Sublocale L} :
    IsNowhereDenseIn F A ↔ F ≤ A ∧ A ≤ (A ⊓ ((⊤ : Sublocale L) \ F.closure)).closure := by
  rw [top_sdiff', isNowhereDenseIn_iff_le_closure_inf_hnot_closure]

/-- Upward closure of maximal nowhere density inside nowhere dense sublocales: if `A` is nowhere
dense, `F` is maximal nowhere dense, and `F ≤ A`, then `A` is maximal nowhere dense. -/
theorem IsMaximalNowhereDense.mono_of_isNowhereDenseSublocale {F A : Sublocale L}
    (hA : IsNowhereDenseSublocale A) (hF : IsMaximalNowhereDense F) (hFA : F ≤ A) :
    IsMaximalNowhereDense A :=
  ⟨hA, fun ⟨N, hN, hAN⟩ ↦ hF.2 ⟨N, hN, hAN.mono_left hFA⟩⟩

/-- Sufficient condition for maximal nowhere density via nowhere dense sublocales of the
supplement `(⊤ : Sublocale L) \ F`: if `F` is nowhere dense and
`F ⊓ ((⊤ : Sublocale L) \ N.closure)` is non-void for every `(⊤ \ F)`-nowhere dense sublocale `N`,
then `F` is maximal nowhere dense. -/
theorem isMaximalNowhereDense_of_forall_nowhereDenseIn_sdiff {F : Sublocale L}
    (hF_nd : IsNowhereDenseSublocale F)
    (h : ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
      F ⊓ ((⊤ : Sublocale L) \ N.closure) ≠ ⊥) :
    IsMaximalNowhereDense F := by
  refine (isMaximalNowhereDense_iff_not_exists_isClosedSublocale hF_nd).mpr ?_
  rintro ⟨K, hK_cl, hK_nd, hFK⟩
  set M : Sublocale L := (⊤ : Sublocale L) \ F
  set N : Sublocale L := K ⊓ M
  have hNM : IsNowhereDenseIn N M := by
    rw [isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot, interiorIn_def]
    refine ⟨inf_le_right, le_bot_iff.mp (sSup_le fun S ⟨hSopen, hSle⟩ ↦ ?_)⟩
    obtain ⟨a, hS⟩ := isOpenSublocaleIn_iff.mp hSopen
    have hcl_le_K : closureIn M N ≤ K := by
      rw [closureIn_apply]
      exact inf_le_right.trans
        ((Sublocale.closure_mono inf_le_left).trans_eq (isClosedSublocale_iff_closure_eq.mp hK_cl))
    have hsub_M : ￢F.closure ≤ M := by rw [← top_sdiff']; exact sdiff_le_sdiff_left F.le_closure
    let W : Sublocale L := ￢F.closure ⊓ Sublocale.openSublocale a
    have hW_open : IsOpenSublocale W :=
      ((isClosedSublocale_closure F).isOpenSublocale_hnot).inf (isOpenSublocale_openSublocale a)
    have hW_le_K : W ≤ K :=
      ((inf_le_inf_right (Sublocale.openSublocale a) hsub_M).trans_eq hS.symm).trans
        (hSle.trans hcl_le_K)
    have hK_int : sublocaleInterior K = ⊥ := by
      rw [← isClosedSublocale_iff_closure_eq.mp hK_cl]
      exact isNowhereDenseSublocale_iff_sublocaleInterior_closure_eq_bot.mp hK_nd
    have hW_bot : W = ⊥ :=
      le_bot_iff.mp (((le_sublocaleInterior_iff hW_open).mpr hW_le_K).trans_eq hK_int)
    have ha_le_Fcl : Sublocale.openSublocale a ≤ F.closure :=
      (isComplementedSublocale_closure F).le_iff_inf_hnot_eq_bot.mpr
        (inf_comm (￢F.closure) (Sublocale.openSublocale a) ▸ hW_bot)
    have hF_int := isNowhereDenseSublocale_iff_sublocaleInterior_closure_eq_bot.mp hF_nd
    have ha_bot : Sublocale.openSublocale a = ⊥ :=
      le_bot_iff.mp ((openSublocale_le_sublocaleInterior_iff.mpr ha_le_Fcl).trans_eq hF_int)
    rw [hS, ha_bot, inf_bot_eq]
  have hK_le_Ncl : K ≤ N.closure :=
    (isNowhereDenseIn_iff_le_closure_inf_sdiff_closure.mp hFK).2.trans
      (Sublocale.closure_mono (inf_le_inf_left K (sdiff_le_sdiff_left F.le_closure)))
  have hK_meet_bot : K ⊓ ((⊤ : Sublocale L) \ N.closure) = ⊥ := by
    rw [top_sdiff']; exact (isComplementedSublocale_closure N).le_iff_inf_hnot_eq_bot.mp hK_le_Ncl
  exact h N hNM (le_bot_iff.mp ((inf_le_inf_right _ hFK.le).trans_eq hK_meet_bot))

/-- Finite suprema of nowhere dense sublocales indexed by a `Finset` are nowhere dense. -/
theorem IsNowhereDenseSublocale.finsetSup {ι : Type*} {s : Finset ι} {f : ι → Sublocale L}
    (hf : ∀ i ∈ s, IsNowhereDenseSublocale (f i)) : IsNowhereDenseSublocale (s.sup f) :=
  Finset.sup_induction isNowhereDenseSublocale_bot (fun _ h₁ _ h₂ ↦ h₁.sup h₂) hf
/-- The binary join of two maximal nowhere dense sublocales is maximal nowhere dense. -/
theorem IsMaximalNowhereDense.sup {M N : Sublocale L} (hM : IsMaximalNowhereDense M)
    (hN : IsMaximalNowhereDense N) : IsMaximalNowhereDense (M ⊔ N) :=
  hM.mono_of_isNowhereDenseSublocale
    (hM.isNowhereDenseSublocale.sup hN.isNowhereDenseSublocale) le_sup_left
/-- Every nonempty finite join of maximal nowhere dense sublocales is maximal nowhere dense. -/
theorem IsMaximalNowhereDense.finsetSup {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Sublocale L} (hf : ∀ i ∈ s, IsMaximalNowhereDense (f i)) :
    IsMaximalNowhereDense (s.sup f) := by
  obtain ⟨i₀, hi₀⟩ := hs
  exact (hf i₀ hi₀).mono_of_isNowhereDenseSublocale
    (IsNowhereDenseSublocale.finsetSup fun i hi ↦ (hf i hi).isNowhereDenseSublocale)
    (Finset.le_sup hi₀)

/-- A nowhere dense sublocale `N : Sublocale L` is *strongly maximal nowhere dense* if no nowhere
dense sublocale properly contains `N`. -/
def IsStronglyMaximalNowhereDense (N : Sublocale L) : Prop :=
  IsNowhereDenseSublocale N ∧ ∀ A : Sublocale L, IsNowhereDenseSublocale A → N ≤ A → A = N
theorem isStronglyMaximalNowhereDense_def (N : Sublocale L) :
    IsStronglyMaximalNowhereDense N =
      (IsNowhereDenseSublocale N ∧
        ∀ A : Sublocale L, IsNowhereDenseSublocale A → N ≤ A → A = N) := by rfl
theorem isStronglyMaximalNowhereDense_iff {N : Sublocale L} :
    IsStronglyMaximalNowhereDense N ↔
      IsNowhereDenseSublocale N ∧
        ∀ A : Sublocale L, IsNowhereDenseSublocale A → N ≤ A → A = N := by rfl
/-- Every strongly maximal nowhere dense sublocale is nowhere dense. -/
theorem IsStronglyMaximalNowhereDense.isNowhereDenseSublocale {N : Sublocale L}
    (hN : IsStronglyMaximalNowhereDense N) : IsNowhereDenseSublocale N := hN.1
/-- Any strongly maximal nowhere dense sublocale of `L` coincides with `nowhereDenseJoin L`. -/
theorem IsStronglyMaximalNowhereDense.eq_nowhereDenseJoin {N : Sublocale L}
    (hN : IsStronglyMaximalNowhereDense N) : N = nowhereDenseJoin L := by
  refine le_antisymm (le_nowhereDenseJoin hN.1) ?_
  rw [nowhereDenseJoin_def]
  exact sSup_le fun M hM ↦ le_sup_left.trans_eq (hN.2 (M ⊔ N) (hM.sup hN.1) le_sup_right)
/-- Whenever `nowhereDenseJoin L` is nowhere dense, it is strongly maximal nowhere dense. -/
theorem isStronglyMaximalNowhereDense_nowhereDenseJoin
    (hnd : IsNowhereDenseSublocale (nowhereDenseJoin L)) :
    IsStronglyMaximalNowhereDense (nowhereDenseJoin L) :=
  ⟨hnd, fun _ hA hle ↦ le_antisymm (le_nowhereDenseJoin hA) hle⟩
/-- A frame `L` admits a strongly maximal nowhere dense sublocale if and only if
`nowhereDenseJoin L` is nowhere dense. -/
theorem exists_isStronglyMaximalNowhereDense_iff :
    (∃ N : Sublocale L, IsStronglyMaximalNowhereDense N) ↔
      IsNowhereDenseSublocale (nowhereDenseJoin L) where
  mp := by rintro ⟨N, hN⟩; exact hN.eq_nowhereDenseJoin ▸ hN.1
  mpr hnd := ⟨nowhereDenseJoin L, isStronglyMaximalNowhereDense_nowhereDenseJoin hnd⟩
/-- In a non-Boolean frame `L`, `nowhereDenseJoin L` is nowhere dense if and only if
`nowhereDenseJoin L` is maximal nowhere dense. -/
theorem isNowhereDenseSublocale_nowhereDenseJoin_iff_isMaximalNowhereDense
    (hnb : ¬ IsBooleanFrame L) :
    IsNowhereDenseSublocale (nowhereDenseJoin L) ↔
      IsMaximalNowhereDense (nowhereDenseJoin L) where
  mp hnd := ⟨hnd, fun ⟨S, hS, hNS⟩ ↦ by
    have hSe : S = nowhereDenseJoin L := le_antisymm (le_nowhereDenseJoin hS) hNS.le
    rw [hSe, isNowhereDenseIn_self_iff, nowhereDenseJoin_eq_bot_iff_isBooleanFrame] at hNS
    exact hnb hNS⟩
  mpr h := h.isNowhereDenseSublocale

end FurtherProperties

/-! ### Homogeneous and weakly homogeneous maximal nowhere dense sublocales -/

section HomogeneousMaximalNowhereDense

variable {L : Type*} [Order.Frame L]

/-- A sublocale `N : Sublocale L` is *homogeneous maximal nowhere dense* if `N` is closed and
nowhere dense in `L` and every non-void `N`-regular-closed sublocale is maximal nowhere dense in
`L`. -/
def IsHomogeneousMaximalNowhereDense (N : Sublocale L) : Prop :=
  IsClosedSublocale N ∧ IsNowhereDenseSublocale N ∧
    ∀ A : Sublocale L, IsRegularClosedIn A N → A ≠ ⊥ → IsMaximalNowhereDense A
theorem isHomogeneousMaximalNowhereDense_def (N : Sublocale L) :
    IsHomogeneousMaximalNowhereDense N =
      (IsClosedSublocale N ∧ IsNowhereDenseSublocale N ∧
        ∀ A : Sublocale L, IsRegularClosedIn A N → A ≠ ⊥ → IsMaximalNowhereDense A) := by rfl
theorem isHomogeneousMaximalNowhereDense_iff {N : Sublocale L} :
    IsHomogeneousMaximalNowhereDense N ↔
      IsClosedSublocale N ∧ IsNowhereDenseSublocale N ∧
        ∀ A : Sublocale L, IsRegularClosedIn A N → A ≠ ⊥ → IsMaximalNowhereDense A := by rfl
/-- Every homogeneous maximal nowhere dense sublocale is closed. -/
theorem IsHomogeneousMaximalNowhereDense.isClosedSublocale {N : Sublocale L}
    (hN : IsHomogeneousMaximalNowhereDense N) : IsClosedSublocale N := hN.1
/-- Every homogeneous maximal nowhere dense sublocale is nowhere dense. -/
theorem IsHomogeneousMaximalNowhereDense.isNowhereDenseSublocale {N : Sublocale L}
    (hN : IsHomogeneousMaximalNowhereDense N) : IsNowhereDenseSublocale N := hN.2.1

/-- A sublocale `F : Sublocale L` is *weakly homogeneous maximal nowhere dense* if `F` is nowhere
dense in `L` and every non-void `F`-regular-closed sublocale is maximal nowhere dense in `L`. -/
def IsWeaklyHomogeneousMaximalNowhereDense (F : Sublocale L) : Prop :=
  IsNowhereDenseSublocale F ∧
    ∀ A : Sublocale L, IsRegularClosedIn A F → A ≠ ⊥ → IsMaximalNowhereDense A
theorem isWeaklyHomogeneousMaximalNowhereDense_def (F : Sublocale L) :
    IsWeaklyHomogeneousMaximalNowhereDense F =
      (IsNowhereDenseSublocale F ∧
        ∀ A : Sublocale L, IsRegularClosedIn A F → A ≠ ⊥ → IsMaximalNowhereDense A) := by rfl
theorem isWeaklyHomogeneousMaximalNowhereDense_iff {F : Sublocale L} :
    IsWeaklyHomogeneousMaximalNowhereDense F ↔
      IsNowhereDenseSublocale F ∧
        ∀ A : Sublocale L, IsRegularClosedIn A F → A ≠ ⊥ → IsMaximalNowhereDense A := by rfl
/-- Every weakly homogeneous maximal nowhere dense sublocale is nowhere dense. -/
theorem IsWeaklyHomogeneousMaximalNowhereDense.isNowhereDenseSublocale {F : Sublocale L}
    (hF : IsWeaklyHomogeneousMaximalNowhereDense F) : IsNowhereDenseSublocale F := hF.1
/-- Every homogeneous maximal nowhere dense sublocale is weakly homogeneous maximal nowhere
dense. -/
theorem IsHomogeneousMaximalNowhereDense.isWeaklyHomogeneousMaximalNowhereDense
    {N : Sublocale L} (hN : IsHomogeneousMaximalNowhereDense N) :
    IsWeaklyHomogeneousMaximalNowhereDense N := hN.2
/-- A sublocale `N` is homogeneous maximal nowhere dense if and only if `N` is closed and weakly
homogeneous maximal nowhere dense. -/
theorem isHomogeneousMaximalNowhereDense_iff_isClosed_and_weakly {N : Sublocale L} :
    IsHomogeneousMaximalNowhereDense N ↔
      IsClosedSublocale N ∧ IsWeaklyHomogeneousMaximalNowhereDense N := by rfl

end HomogeneousMaximalNowhereDense

end Papers.arxiv_2403_05508
