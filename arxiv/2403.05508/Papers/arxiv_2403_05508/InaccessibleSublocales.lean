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
# Inaccessible and Almost Inaccessible Points and Sublocales

Topological and pointfree inaccessible and almost inaccessible points and sublocales, Tychonoff
conservativity, dense-element and relative-interior characterizations, and closure laws under
standard Lean axioms for Mbekezeli Nxumalo, *On maximal nowhere dense sublocales*
(`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».IsClosedNowhereDenseSetIn`,
  `Papers.«arxiv-2403.05508».IsInaccessiblePointSet`,
  `Papers.«arxiv-2403.05508».IsAlmostInaccessiblePointSet`: Veksler's topological notions.
- `Papers.«arxiv-2403.05508».IsInaccessiblePoint`,
  `Papers.«arxiv-2403.05508».IsAlmostInaccessiblePoint`,
  `Papers.«arxiv-2403.05508».isInaccessiblePointSet_iff_spacePointElement`,
  `Papers.«arxiv-2403.05508».isAlmostInaccessiblePointSet_iff_spacePointElement`: localic
  inaccessible and almost inaccessible points and Tychonoff conservativity.
- `Papers.«arxiv-2403.05508».IsInaccessibleSublocale`,
  `Papers.«arxiv-2403.05508».IsAlmostInaccessibleSublocale`,
  `Papers.«arxiv-2403.05508».isInaccessibleSublocale_tfae`,
  `Papers.«arxiv-2403.05508».isAlmostInaccessibleSublocale_self_tfae`,
  `Papers.«arxiv-2403.05508».le_closureIn_inf_sdiff_closure_iff`,
  `Papers.«arxiv-2403.05508».isAlmostInaccessibleSublocale_iff_inf_interiorIn_eq_bot`,
  `Papers.«arxiv-2403.05508».isAlmostInaccessibleSublocale_iff_himp_sInf_le`,
  `Papers.«arxiv-2403.05508».isAlmostInaccessibleSublocale_closed_tfae`: `S`-inaccessible and
  almost `S`-inaccessible sublocales, characterizations, join laws, and $\mathfrak{c}(p)$.

## Source correspondence

- Section 4 (`\label{inaccessandmnd}`, lines 479–674) of `main.tex`
  (`arXiv:2403.05508v1`): topological definitions (lines 482–492, 527–535), Definition 4.1
  (`\label{inaccessible}`), Lemma 4.2 (`\label{lemmainacc}`, proved in `SpatialSublocales.lean` as
  `sInf_inducedSublocale_closed_inf` and `toNucleus_bot_inducedSublocale_closed_inf`), Proposition
  4.3 (`\label{vnd}`), Definition 4.4, Proposition 4.5, Definition 4.6, Proposition 4.7
  (`\label{inacccharact}`), Observation 4.8 (`\label{obsinacc}`), Lemma 4.9 (`\label{complalmost}`),
  Proposition 4.10 (`\label{complementedremote}`), Proposition 4.11 (`\label{almostinaccesprop}`),
  Remark 4.12, and Example 4.13 (`\label{inacex}`).
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Topological inaccessible and almost inaccessible points -/

section TopologicalPoints

variable {X : Type*} [TopologicalSpace X]

/-- `N` is closed and nowhere dense in `K : Set X` if `N ⊆ K` and its subspace preimage in `K` is
closed and nowhere dense. -/
def IsClosedNowhereDenseSetIn (N K : Set X) : Prop :=
  N ⊆ K ∧ IsClosed ((Subtype.val : K → X) ⁻¹' N) ∧ IsNowhereDense ((Subtype.val : K → X) ⁻¹' N)
theorem isClosedNowhereDenseSetIn_def (N K : Set X) :
    IsClosedNowhereDenseSetIn N K = (N ⊆ K ∧ IsClosed ((Subtype.val : K → X) ⁻¹' N) ∧
      IsNowhereDense ((Subtype.val : K → X) ⁻¹' N)) := by rfl
theorem isClosedNowhereDenseSetIn_iff {N K : Set X} :
    IsClosedNowhereDenseSetIn N K ↔ N ⊆ K ∧ IsClosed ((Subtype.val : K → X) ⁻¹' N) ∧
      IsNowhereDense ((Subtype.val : K → X) ⁻¹' N) := by rfl
theorem IsClosedNowhereDenseSetIn.subset {N K : Set X} (h : IsClosedNowhereDenseSetIn N K) :
    N ⊆ K := h.1
@[simp] theorem isClosedNowhereDenseSetIn_empty (K : Set X) :
    IsClosedNowhereDenseSetIn (∅ : Set X) K :=
  ⟨Set.empty_subset K, isClosed_empty, isNowhereDense_empty⟩
/-- Ambient characterization: `IsClosedNowhereDenseSetIn N K` iff `N = F ∩ K` for some closed `F`
and every open `U` with `U ∩ K ⊆ closure N` satisfies `U ∩ K = ∅`. -/
theorem isClosedNowhereDenseSetIn_iff_exists_isClosed {N K : Set X} :
    IsClosedNowhereDenseSetIn N K ↔ (∃ F : Set X, IsClosed F ∧ N = F ∩ K) ∧
      ∀ U : Set X, IsOpen U → U ∩ K ⊆ closure N → U ∩ K = ∅ where
  mp := by
    rintro ⟨hNK, hcl, hnd⟩
    obtain ⟨F, hF, hpre⟩ := isClosed_induced_iff.mp hcl
    have hNFK : N = F ∩ K := Set.ext fun x ↦
      ⟨fun hxN ↦ ⟨(Set.ext_iff.mp hpre ⟨x, hNK hxN⟩).mpr hxN, hNK hxN⟩,
       fun ⟨hxF, hxK⟩ ↦ (Set.ext_iff.mp hpre ⟨x, hxK⟩).mp hxF⟩
    refine ⟨⟨F, hF, hNFK⟩, fun U hU hUK ↦ Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxU, hxK⟩ ↦ ?_⟩
    have hclF : closure N ⊆ F := closure_minimal (hNFK ▸ Set.inter_subset_left) hF
    have hsub : (Subtype.val : K → X) ⁻¹' U ⊆ (Subtype.val : K → X) ⁻¹' N :=
      fun y hyU ↦ hNFK.symm ▸ ⟨hclF (hUK ⟨hyU, y.2⟩), y.2⟩
    have hmem : (⟨x, hxK⟩ : K) ∈ interior (closure ((Subtype.val : K → X) ⁻¹' N)) :=
      hcl.closure_eq.symm ▸ interior_maximal hsub (hU.preimage continuous_subtype_val) hxU
    rw [hnd] at hmem; exact hmem
  mpr := by
    rintro ⟨⟨F, hF, rfl⟩, hopen⟩
    have hpre : (Subtype.val : K → X) ⁻¹' (F ∩ K) = (Subtype.val : K → X) ⁻¹' F :=
      Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, Subtype.prop _⟩⟩
    have hcl_sub : IsClosed ((Subtype.val : K → X) ⁻¹' (F ∩ K)) :=
      hpre ▸ hF.preimage continuous_subtype_val
    refine ⟨Set.inter_subset_right, hcl_sub, ?_⟩
    change interior (closure ((Subtype.val : K → X) ⁻¹' (F ∩ K))) = ∅
    rw [hcl_sub.closure_eq, Set.eq_empty_iff_forall_notMem]; intro y hy
    obtain ⟨U, hU, hpreU⟩ :=
      isOpen_induced_iff.mp (isOpen_interior (s := (Subtype.val : K → X) ⁻¹' (F ∩ K)))
    have hUK : U ∩ K ⊆ closure (F ∩ K) := fun z ⟨hzU, hzK⟩ ↦ subset_closure
      (Set.mem_preimage.mp (interior_subset ((Set.ext_iff.mp hpreU ⟨z, hzK⟩).mp hzU)))
    exact Set.eq_empty_iff_forall_notMem.mp (hopen U hU hUK) y.1
      ⟨(Set.ext_iff.mp hpreU y).mpr hy, y.2⟩

/-- `x : X` is `E`-inaccessible if `x ∈ E` and `x ∉ closure N` for every `Eᶜ`-closed nowhere dense
subset `N`. -/
def IsInaccessiblePointSet (x : X) (E : Set X) : Prop :=
  x ∈ E ∧ ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ → x ∉ closure N
theorem isInaccessiblePointSet_def (x : X) (E : Set X) :
    IsInaccessiblePointSet x E =
      (x ∈ E ∧ ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ → x ∉ closure N) := by rfl
theorem isInaccessiblePointSet_iff {x : X} {E : Set X} :
    IsInaccessiblePointSet x E ↔
      x ∈ E ∧ ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ → x ∉ closure N := by rfl
theorem IsInaccessiblePointSet.mem {x : X} {E : Set X} (h : IsInaccessiblePointSet x E) : x ∈ E :=
  h.1
/-- In a `T₁` space, `IsInaccessiblePointSet x E` iff `x ∈ E` and `(closure {x})ᶜ ∪ (closure N)ᶜ`
covers `Set.univ` for every `Eᶜ`-closed nowhere dense `N`. -/
theorem isInaccessiblePointSet_iff_compl_closure_union_eq_univ [T1Space X] {x : X} {E : Set X} :
    IsInaccessiblePointSet x E ↔ x ∈ E ∧ ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ →
      (closure ({x} : Set X))ᶜ ∪ (closure N)ᶜ = Set.univ := by
  rw [isInaccessiblePointSet_iff]; refine and_congr_right fun _ ↦ forall₂_congr fun N _ ↦ ?_
  rw [closure_singleton, ← Set.compl_inter, Set.compl_univ_iff, Set.singleton_inter_eq_empty]

/-- `x : X` is almost `E`-inaccessible if `x ∈ E` and `⟨x, hx⟩` avoids the subspace interior in `E`
of `E ∩ closure N` for every `Eᶜ`-closed nowhere dense `N`. -/
def IsAlmostInaccessiblePointSet (x : X) (E : Set X) : Prop :=
  ∃ hx : x ∈ E, ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ →
    (⟨x, hx⟩ : E) ∉ interior ((Subtype.val : E → X) ⁻¹' closure N)
theorem isAlmostInaccessiblePointSet_def (x : X) (E : Set X) :
    IsAlmostInaccessiblePointSet x E = (∃ hx : x ∈ E, ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ →
      (⟨x, hx⟩ : E) ∉ interior ((Subtype.val : E → X) ⁻¹' closure N)) := by rfl
theorem isAlmostInaccessiblePointSet_iff {x : X} {E : Set X} :
    IsAlmostInaccessiblePointSet x E ↔ ∃ hx : x ∈ E, ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ →
      (⟨x, hx⟩ : E) ∉ interior ((Subtype.val : E → X) ⁻¹' closure N) := by rfl
theorem IsAlmostInaccessiblePointSet.mem {x : X} {E : Set X}
    (h : IsAlmostInaccessiblePointSet x E) : x ∈ E := h.1
/-- Ambient-closure reformulation: `IsAlmostInaccessiblePointSet x E` iff `x ∈ E` and
`x ∈ closure (E ∩ (closure N)ᶜ)` for every `Eᶜ`-closed nowhere dense `N`. -/
theorem isAlmostInaccessiblePointSet_iff_mem_closure {x : X} {E : Set X} :
    IsAlmostInaccessiblePointSet x E ↔ x ∈ E ∧ ∀ N : Set X, IsClosedNowhereDenseSetIn N Eᶜ →
      x ∈ closure (E ∩ (closure N)ᶜ) where
  mp := by
    rintro ⟨hxE, h⟩; refine ⟨hxE, fun N hN ↦ Classical.byContradiction fun hxcl ↦ h N hN ?_⟩
    have hsub : (Subtype.val : E → X) ⁻¹' (closure (E ∩ (closure N)ᶜ))ᶜ ⊆
        (Subtype.val : E → X) ⁻¹' closure N :=
      fun y hy ↦ Classical.byContradiction fun hyN ↦ hy (subset_closure ⟨y.2, hyN⟩)
    exact interior_maximal hsub (isClosed_closure.isOpen_compl.preimage continuous_subtype_val) hxcl
  mpr := by
    rintro ⟨hxE, h⟩; refine ⟨hxE, fun N hN hxint ↦ ?_⟩
    obtain ⟨U, hU, hpreU⟩ :=
      isOpen_induced_iff.mp (isOpen_interior (s := (Subtype.val : E → X) ⁻¹' closure N))
    have hcl_sub : closure (E ∩ (closure N)ᶜ) ⊆ Uᶜ := closure_minimal (fun y ⟨hyE, hyN⟩ hyU ↦
      hyN (Set.mem_preimage.mp (interior_subset ((Set.ext_iff.mp hpreU ⟨y, hyE⟩).mp hyU))))
      hU.isClosed_compl
    exact hcl_sub (h N hN) ((Set.ext_iff.mp hpreU ⟨x, hxE⟩).mpr hxint)

end TopologicalPoints

/-! ### Localic inaccessible and almost inaccessible points and Tychonoff conservativity -/

section LocalicPoints

variable {L : Type*} [Order.Frame L]

/-- A meet-prime element `p : L` is `S`-inaccessible if `p ∈ S` and `N.toNucleus ⊥ ⊔ p = ⊤` for
every `(⊤ \ S)`-closed nowhere dense sublocale `N`. -/
def IsInaccessiblePoint (p : L) (S : Sublocale L) : Prop :=
  InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L, IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) →
    IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → N.toNucleus ⊥ ⊔ p = ⊤
theorem isInaccessiblePoint_def (p : L) (S : Sublocale L) :
    IsInaccessiblePoint p S = (InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) →
        IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → N.toNucleus ⊥ ⊔ p = ⊤) := by rfl
theorem isInaccessiblePoint_iff {p : L} {S : Sublocale L} :
    IsInaccessiblePoint p S ↔ InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) →
        IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → N.toNucleus ⊥ ⊔ p = ⊤ := by rfl
/-- Reformulation of `IsInaccessiblePoint p S` using `sInf (N : Set L)`. -/
theorem isInaccessiblePoint_iff_sInf {p : L} {S : Sublocale L} :
    IsInaccessiblePoint p S ↔ InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) →
        IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → sInf (N : Set L) ⊔ p = ⊤ := by
  simp_rw [isInaccessiblePoint_iff, Sublocale.toNucleus_bot_eq_sInf]
private lemma isInaccessiblePoint_iff_not_le [Order.IsRegularFrame L] {p : L} {S : Sublocale L} :
    IsInaccessiblePoint p S ↔ InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) →
        IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → ¬ N.toNucleus ⊥ ≤ p := by
  rw [isInaccessiblePoint_iff]; exact and_congr_right fun hp ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ sup_infPrime_eq_top_iff_not_le hp

/-- A meet-prime element `p : L` is almost `S`-inaccessible if `p ∈ S` and
`p ∈ closureIn S (S ⊓ (⊤ \ N.closure))` for every `(⊤ \ S)`-closed nowhere dense sublocale `N`. -/
def IsAlmostInaccessiblePoint (p : L) (S : Sublocale L) : Prop :=
  InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L, IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) →
    IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
      p ∈ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure))
theorem isAlmostInaccessiblePoint_def (p : L) (S : Sublocale L) :
    IsAlmostInaccessiblePoint p S = (InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) → IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
        p ∈ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure))) := by rfl
theorem isAlmostInaccessiblePoint_iff {p : L} {S : Sublocale L} :
    IsAlmostInaccessiblePoint p S ↔ InfPrime p ∧ p ∈ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) → IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
        p ∈ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure)) := by rfl

end LocalicPoints

section SpatialPointConservativity

private lemma isNowhereDenseIn_inducedSublocale_iff {X : Type*} [TopologicalSpace X] [TDSpace X]
    {N K : Set X} (hNK : N ⊆ K) :
    IsNowhereDenseIn (inducedSublocale N) (inducedSublocale K) ↔
      ∀ U : Set X, IsOpen U → U ∩ K ⊆ closure N → U ∩ K = ∅ := by
  rw [isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot, and_iff_right (inducedSublocale_mono hNK)]
  refine ⟨fun hbot U hU hUK ↦ ?_, fun hall ↦ ?_⟩
  · have hW_eq : inducedSublocale K ⊓ Sublocale.openSublocale ⟨U, hU⟩ =
        inducedSublocale (U ∩ K) := by
      rw [← inducedSublocale_of_isOpen hU, ← inducedSublocale_inter_of_isOpen_right K hU,
        Set.inter_comm]
    have hW_open : IsOpenSublocaleIn (inducedSublocale K ⊓ Sublocale.openSublocale ⟨U, hU⟩)
        (inducedSublocale K) := isOpenSublocaleIn_iff.mpr ⟨⟨U, hU⟩, rfl⟩
    have hW_le : inducedSublocale K ⊓ Sublocale.openSublocale ⟨U, hU⟩ ≤
        closureIn (inducedSublocale K) (inducedSublocale N) := by
      rw [closureIn_def, closure_inducedSublocale]
      exact le_inf inf_le_left (hW_eq ▸ inducedSublocale_mono hUK)
    exact inducedSublocale_eq_bot_iff.mp
      (hW_eq ▸ le_bot_iff.mp (((le_interiorIn_iff hW_open).mpr hW_le).trans_eq hbot))
  · rw [interiorIn_def]
    refine le_bot_iff.mp (sSup_le fun W ⟨hWopen, hWle⟩ ↦ ?_)
    obtain ⟨⟨U, hU⟩, hUo⟩ := isOpenSublocaleIn_iff.mp hWopen
    have hW_eq : W = inducedSublocale (U ∩ K) := by
      rw [hUo, ← inducedSublocale_of_isOpen hU, ← inducedSublocale_inter_of_isOpen_right K hU,
        Set.inter_comm]
    have hUK : U ∩ K ⊆ closure N := by
      rw [← inducedSublocale_le_inducedSublocale_iff, ← closure_inducedSublocale, ← hW_eq]
      rw [closureIn_def] at hWle; exact hWle.trans inf_le_right
    rw [hW_eq, hall U hU hUK, inducedSublocale_empty]

private lemma isClosedNowhereDenseIn_sdiff_inducedSublocale_iff {X : Type*} [TopologicalSpace X]
    [TDSpace X] {E : Set X} {K : Sublocale (TopologicalSpace.Opens X)} :
    (IsClosedSublocaleIn K ((⊤ : Sublocale (TopologicalSpace.Opens X)) \ inducedSublocale E) ∧
      IsNowhereDenseIn K ((⊤ : Sublocale (TopologicalSpace.Opens X)) \ inducedSublocale E)) ↔
      ∃ F : Set X, IsClosed F ∧ K = inducedSublocale F ⊓ inducedSublocale Eᶜ ∧
        IsClosedNowhereDenseSetIn (F ∩ Eᶜ) Eᶜ := by
  rw [top_sdiff', ← inducedSublocale_compl]
  refine ⟨fun ⟨hcl, hnd⟩ ↦ ?_, ?_⟩
  · obtain ⟨Uo, rfl⟩ := isClosedSublocaleIn_iff.mp hcl
    let F : Set X := (Uo : Set X)ᶜ
    have hF : IsClosed F := Uo.isOpen.isClosed_compl
    have hUo : Sublocale.closedSublocale Uo = inducedSublocale F := by
      rw [inducedSublocale_of_isClosed hF]; congr 1; ext x; simp [F]
    have hK_eq : inducedSublocale Eᶜ ⊓ Sublocale.closedSublocale Uo =
        inducedSublocale F ⊓ inducedSublocale Eᶜ := by rw [hUo, inf_comm]
    have hK_ind : inducedSublocale F ⊓ inducedSublocale Eᶜ = inducedSublocale (F ∩ Eᶜ) :=
      (inducedSublocale_inter_of_isClosed_left hF Eᶜ).symm
    refine ⟨F, hF, hK_eq, isClosedNowhereDenseSetIn_iff_exists_isClosed.mpr ⟨⟨F, hF, rfl⟩, ?_⟩⟩
    exact (isNowhereDenseIn_inducedSublocale_iff Set.inter_subset_right).mp (hK_ind ▸ hK_eq ▸ hnd)
  · rintro ⟨F, hF, rfl, hnd_set⟩
    have hcl_in : IsClosedSublocaleIn (inducedSublocale F ⊓ inducedSublocale Eᶜ)
        (inducedSublocale Eᶜ) := isClosedSublocaleIn_iff.mpr
      ⟨⟨Fᶜ, hF.isOpen_compl⟩, by rw [inf_comm, inducedSublocale_of_isClosed hF]⟩
    have hK_ind := (inducedSublocale_inter_of_isClosed_left hF Eᶜ).symm
    exact ⟨hcl_in, hK_ind.symm ▸ (isNowhereDenseIn_inducedSublocale_iff
      Set.inter_subset_right).mpr (isClosedNowhereDenseSetIn_iff_exists_isClosed.mp hnd_set).2⟩

private lemma not_toNucleus_bot_inducedSublocale_le_iff {X : Type*} [TopologicalSpace X]
    {F E : Set X} (hF : IsClosed F) {x : X} :
    ¬ (inducedSublocale F ⊓ inducedSublocale Eᶜ).toNucleus ⊥ ≤ spacePointElement x ↔
      x ∉ closure (F ∩ Eᶜ) := by
  rw [toNucleus_bot_inducedSublocale_closed_inf hF Eᶜ, le_spacePointElement_iff, not_not]
  change x ∈ interior ((Eᶜ)ᶜ ∪ Fᶜ) ↔ x ∉ closure (F ∩ Eᶜ)
  have hcompl : (Eᶜ)ᶜ ∪ Fᶜ = (F ∩ Eᶜ)ᶜ := by rw [Set.compl_inter, compl_compl, Set.union_comm]
  rw [hcompl, interior_compl, Set.mem_compl_iff]

/-- On a Tychonoff space `X`, `x : X` is `E`-inaccessible iff `spacePointElement x` is an
`(inducedSublocale E)`-inaccessible point in `Sublocale (TopologicalSpace.Opens X)`. -/
theorem isInaccessiblePointSet_iff_spacePointElement {X : Type*} [TopologicalSpace X]
    [T35Space X] {x : X} {E : Set X} :
    IsInaccessiblePointSet x E ↔
      IsInaccessiblePoint (spacePointElement x) (inducedSublocale E) := by
  rw [isInaccessiblePointSet_iff, isInaccessiblePoint_iff_not_le,
    and_iff_right (infPrime_spacePointElement x), spacePointElement_mem_inducedSublocale_iff]
  refine and_congr_right fun _ ↦ ⟨fun h K hcl hnd ↦ ?_, fun h N hN ↦ ?_⟩
  · obtain ⟨F, hF, rfl, hnds⟩ := isClosedNowhereDenseIn_sdiff_inducedSublocale_iff.mp ⟨hcl, hnd⟩
    exact (not_toNucleus_bot_inducedSublocale_le_iff hF).mpr (h (F ∩ Eᶜ) hnds)
  · obtain ⟨⟨F, hF, rfl⟩, _⟩ := isClosedNowhereDenseSetIn_iff_exists_isClosed.mp hN
    have hK := isClosedNowhereDenseIn_sdiff_inducedSublocale_iff.mpr ⟨F, hF, rfl, hN⟩
    exact (not_toNucleus_bot_inducedSublocale_le_iff hF).mp (h _ hK.1 hK.2)

private lemma spacePointElement_mem_closureIn_inducedSublocale_iff {X : Type*} [TopologicalSpace X]
    [TDSpace X] {F E : Set X} (hF : IsClosed F) {x : X} :
    spacePointElement x ∈ closureIn (inducedSublocale E)
      (inducedSublocale E ⊓ ((⊤ : Sublocale (TopologicalSpace.Opens X)) \
        (inducedSublocale F ⊓ inducedSublocale Eᶜ).closure)) ↔
      x ∈ E ∧ x ∈ closure (E ∩ (closure (F ∩ Eᶜ))ᶜ) := by
  rw [closureIn_def, ← inducedSublocale_inter_of_isClosed_left hF Eᶜ, closure_inducedSublocale,
    top_sdiff', ← inducedSublocale_compl,
    ← inducedSublocale_inter_of_isOpen_right E isClosed_closure.isOpen_compl,
    closure_inducedSublocale, Sublocale.mem_inf, spacePointElement_mem_inducedSublocale_iff,
    spacePointElement_mem_inducedSublocale_iff]

/-- On a Tychonoff space `X`, `x : X` is almost `E`-inaccessible iff `spacePointElement x` is an
almost `(inducedSublocale E)`-inaccessible point in `Sublocale (TopologicalSpace.Opens X)`. -/
theorem isAlmostInaccessiblePointSet_iff_spacePointElement {X : Type*} [TopologicalSpace X]
    [T35Space X] {x : X} {E : Set X} :
    IsAlmostInaccessiblePointSet x E ↔
      IsAlmostInaccessiblePoint (spacePointElement x) (inducedSublocale E) := by
  rw [isAlmostInaccessiblePointSet_iff_mem_closure, isAlmostInaccessiblePoint_iff,
    and_iff_right (infPrime_spacePointElement x), spacePointElement_mem_inducedSublocale_iff]
  refine and_congr_right fun hxE ↦ ⟨fun h K hcl hnd ↦ ?_, fun h N hN ↦ ?_⟩
  · obtain ⟨F, hF, rfl, hnds⟩ := isClosedNowhereDenseIn_sdiff_inducedSublocale_iff.mp ⟨hcl, hnd⟩
    exact (spacePointElement_mem_closureIn_inducedSublocale_iff hF).mpr ⟨hxE, h (F ∩ Eᶜ) hnds⟩
  · obtain ⟨⟨F, hF, rfl⟩, _⟩ := isClosedNowhereDenseSetIn_iff_exists_isClosed.mp hN
    have hK := isClosedNowhereDenseIn_sdiff_inducedSublocale_iff.mpr ⟨F, hF, rfl, hN⟩
    exact ((spacePointElement_mem_closureIn_inducedSublocale_iff hF).mp (h _ hK.1 hK.2)).2

end SpatialPointConservativity

/-! ### Inaccessible and almost inaccessible sublocales and characterizations -/

section SublocaleCharacterizations

variable {L : Type*} [Order.Frame L]

/-- `T` is `S`-inaccessible if `T ≤ S` and `T ⊓ N.closure = ⊥` for `(⊤ \ S)`-nowhere dense `N`. -/
def IsInaccessibleSublocale (T S : Sublocale L) : Prop :=
  T ≤ S ∧ ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → T ⊓ N.closure = ⊥
theorem isInaccessibleSublocale_def (T S : Sublocale L) :
    IsInaccessibleSublocale T S = (T ≤ S ∧
      ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → T ⊓ N.closure = ⊥) := by rfl
theorem isInaccessibleSublocale_iff {T S : Sublocale L} :
    IsInaccessibleSublocale T S ↔ T ≤ S ∧
      ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → T ⊓ N.closure = ⊥ := by rfl
theorem IsInaccessibleSublocale.le {T S : Sublocale L} (h : IsInaccessibleSublocale T S) : T ≤ S :=
  h.1

/-- `T` is almost `S`-inaccessible if `T ≤ S` and `T ≤ closureIn S (S ⊓ (⊤ \ N.closure))` for every
`(⊤ \ S)`-nowhere dense `N`. -/
def IsAlmostInaccessibleSublocale (T S : Sublocale L) : Prop :=
  T ≤ S ∧ ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
    T ≤ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure))
theorem isAlmostInaccessibleSublocale_def (T S : Sublocale L) :
    IsAlmostInaccessibleSublocale T S = (T ≤ S ∧ ∀ N : Sublocale L,
      IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
        T ≤ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure))) := by rfl
theorem isAlmostInaccessibleSublocale_iff {T S : Sublocale L} :
    IsAlmostInaccessibleSublocale T S ↔ T ≤ S ∧ ∀ N : Sublocale L,
      IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
        T ≤ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure)) := by rfl
theorem IsAlmostInaccessibleSublocale.le {T S : Sublocale L}
    (h : IsAlmostInaccessibleSublocale T S) : T ≤ S := h.1

/-- Whenever `N ≤ K`, the ambient closure of `closureIn K N` equals `N.closure`. -/
theorem closure_closureIn_of_le {N K : Sublocale L} (hNK : N ≤ K) :
    (closureIn K N).closure = N.closure := by
  rw [closureIn_def]; exact le_antisymm ((Sublocale.closure_mono inf_le_right).trans_eq
    N.closure_idem) (Sublocale.closure_mono (le_inf hNK N.le_closure))
/-- If `N` is `K`-nowhere dense, then `closureIn K N` is also `K`-nowhere dense. -/
theorem IsNowhereDenseIn.closureIn {N K : Sublocale L} (hN : IsNowhereDenseIn N K) :
    IsNowhereDenseIn (closureIn K N) K := by
  rw [isNowhereDenseIn_iff_le_closure_inf_hnot_closure] at hN ⊢
  rw [closure_closureIn_of_le hN.1, closureIn_def]; exact ⟨inf_le_left, hN.2⟩
/-- Testing `(⊤ \ S)`-closed nowhere dense sublocales suffices for `IsInaccessibleSublocale`. -/
theorem isInaccessibleSublocale_iff_forall_isClosedSublocaleIn {T S : Sublocale L} :
    IsInaccessibleSublocale T S ↔ T ≤ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) →
        IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → T ⊓ N.closure = ⊥ where
  mp h := ⟨h.1, fun N _ hnd ↦ h.2 N hnd⟩
  mpr h := ⟨h.1, fun N hnd ↦ closure_closureIn_of_le hnd.le ▸
    h.2 _ (isClosedSublocaleIn_closureIn ((⊤ : Sublocale L) \ S) N) hnd.closureIn⟩
/-- `(⊤ \ S)`-closed nowhere dense sublocales suffice for `IsAlmostInaccessibleSublocale`. -/
theorem isAlmostInaccessibleSublocale_iff_forall_isClosedSublocaleIn {T S : Sublocale L} :
    IsAlmostInaccessibleSublocale T S ↔ T ≤ S ∧ ∀ N : Sublocale L,
      IsClosedSublocaleIn N ((⊤ : Sublocale L) \ S) → IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
        T ≤ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure)) where
  mp h := ⟨h.1, fun N _ hnd ↦ h.2 N hnd⟩
  mpr h := ⟨h.1, fun N hnd ↦ closure_closureIn_of_le hnd.le ▸
    h.2 _ (isClosedSublocaleIn_closureIn ((⊤ : Sublocale L) \ S) N) hnd.closureIn⟩

private lemma toNucleus_bot_inf_closedSublocale_of_mem {K : Sublocale L} {a : L} (ha : a ∈ K) :
    (K ⊓ Sublocale.closedSublocale a).toNucleus ⊥ = a := by
  rw [Sublocale.toNucleus_bot_eq_sInf]
  exact le_antisymm
    (sInf_le (Sublocale.mem_inf.mpr ⟨ha, Sublocale.mem_closedSublocale_iff.mpr le_rfl⟩))
    (le_sInf fun _ hz ↦ Sublocale.mem_closedSublocale_iff.mp (Sublocale.mem_inf.mp hz).2)
private lemma closure_inf_closedSublocale_of_mem {K : Sublocale L} {a : L} (ha : a ∈ K) :
    (K ⊓ Sublocale.closedSublocale a).closure = Sublocale.closedSublocale a := by
  rw [Sublocale.closure_eq_closedSublocale_toNucleus_bot,
    toNucleus_bot_inf_closedSublocale_of_mem ha]
private lemma isNowhereDenseIn_inf_closedSublocale_of_isDenseElementIn {K : Sublocale L} {a : L}
    (ha : IsDenseElementIn K a) : IsNowhereDenseIn (K ⊓ Sublocale.closedSublocale a) K := by
  rw [isNowhereDenseIn_iff_isDenseElementIn_toNucleus_bot,
    toNucleus_bot_inf_closedSublocale_of_mem (isDenseElementIn_iff.mp ha).1]
  exact ⟨inf_le_left, ha⟩

/-- Closed-sublocale dense-element characterization of `IsInaccessibleSublocale T S` for `T ≤ S`. -/
theorem isInaccessibleSublocale_iff_forall_isDenseElementIn_inf_closedSublocale
    {T S : Sublocale L} (hTS : T ≤ S) :
    IsInaccessibleSublocale T S ↔ ∀ x : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) x →
      T ⊓ Sublocale.closedSublocale x = ⊥ where
  mp h _ hx := closure_inf_closedSublocale_of_mem (isDenseElementIn_iff.mp hx).1 ▸
    h.2 _ (isNowhereDenseIn_inf_closedSublocale_of_isDenseElementIn hx)
  mpr h := ⟨hTS, fun N hN ↦ Sublocale.closure_eq_closedSublocale_toNucleus_bot N ▸
    h (N.toNucleus ⊥) (isNowhereDenseIn_iff_isDenseElementIn_toNucleus_bot.mp hN).2⟩
/-- Open-sublocale dense-element characterization of `IsInaccessibleSublocale T S` for `T ≤ S`. -/
theorem isInaccessibleSublocale_iff_forall_isDenseElementIn_le_openSublocale
    {T S : Sublocale L} (hTS : T ≤ S) :
    IsInaccessibleSublocale T S ↔ ∀ x : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) x →
      T ≤ Sublocale.openSublocale x := by
  rw [isInaccessibleSublocale_iff_forall_isDenseElementIn_inf_closedSublocale hTS]
  exact forall₂_congr fun x _ ↦ ((isComplementedSublocale_closedSublocale x).inf_eq_bot_iff_le_hnot
    ).trans (by rw [supplement_closedSublocale])
/-- Nucleus dense-element characterization of `IsInaccessibleSublocale T S` for `T ≤ S`. -/
theorem isInaccessibleSublocale_iff_forall_isDenseElementIn_toNucleus_eq_top
    {T S : Sublocale L} (hTS : T ≤ S) :
    IsInaccessibleSublocale T S ↔ ∀ x : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) x →
      T.toNucleus x = ⊤ :=
  (isInaccessibleSublocale_iff_forall_isDenseElementIn_le_openSublocale hTS).trans
    (forall₂_congr fun _ _ ↦ le_openSublocale_iff_toNucleus_eq_top)
/-- Four-way equivalence characterizing `IsInaccessibleSublocale T S` for `T ≤ S`. -/
theorem isInaccessibleSublocale_tfae {T S : Sublocale L} (hTS : T ≤ S) :
    [IsInaccessibleSublocale T S,
      ∀ x : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) x → T ⊓ Sublocale.closedSublocale x = ⊥,
      ∀ x : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) x → T ≤ Sublocale.openSublocale x,
      ∀ x : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) x → T.toNucleus x = ⊤].TFAE := by
  tfae_have 1 ↔ 2 := isInaccessibleSublocale_iff_forall_isDenseElementIn_inf_closedSublocale hTS
  tfae_have 1 ↔ 3 := isInaccessibleSublocale_iff_forall_isDenseElementIn_le_openSublocale hTS
  tfae_have 1 ↔ 4 := isInaccessibleSublocale_iff_forall_isDenseElementIn_toNucleus_eq_top hTS
  tfae_finish

/-- For any sublocales `F` and `A`, `F ≤ closureIn F (F ⊓ A)` iff `F = closureIn F (F ⊓ A)`. -/
theorem le_closureIn_inf_iff_eq (F A : Sublocale L) :
    F ≤ closureIn F (F ⊓ A) ↔ F = closureIn F (F ⊓ A) := by
  rw [closureIn_def]; exact ⟨fun h ↦ le_antisymm h inf_le_left, fun h ↦ h.le⟩
/-- For any sublocales `F` and `A`, `F ≤ closureIn F (F ⊓ A)` iff `IsDenseIn (F ⊓ A) F`. -/
theorem le_closureIn_inf_iff_isDenseIn (F A : Sublocale L) :
    F ≤ closureIn F (F ⊓ A) ↔ IsDenseIn (F ⊓ A) F := by
  rw [le_closureIn_inf_iff_eq, isDenseIn_iff, and_iff_right inf_le_left, eq_comm]
/-- Self-almost-inaccessibility characterization of `F` via equality with `closureIn F`. -/
theorem isAlmostInaccessibleSublocale_self_iff_forall_eq_closureIn {F : Sublocale L} :
    IsAlmostInaccessibleSublocale F F ↔ ∀ N : Sublocale L,
      IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
        F = closureIn F (F ⊓ ((⊤ : Sublocale L) \ N.closure)) := by
  rw [isAlmostInaccessibleSublocale_iff, and_iff_right le_rfl]
  exact forall₂_congr fun N _ ↦ le_closureIn_inf_iff_eq F ((⊤ : Sublocale L) \ N.closure)
/-- Self-almost-inaccessibility characterization of `F` via `IsDenseIn`. -/
theorem isAlmostInaccessibleSublocale_self_iff_forall_isDenseIn {F : Sublocale L} :
    IsAlmostInaccessibleSublocale F F ↔ ∀ N : Sublocale L,
      IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
        IsDenseIn (F ⊓ ((⊤ : Sublocale L) \ N.closure)) F := by
  rw [isAlmostInaccessibleSublocale_iff, and_iff_right le_rfl]
  exact forall₂_congr fun N _ ↦ le_closureIn_inf_iff_isDenseIn F ((⊤ : Sublocale L) \ N.closure)
/-- Three-way equivalence characterizing `IsAlmostInaccessibleSublocale F F`. -/
theorem isAlmostInaccessibleSublocale_self_tfae (F : Sublocale L) :
    [IsAlmostInaccessibleSublocale F F,
      ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
        F = closureIn F (F ⊓ ((⊤ : Sublocale L) \ N.closure)),
      ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
        IsDenseIn (F ⊓ ((⊤ : Sublocale L) \ N.closure)) F].TFAE := by
  tfae_have 1 ↔ 2 := isAlmostInaccessibleSublocale_self_iff_forall_eq_closureIn
  tfae_have 1 ↔ 3 := isAlmostInaccessibleSublocale_self_iff_forall_isDenseIn
  tfae_finish

/-- For complemented `S` and `T ≤ S`, `T ≤ closureIn S (S ⊓ (⊤ \ N.closure))` iff
`T ⊓ interiorIn S (S ⊓ N.closure) = ⊥`. -/
theorem le_closureIn_inf_sdiff_closure_iff {N S T : Sublocale L} (hS : IsComplementedSublocale S)
    (hTS : T ≤ S) :
    T ≤ closureIn S (S ⊓ ((⊤ : Sublocale L) \ N.closure)) ↔
      T ⊓ interiorIn S (S ⊓ N.closure) = ⊥ := by
  have hsdiff : S \ (S ⊓ N.closure) = S ⊓ ((⊤ : Sublocale L) \ N.closure) := by
    rw [(hS.inf (isComplementedSublocale_closure N)).sdiff_eq_inf_hnot, hnot_inf_distrib,
      inf_sup_left, hS.inf_hnot_eq_bot, bot_sup_eq, top_sdiff']
  let A := S ⊓ ((⊤ : Sublocale L) \ N.closure)
  rw [closureIn_def, interiorIn_eq_inf_hnot_closure_sdiff, hsdiff, ← inf_assoc,
    inf_eq_left.mpr hTS, ← (isComplementedSublocale_closure A).le_iff_inf_hnot_eq_bot]
  exact ⟨fun h ↦ h.trans inf_le_right, fun h ↦ le_inf hTS h⟩
/-- For complemented `S` and `T ≤ S`, `T` is almost `S`-inaccessible iff
`T ⊓ interiorIn S (S ⊓ N.closure) = ⊥` for every `(⊤ \ S)`-nowhere dense `N`. -/
theorem isAlmostInaccessibleSublocale_iff_inf_interiorIn_eq_bot {S T : Sublocale L}
    (hS : IsComplementedSublocale S) (hTS : T ≤ S) :
    IsAlmostInaccessibleSublocale T S ↔ ∀ N : Sublocale L,
      IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) → T ⊓ interiorIn S (S ⊓ N.closure) = ⊥ := by
  rw [isAlmostInaccessibleSublocale_iff, and_iff_right hTS]
  exact forall₂_congr fun _ _ ↦ le_closureIn_inf_sdiff_closure_iff hS hTS
/-- For closed `S` and `T ≤ S`, `T` is almost `S`-inaccessible iff
`a ⇨ sInf (S : Set L) ≤ sInf (T : Set L)` for every `(⊤ \ S)`-dense element `a : L`. -/
theorem isAlmostInaccessibleSublocale_iff_himp_sInf_le {S T : Sublocale L}
    (hS : IsClosedSublocale S) (hTS : T ≤ S) :
    IsAlmostInaccessibleSublocale T S ↔ ∀ a : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) a →
      a ⇨ sInf (S : Set L) ≤ sInf (T : Set L) := by
  have hS_eq : S = Sublocale.closedSublocale (sInf (S : Set L)) :=
    (isClosedSublocale_iff_closure_eq.mp hS).symm.trans S.closure_eq_closedSublocale_sInf
  have key : ∀ a : L, T ≤ closureIn S (S ⊓ ((⊤ : Sublocale L) \ Sublocale.closedSublocale a)) ↔
      a ⇨ sInf (S : Set L) ≤ sInf (T : Set L) := fun a ↦ by
    rw [closureIn_eq_closure_of_isClosedSublocale hS inf_le_left, top_sdiff',
      supplement_closedSublocale]
    conv_lhs => rw [hS_eq, inf_comm, closure_openSublocale_inf_closedSublocale]
    rw [← Sublocale.closure_le_closedSublocale_iff, Sublocale.closure_eq_closedSublocale_sInf T,
      Sublocale.closedSublocale_le_closedSublocale_iff]
  rw [isAlmostInaccessibleSublocale_iff, and_iff_right hTS]
  refine ⟨fun h a ha ↦ ?_, fun h N hN ↦ ?_⟩
  · have hle := h _ (isNowhereDenseIn_inf_closedSublocale_of_isDenseElementIn ha)
    rw [closure_inf_closedSublocale_of_mem (isDenseElementIn_iff.mp ha).1] at hle
    exact (key a).mp hle
  · rw [Sublocale.closure_eq_closedSublocale_toNucleus_bot]
    exact (key (N.toNucleus ⊥)).mpr
      (h (N.toNucleus ⊥) (isNowhereDenseIn_iff_isDenseElementIn_toNucleus_bot.mp hN).2)
/-- Three-way equivalence characterizing `IsAlmostInaccessibleSublocale T S` for closed `S`. -/
theorem isAlmostInaccessibleSublocale_closed_tfae {S T : Sublocale L} (hS : IsClosedSublocale S)
    (hTS : T ≤ S) :
    [IsAlmostInaccessibleSublocale T S,
      ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ S) →
        T ⊓ interiorIn S (S ⊓ N.closure) = ⊥,
      ∀ a : L, IsDenseElementIn ((⊤ : Sublocale L) \ S) a →
        a ⇨ sInf (S : Set L) ≤ sInf (T : Set L)].TFAE := by
  tfae_have 1 ↔ 2 := isAlmostInaccessibleSublocale_iff_inf_interiorIn_eq_bot
    hS.isComplementedSublocale hTS
  tfae_have 1 ↔ 3 := isAlmostInaccessibleSublocale_iff_himp_sInf_le hS hTS
  tfae_finish

end SublocaleCharacterizations

/-! ### Structural properties, self-inaccessibility remark, and point-sublocale example -/

section StructuralProperties

variable {L : Type*} [Order.Frame L]

/-- Every `S`-inaccessible sublocale is almost `S`-inaccessible. -/
theorem IsInaccessibleSublocale.isAlmostInaccessibleSublocale {T S : Sublocale L}
    (h : IsInaccessibleSublocale T S) : IsAlmostInaccessibleSublocale T S := by
  refine ⟨h.1, fun N hN ↦ ?_⟩
  have hle : T ≤ (⊤ : Sublocale L) \ N.closure := (top_sdiff' N.closure).symm ▸
    (isComplementedSublocale_closure N).inf_eq_bot_iff_le_hnot.mp (h.2 N hN)
  rw [closureIn_def]; exact le_inf h.1 ((le_inf h.1 hle).trans (Sublocale.le_closure _))
/-- Downward closure of `S`-inaccessible sublocales in the first argument. -/
theorem IsInaccessibleSublocale.mono_left {A B S : Sublocale L} (hA : IsInaccessibleSublocale A S)
    (hBA : B ≤ A) : IsInaccessibleSublocale B S :=
  ⟨hBA.trans hA.1, fun N hN ↦ le_bot_iff.mp ((inf_le_inf_right _ hBA).trans_eq (hA.2 N hN))⟩
/-- Downward closure of almost `S`-inaccessible sublocales in the first argument. -/
theorem IsAlmostInaccessibleSublocale.mono_left {A B S : Sublocale L}
    (hA : IsAlmostInaccessibleSublocale A S) (hBA : B ≤ A) : IsAlmostInaccessibleSublocale B S :=
  ⟨hBA.trans hA.1, fun N hN ↦ hBA.trans (hA.2 N hN)⟩
@[simp] theorem isInaccessibleSublocale_bot_left (S : Sublocale L) :
    IsInaccessibleSublocale ⊥ S := ⟨bot_le, fun _ _ ↦ bot_inf_eq _⟩
@[simp] theorem isAlmostInaccessibleSublocale_bot_left (S : Sublocale L) :
    IsAlmostInaccessibleSublocale ⊥ S :=
  (isInaccessibleSublocale_bot_left S).isAlmostInaccessibleSublocale
/-- Every open sublocale `S` of `L` is `S`-inaccessible in `Sublocale L`. -/
theorem IsOpenSublocale.isInaccessibleSublocale_self {S : Sublocale L} (hS : IsOpenSublocale S) :
    IsInaccessibleSublocale S S := by
  refine ⟨le_rfl, fun N hN ↦ ?_⟩
  have hcl_le : N.closure ≤ ￢S := (Sublocale.closure_mono (top_sdiff' S ▸ hN.le)).trans_eq
    (isClosedSublocale_iff_closure_eq.mp hS.isClosedSublocale_hnot)
  exact le_bot_iff.mp
    ((inf_le_inf_left S hcl_le).trans_eq hS.isComplementedSublocale.inf_hnot_eq_bot)
/-- The top sublocale `⊤ : Sublocale L` is `⊤`-inaccessible. -/
theorem isInaccessibleSublocale_top_self : IsInaccessibleSublocale (⊤ : Sublocale L) ⊤ :=
  isOpenSublocale_top.isInaccessibleSublocale_self
@[simp] theorem isInaccessibleSublocale_top_right (B : Sublocale L) :
    IsInaccessibleSublocale B ⊤ := isInaccessibleSublocale_top_self.mono_left le_top
/-- The top sublocale `⊤ : Sublocale L` is almost `⊤`-inaccessible. -/
theorem isAlmostInaccessibleSublocale_top_self :
    IsAlmostInaccessibleSublocale (⊤ : Sublocale L) ⊤ :=
  isInaccessibleSublocale_top_self.isAlmostInaccessibleSublocale
@[simp] theorem isAlmostInaccessibleSublocale_top_right (B : Sublocale L) :
    IsAlmostInaccessibleSublocale B ⊤ :=
  (isInaccessibleSublocale_top_right B).isAlmostInaccessibleSublocale
/-- If `S` is complemented and `T ≤ ⊤ \ S` is open in `L`, then `T` is `(⊤ \ S)`-inaccessible. -/
theorem IsComplementedSublocale.isInaccessibleSublocale_sdiff_of_isOpenSublocale
    {S T : Sublocale L} (hS : IsComplementedSublocale S) (hT_le : T ≤ (⊤ : Sublocale L) \ S)
    (hT_open : IsOpenSublocale T) : IsInaccessibleSublocale T ((⊤ : Sublocale L) \ S) := by
  refine ⟨hT_le, fun N hN ↦ hT_open.inf_closure_eq_bot ?_⟩
  have hNS : N ≤ S := by have hle := hN.le; rwa [top_sdiff', top_sdiff', hS.hnot_hnot_eq] at hle
  exact le_bot_iff.mp ((inf_le_inf (top_sdiff' S ▸ hT_le) hNS).trans_eq hS.hnot_inf_eq_bot)
/-- Arbitrary joins of `S`-inaccessible sublocales are `S`-inaccessible. -/
theorem IsInaccessibleSublocale.sSup {𝒰 : Set (Sublocale L)} {S : Sublocale L}
    (h𝒰 : ∀ U ∈ 𝒰, IsInaccessibleSublocale U S) : IsInaccessibleSublocale (sSup 𝒰) S := by
  refine ⟨sSup_le fun U hU ↦ (h𝒰 U hU).1, fun N hN ↦ ?_⟩
  rw [inf_comm, isLinearSublocale_iff.mp (isComplementedSublocale_closure N).isLinearSublocale 𝒰]
  exact le_bot_iff.mp (iSup₂_le fun U hU ↦ (inf_comm N.closure U).trans_le ((h𝒰 U hU).2 N hN).le)
/-- Indexed joins of `S`-inaccessible sublocales are `S`-inaccessible. -/
theorem IsInaccessibleSublocale.iSup {ι : Sort*} {f : ι → Sublocale L} {S : Sublocale L}
    (hf : ∀ i, IsInaccessibleSublocale (f i) S) : IsInaccessibleSublocale (⨆ i, f i) S :=
  .sSup (Set.forall_mem_range.mpr hf)
/-- Binary joins of `S`-inaccessible sublocales are `S`-inaccessible. -/
theorem IsInaccessibleSublocale.sup {A B S : Sublocale L} (hA : IsInaccessibleSublocale A S)
    (hB : IsInaccessibleSublocale B S) : IsInaccessibleSublocale (A ⊔ B) S := by
  rw [← sSup_pair]; exact .sSup (by rintro _ (rfl | rfl) <;> assumption)
/-- Arbitrary joins of almost `S`-inaccessible sublocales are almost `S`-inaccessible. -/
theorem IsAlmostInaccessibleSublocale.sSup {𝒰 : Set (Sublocale L)} {S : Sublocale L}
    (h𝒰 : ∀ U ∈ 𝒰, IsAlmostInaccessibleSublocale U S) : IsAlmostInaccessibleSublocale (sSup 𝒰) S :=
  ⟨sSup_le fun U hU ↦ (h𝒰 U hU).1, fun N hN ↦ sSup_le fun U hU ↦ (h𝒰 U hU).2 N hN⟩
/-- Indexed joins of almost `S`-inaccessible sublocales are almost `S`-inaccessible. -/
theorem IsAlmostInaccessibleSublocale.iSup {ι : Sort*} {f : ι → Sublocale L} {S : Sublocale L}
    (hf : ∀ i, IsAlmostInaccessibleSublocale (f i) S) :
    IsAlmostInaccessibleSublocale (⨆ i, f i) S := .sSup (Set.forall_mem_range.mpr hf)
/-- Binary joins of almost `S`-inaccessible sublocales are almost `S`-inaccessible. -/
theorem IsAlmostInaccessibleSublocale.sup {A B S : Sublocale L}
    (hA : IsAlmostInaccessibleSublocale A S) (hB : IsAlmostInaccessibleSublocale B S) :
    IsAlmostInaccessibleSublocale (A ⊔ B) S := by
  rw [← sSup_pair]; exact .sSup (by rintro _ (rfl | rfl) <;> assumption)

end StructuralProperties

/-! ### Intrinsic vs. ambient self-inaccessibility and the point-sublocale equivalence

Viewed as a frame in its own right, every `S : Sublocale L` satisfies
`IsInaccessibleSublocale (⊤ : Sublocale S) ⊤` by `isInaccessibleSublocale_top_self`, whereas
`IsInaccessibleSublocale S S` and `IsAlmostInaccessibleSublocale S S` in `Sublocale L` test
`(⊤ \ S)`-nowhere dense sublocales of `L` and can fail (as witnessed below on `Fin 4`). -/

section SelfInaccessibilityAndPointExample

/-- Viewed intrinsically in `Sublocale S`, `⊤ : Sublocale S` is inaccessible in itself. -/
theorem isInaccessibleSublocale_intrinsic_self {L : Type*} [Order.Frame L] (S : Sublocale L) :
    IsInaccessibleSublocale (⊤ : Sublocale S) ⊤ := isInaccessibleSublocale_top_self
/-- On `Fin 4`, `Sublocale.closedSublocale 2` is not almost inaccessible in itself. -/
theorem not_isAlmostInaccessibleSublocale_self_closedSublocale_two_fin_four :
    ¬ IsAlmostInaccessibleSublocale (Sublocale.closedSublocale (2 : Fin 4))
        (Sublocale.closedSublocale (2 : Fin 4)) := fun h ↦ by
  have hd : IsDenseElementIn
      ((⊤ : Sublocale (Fin 4)) \ Sublocale.closedSublocale (2 : Fin 4)) (1 : Fin 4) := by
    rw [top_sdiff', supplement_closedSublocale, isDenseElementIn_iff,
      Sublocale.mem_openSublocale_iff, Sublocale.toNucleus_openSublocale,
      Nucleus.openNucleus_apply]; decide
  have hsInf :
      sInf ((Sublocale.closedSublocale (2 : Fin 4) : Sublocale (Fin 4)) : Set (Fin 4)) = 2 :=
    le_antisymm (sInf_le (Sublocale.mem_closedSublocale_iff.mpr le_rfl))
      (le_sInf fun _ hz ↦ Sublocale.mem_closedSublocale_iff.mp hz)
  have hle := (isAlmostInaccessibleSublocale_iff_himp_sInf_le
    (isClosedSublocale_closedSublocale (2 : Fin 4)) le_rfl).mp h 1 hd
  rw [hsInf] at hle; revert hle; decide
/-- On `Fin 4`, `Sublocale.closedSublocale 2` is not inaccessible in itself. -/
theorem not_isInaccessibleSublocale_self_closedSublocale_two_fin_four :
    ¬ IsInaccessibleSublocale (Sublocale.closedSublocale (2 : Fin 4))
        (Sublocale.closedSublocale (2 : Fin 4)) :=
  fun h ↦ not_isAlmostInaccessibleSublocale_self_closedSublocale_two_fin_four
    h.isAlmostInaccessibleSublocale

variable {L : Type*} [Order.Frame L] [IsCompletelyRegularFrame L]

private lemma coe_closedSublocale_of_infPrime {p : L} (hp : InfPrime p) :
    ((Sublocale.closedSublocale p : Sublocale L) : Set L) = {⊤, p} := by
  have hcoat : IsCoatom p := infPrime_isCoatom_of_isRegularFrame hp
  ext x; simp only [SetLike.mem_coe, Sublocale.mem_closedSublocale_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun hpx ↦ (eq_or_lt_of_le hpx).elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl (hcoat.2 x h)),
    by rintro (rfl | rfl); exacts [le_top, le_rfl]⟩
private lemma closedSublocale_infPrime_le_iff_mem {p : L} (hp : InfPrime p) {T : Sublocale L} :
    Sublocale.closedSublocale p ≤ T ↔ p ∈ T := by
  change (Sublocale.closedSublocale p : Set L) ⊆ (T : Set L) ↔ p ∈ T
  rw [coe_closedSublocale_of_infPrime hp, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact and_iff_right T.top_mem

/-- In a completely regular frame, a meet-prime point `p : L` is
`(Sublocale.closedSublocale p)`-inaccessible iff `Sublocale.closedSublocale p` is
`(Sublocale.closedSublocale p)`-inaccessible. -/
theorem isInaccessiblePoint_closedSublocale_self_iff {p : L} (hp : InfPrime p) :
    IsInaccessiblePoint p (Sublocale.closedSublocale p) ↔
      IsInaccessibleSublocale (Sublocale.closedSublocale p) (Sublocale.closedSublocale p) := by
  have hp_mem : p ∈ Sublocale.closedSublocale p := Sublocale.mem_closedSublocale_iff.mpr le_rfl
  rw [isInaccessiblePoint_iff_not_le, isInaccessibleSublocale_iff_forall_isClosedSublocaleIn,
    and_iff_right hp, and_iff_right hp_mem, and_iff_right le_rfl]
  refine forall₂_congr fun N _ ↦ forall_congr' fun _ ↦ ?_
  rw [(isComplementedSublocale_closure N).inf_eq_bot_iff_le_hnot,
    closedSublocale_infPrime_le_iff_mem hp, hnot_closure_eq_openSublocale_toNucleus_bot,
    Sublocale.infPrime_mem_openSublocale_iff hp]
/-- In a completely regular frame, a meet-prime point `p : L` is almost
`(Sublocale.closedSublocale p)`-inaccessible iff `Sublocale.closedSublocale p` is almost
`(Sublocale.closedSublocale p)`-inaccessible. -/
theorem isAlmostInaccessiblePoint_closedSublocale_self_iff {p : L} (hp : InfPrime p) :
    IsAlmostInaccessiblePoint p (Sublocale.closedSublocale p) ↔
      IsAlmostInaccessibleSublocale
        (Sublocale.closedSublocale p) (Sublocale.closedSublocale p) := by
  have hp_mem : p ∈ Sublocale.closedSublocale p := Sublocale.mem_closedSublocale_iff.mpr le_rfl
  rw [isAlmostInaccessiblePoint_iff, isAlmostInaccessibleSublocale_iff_forall_isClosedSublocaleIn,
    and_iff_right hp, and_iff_right hp_mem, and_iff_right le_rfl]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
    (closedSublocale_infPrime_le_iff_mem hp).symm

end SelfInaccessibilityAndPointExample

end Papers.arxiv_2403_05508
