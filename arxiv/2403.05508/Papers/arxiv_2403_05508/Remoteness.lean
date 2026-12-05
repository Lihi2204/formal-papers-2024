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

public import Mathlib.Topology.Compactification.StoneCech
public import Papers.arxiv_2403_05508.InaccessibilityMaximality
import PaperLib.Topology.Compactification.Basic

/-!
# Maximal Nowhere Density and Remoteness

Remote sublocales, relative remoteness, remoteness and $^*$-remoteness from a sublocale,
comparison with inaccessibility and almost inaccessibility, Veksler's characterization of remote
points of the Stone--Čech remainder $\beta X \setminus X$, inaccessibility of the Booleanization
$\mathfrak{B}L$, and the connection between $^*$-remoteness and maximal nowhere density under
standard Lean axioms for Mbekezeli Nxumalo, *On maximal nowhere dense sublocales*
(`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».IsRemoteSublocale`,
  `Papers.«arxiv-2403.05508».isRemoteSublocale_iff_le_booleanization`,
  `Papers.«arxiv-2403.05508».IsRemoteIn`,
  `Papers.«arxiv-2403.05508».isRemoteIn_iff_isRemoteSublocale_sublocaleIsoIic`,
  `Papers.«arxiv-2403.05508».isRemoteIn_iff_le_booleanizationIn`,
  `Papers.«arxiv-2403.05508».IsRemoteFrom`,
  `Papers.«arxiv-2403.05508».IsStarRemoteFrom`,
  `Papers.«arxiv-2403.05508».remoteJoinFrom`:
  pointfree remoteness predicates, their equivalence with containment in the Booleanization, and
  the join $\mathrm{Rs}(L \ltimes S)$ of all sublocales remote from `S`.
- `Papers.«arxiv-2403.05508».isRemoteSublocale_top_iff_isBooleanFrame`,
  `Papers.«arxiv-2403.05508».not_isRemoteSublocale_top_and_isInaccessibleSublocale_top_fin_three`:
  Booleanity criterion for self-remoteness of `⊤` contrasted with self-inaccessibility on `Fin 3`.
- `Papers.«arxiv-2403.05508».IsComplementedSublocale.isInaccessible_sdiff_iff_isStarRemoteFrom`,
  `Papers.«arxiv-2403.05508».IsComplementedSublocale.isRemoteSublocale_imp_and_tfae`:
  equivalence between $(⊤ \setminus S)$-inaccessibility and $^*$-remoteness from `S`, and the
  five-property implication chain for complemented `S` and `T ≤ ⊤ \ S`.
- `Papers.«arxiv-2403.05508».IsRemotePoint`,
  `Papers.«arxiv-2403.05508».isRemotePoint_iff_forall_isNowhereDense`,
  `Papers.«arxiv-2403.05508».isRemotePoint_iff_isInaccessiblePointSet`,
  `Papers.«arxiv-2403.05508».isRemotePoint_iff_isInaccessiblePoint_spacePointElement`:
  Veksler's equivalence between remote points of $\beta X \setminus X$ and
  $(\beta X \setminus X)$-inaccessible points (both topologically and in $\mathfrak{O}(\beta X)$).
- `Papers.«arxiv-2403.05508».IsOpenSublocale.isInaccessibleSublocale_inf_remoteJoinFrom`,
  `Papers.«arxiv-2403.05508».inf_remoteJoinFrom_eq_booleanizationIn`,
  `Papers.«arxiv-2403.05508».booleanization_eq_inf_remoteJoinFrom`,
  `Papers.«arxiv-2403.05508».IsOpenSublocale.isInaccessibleSublocale_booleanization`:
  inaccessibility of $S \cap \mathrm{Rs}(L \ltimes S)$ for open `S`, the identity
  $S \cap \mathrm{Rs}(L \ltimes S) = \mathfrak{B}(S)$ (hence $\mathfrak{B}L$ for dense `S`), and
  $S$-inaccessibility of $\mathfrak{B}L$ for open dense `S`.
- `Papers.«arxiv-2403.05508».IsOpenSublocale.isMaximalNowhereDense_sdiff_of_isStarRemoteFrom`,
  `Papers.«arxiv-2403.05508».IsComplementedSublocale.isStarRemoteFrom_of_isRemoteIn_of_hmnd`,
  `Papers.«arxiv-2403.05508».IsOpenSublocale.isStarRemoteFrom_sublocaleIsoIic_of_hmnd`:
  connection between $^*$-remoteness of $S^\#$ from `S` and maximal / homogeneous maximal nowhere
  density of $S^\#$, with `Fin 3` non-vacuity witnesses.

## Source correspondence

- Section 5 (`\label{remotenessandmnd}`, lines 858–929) of `main.tex`
  (`arXiv:2403.05508v1`): definitions (lines 861–867), Observation 5.1 (lines 868–870),
  Proposition 5.2 (`\label{inaccessibilityand remoteness}`, lines 872–874), Proposition 5.3
  (`\label{inaccrem}`, lines 880–901), Example 5.4 (lines 902–904), Proposition 5.5
  (`\label{almostinaccesprop1}`, lines 907–914), and Proposition 5.6
  (`\label{remoteandmaximal}`, lines 917–929).
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Remote sublocales, relative remoteness, and remoteness from `S` -/

section RemoteDefinitions

variable {L : Type*} [Order.Frame L]

private lemma sup_compl_himp_self (a : L) : (a ⊔ aᶜ) ⇨ a = aᶜᶜ := by
  have h1 : (a ⊔ aᶜ) ⇨ a = (a ⇨ a) ⊓ (aᶜ ⇨ a) := by
    refine le_antisymm
      (le_inf (himp_le_himp_right le_sup_left) (himp_le_himp_right le_sup_right)) ?_
    rw [le_himp_iff, inf_sup_left]
    exact sup_le inf_le_right ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
  have h2 : aᶜ ⇨ a = aᶜᶜ :=
    le_antisymm
      (le_compl_iff_disjoint_right.mpr <| disjoint_iff.mpr <| le_bot_iff.mp <|
        (le_inf himp_inf_le inf_le_right).trans_eq inf_compl_eq_bot)
      (himp_bot aᶜ ▸ himp_le_himp_left bot_le)
  rw [h1, himp_self, top_inf_eq, h2]

/-- A sublocale `T : Sublocale L` is remote in `L` if `T ⊓ N = ⊥` for every nowhere dense
sublocale `N : Sublocale L`. -/
def IsRemoteSublocale (T : Sublocale L) : Prop :=
  ∀ N : Sublocale L, IsNowhereDenseSublocale N → T ⊓ N = ⊥

/-- Unfolding equation for `IsRemoteSublocale`. -/
theorem isRemoteSublocale_def (T : Sublocale L) :
    IsRemoteSublocale T = (∀ N : Sublocale L, IsNowhereDenseSublocale N → T ⊓ N = ⊥) := by rfl

/-- Characterization of `IsRemoteSublocale T`. -/
theorem isRemoteSublocale_iff {T : Sublocale L} :
    IsRemoteSublocale T ↔ ∀ N : Sublocale L, IsNowhereDenseSublocale N → T ⊓ N = ⊥ := by rfl

/-- The void sublocale `⊥` is remote in `L`. -/
@[simp] theorem isRemoteSublocale_bot : IsRemoteSublocale (⊥ : Sublocale L) :=
  fun _ _ ↦ bot_inf_eq _

/-- Downward closure of remote sublocales. -/
theorem IsRemoteSublocale.mono {A B : Sublocale L} (hB : IsRemoteSublocale B) (hAB : A ≤ B) :
    IsRemoteSublocale A :=
  fun N hN ↦ le_bot_iff.mp ((inf_le_inf_right N hAB).trans_eq (hB N hN))

/-- A sublocale `T : Sublocale L` is remote in `L` if and only if `T ≤ Sublocale.booleanization`. -/
theorem isRemoteSublocale_iff_le_booleanization {T : Sublocale L} :
    IsRemoteSublocale T ↔ T ≤ Sublocale.booleanization where
  mp hT x hx := by
    have hnd : IsNowhereDenseSublocale (Sublocale.closedSublocale (x ⊔ xᶜ)) :=
      isNowhereDenseSublocale_closedSublocale_iff.mpr (isDenseElement_sup_compl x)
    have hle : T ≤ Sublocale.openSublocale (x ⊔ xᶜ) := by
      have hbot := hT _ hnd
      rwa [(isComplementedSublocale_closedSublocale (x ⊔ xᶜ)).inf_eq_bot_iff_le_hnot,
        supplement_closedSublocale] at hbot
    have hx_open : (x ⊔ xᶜ) ⇨ x = x := Sublocale.mem_openSublocale_iff.mp (hle hx)
    rw [Sublocale.mem_booleanization_iff, ← sup_compl_himp_self x]
    exact hx_open
  mpr hT N hN :=
    le_bot_iff.mp ((inf_le_inf_right N hT).trans_eq
      (inf_comm Sublocale.booleanization N ▸ isNowhereDenseSublocale_iff.mp hN))

/-- `Sublocale.booleanization` is a remote sublocale of `L`. -/
@[simp] theorem isRemoteSublocale_booleanization :
    IsRemoteSublocale (Sublocale.booleanization : Sublocale L) :=
  isRemoteSublocale_iff_le_booleanization.mpr le_rfl

/-- A sublocale `A : Sublocale L` is `S`-remote (`IsRemoteIn A S`) if `A ≤ S` and `A ⊓ N = ⊥`
for every `S`-nowhere dense sublocale `N`. -/
def IsRemoteIn (A S : Sublocale L) : Prop :=
  A ≤ S ∧ ∀ N : Sublocale L, IsNowhereDenseIn N S → A ⊓ N = ⊥

/-- Unfolding equation for `IsRemoteIn`. -/
theorem isRemoteIn_def (A S : Sublocale L) :
    IsRemoteIn A S = (A ≤ S ∧ ∀ N : Sublocale L, IsNowhereDenseIn N S → A ⊓ N = ⊥) := by rfl

/-- Characterization of `IsRemoteIn A S`. -/
theorem isRemoteIn_iff {A S : Sublocale L} :
    IsRemoteIn A S ↔ A ≤ S ∧ ∀ N : Sublocale L, IsNowhereDenseIn N S → A ⊓ N = ⊥ := by rfl

/-- Every `S`-remote sublocale is contained in `S`. -/
theorem IsRemoteIn.le {A S : Sublocale L} (h : IsRemoteIn A S) : A ≤ S := h.1

/-- The void sublocale `⊥` is `S`-remote for every `S : Sublocale L`. -/
@[simp] theorem isRemoteIn_bot (S : Sublocale L) : IsRemoteIn ⊥ S :=
  ⟨bot_le, fun _ _ ↦ bot_inf_eq _⟩

/-- `IsRemoteIn A ⊤` coincides with `IsRemoteSublocale A`. -/
@[simp] theorem isRemoteIn_top_iff {A : Sublocale L} :
    IsRemoteIn A (⊤ : Sublocale L) ↔ IsRemoteSublocale A := by
  rw [isRemoteIn_iff, isRemoteSublocale_iff, and_iff_right le_top]
  exact forall_congr' fun N ↦ by rw [isNowhereDenseIn_top_iff]

/-- Downward closure of `S`-remote sublocales in the first argument. -/
theorem IsRemoteIn.mono_left {A B S : Sublocale L} (hB : IsRemoteIn B S) (hAB : A ≤ B) :
    IsRemoteIn A S :=
  ⟨hAB.trans hB.1, fun N hN ↦ le_bot_iff.mp ((inf_le_inf_right N hAB).trans_eq (hB.2 N hN))⟩

/-- Intrinsic remoteness in `Sublocale S` corresponds to `IsRemoteIn · S` via
`sublocaleIsoIic S`. -/
theorem isRemoteIn_sublocaleIsoIic_iff {S : Sublocale L} {T : Sublocale S} :
    IsRemoteIn (sublocaleIsoIic S T).1 S ↔ IsRemoteSublocale T where
  mp hT N hN := by
    have hN' : IsNowhereDenseIn (sublocaleIsoIic S N).1 S :=
      isNowhereDenseIn_sublocaleIsoIic_iff.mpr hN
    have hbot : (sublocaleIsoIic S (T ⊓ N)).1 = (sublocaleIsoIic S ⊥).1 := by
      rw [sublocaleIsoIic_inf, sublocaleIsoIic_bot]
      exact hT.2 _ hN'
    exact (sublocaleIsoIic S).injective (Subtype.ext hbot)
  mpr hT := by
    refine ⟨(sublocaleIsoIic S T).2, fun N hN ↦ ?_⟩
    let M : Sublocale S := (sublocaleIsoIic S).symm ⟨N, hN.le⟩
    have hM_eq : (sublocaleIsoIic S M).1 = N :=
      congrArg Subtype.val ((sublocaleIsoIic S).apply_symm_apply ⟨N, hN.le⟩)
    have hM_nd : IsNowhereDenseSublocale M :=
      isNowhereDenseIn_sublocaleIsoIic_iff.mp (hM_eq.symm ▸ hN)
    rw [← hM_eq, ← sublocaleIsoIic_inf, hT M hM_nd, sublocaleIsoIic_bot]

/-- For `A ≤ S`, `A` is `S`-remote iff `(sublocaleIsoIic S).symm ⟨A, hA⟩` is a remote sublocale
of `S`. -/
theorem isRemoteIn_iff_isRemoteSublocale_sublocaleIsoIic {A S : Sublocale L} (hA : A ≤ S) :
    IsRemoteIn A S ↔ IsRemoteSublocale ((sublocaleIsoIic S).symm ⟨A, hA⟩) := by
  let T : Sublocale S := (sublocaleIsoIic S).symm ⟨A, hA⟩
  have hEq : (sublocaleIsoIic S T).1 = A :=
    congrArg Subtype.val ((sublocaleIsoIic S).apply_symm_apply ⟨A, hA⟩)
  change IsRemoteIn A S ↔ IsRemoteSublocale T
  rw [← hEq]
  exact isRemoteIn_sublocaleIsoIic_iff

/-- A sublocale `A : Sublocale L` is `S`-remote iff `A ≤ booleanizationIn S`. -/
theorem isRemoteIn_iff_le_booleanizationIn {A S : Sublocale L} :
    IsRemoteIn A S ↔ A ≤ booleanizationIn S where
  mp hA := by
    have hT : IsRemoteSublocale ((sublocaleIsoIic S).symm ⟨A, hA.1⟩) :=
      (isRemoteIn_iff_isRemoteSublocale_sublocaleIsoIic hA.1).mp hA
    have hle := (sublocaleIsoIic S).monotone (isRemoteSublocale_iff_le_booleanization.mp hT)
    rw [(sublocaleIsoIic S).apply_symm_apply, sublocaleIsoIic_booleanization] at hle
    exact hle
  mpr hA :=
    ⟨hA.trans (booleanizationIn_le S), fun N hN ↦
      le_bot_iff.mp ((inf_le_inf_right N hA).trans_eq
        (inf_comm (booleanizationIn S) N ▸ (isNowhereDenseIn_iff.mp hN).2))⟩

/-- A sublocale `T : Sublocale L` is remote from `S` if `T ⊓ N.closure = ⊥` for every `S`-nowhere
dense sublocale `N`. -/
def IsRemoteFrom (T S : Sublocale L) : Prop :=
  ∀ N : Sublocale L, IsNowhereDenseIn N S → T ⊓ N.closure = ⊥

/-- Unfolding equation for `IsRemoteFrom`. -/
theorem isRemoteFrom_def (T S : Sublocale L) :
    IsRemoteFrom T S = (∀ N : Sublocale L, IsNowhereDenseIn N S → T ⊓ N.closure = ⊥) := by rfl

/-- Characterization of `IsRemoteFrom T S`. -/
theorem isRemoteFrom_iff {T S : Sublocale L} :
    IsRemoteFrom T S ↔ ∀ N : Sublocale L, IsNowhereDenseIn N S → T ⊓ N.closure = ⊥ := by rfl

/-- The void sublocale `⊥` is remote from every sublocale `S`. -/
@[simp] theorem isRemoteFrom_bot (S : Sublocale L) : IsRemoteFrom ⊥ S :=
  fun _ _ ↦ bot_inf_eq _

/-- Downward closure of remoteness from `S` in the first argument. -/
theorem IsRemoteFrom.mono_left {A B S : Sublocale L} (hB : IsRemoteFrom B S) (hAB : A ≤ B) :
    IsRemoteFrom A S :=
  fun N hN ↦ le_bot_iff.mp ((inf_le_inf_right N.closure hAB).trans_eq (hB N hN))

/-- Arbitrary joins of sublocales remote from `S` are remote from `S`. -/
theorem IsRemoteFrom.sSup {𝒰 : Set (Sublocale L)} {S : Sublocale L}
    (h𝒰 : ∀ A ∈ 𝒰, IsRemoteFrom A S) : IsRemoteFrom (sSup 𝒰) S := by
  intro N hN
  rw [inf_comm, isLinearSublocale_iff.mp (isComplementedSublocale_closure N).isLinearSublocale 𝒰]
  exact le_bot_iff.mp (iSup₂_le fun A hA ↦ (inf_comm N.closure A).trans_le ((h𝒰 A hA N hN).le))

/-- Indexed joins of sublocales remote from `S` are remote from `S`. -/
theorem IsRemoteFrom.iSup {ι : Sort*} {f : ι → Sublocale L} {S : Sublocale L}
    (hf : ∀ i, IsRemoteFrom (f i) S) : IsRemoteFrom (⨆ i, f i) S :=
  .sSup (Set.forall_mem_range.mpr hf)

/-- Binary joins of sublocales remote from `S` are remote from `S`. -/
theorem IsRemoteFrom.sup {A B S : Sublocale L} (hA : IsRemoteFrom A S) (hB : IsRemoteFrom B S) :
    IsRemoteFrom (A ⊔ B) S := by
  rw [← sSup_pair]
  exact .sSup (by rintro _ (rfl | rfl) <;> assumption)

/-- Every remote sublocale of `L` is remote from every sublocale `S : Sublocale L`. -/
theorem IsRemoteSublocale.isRemoteFrom {T S : Sublocale L} (hT : IsRemoteSublocale T) :
    IsRemoteFrom T S :=
  fun N hN ↦ hT N.closure (isNowhereDenseSublocale_closure_iff.mpr hN.isNowhereDenseSublocale)

/-- The internal Booleanization `booleanizationIn S` is remote from `S`. -/
theorem isRemoteFrom_booleanizationIn (S : Sublocale L) :
    IsRemoteFrom (booleanizationIn S) S := by
  intro N hN
  have hcl : IsNowhereDenseIn (closureIn S N) S := hN.closureIn
  calc booleanizationIn S ⊓ N.closure
    _ = (booleanizationIn S ⊓ S) ⊓ N.closure := by rw [inf_eq_left.mpr (booleanizationIn_le S)]
    _ = booleanizationIn S ⊓ closureIn S N := by rw [inf_assoc, closureIn_def]
    _ = closureIn S N ⊓ booleanizationIn S := inf_comm _ _
    _ = ⊥ := (isNowhereDenseIn_iff.mp hcl).2

/-- `Sublocale.booleanization` is remote from every sublocale `S : Sublocale L`. -/
theorem isRemoteFrom_booleanization (S : Sublocale L) :
    IsRemoteFrom (Sublocale.booleanization : Sublocale L) S :=
  isRemoteSublocale_booleanization.isRemoteFrom

/-- A sublocale `T : Sublocale L` is $^*$-remote from `S` if `T` is remote from `S` and
`T ≤ ⊤ \ S`. -/
def IsStarRemoteFrom (T S : Sublocale L) : Prop :=
  IsRemoteFrom T S ∧ T ≤ (⊤ : Sublocale L) \ S

/-- Unfolding equation for `IsStarRemoteFrom`. -/
theorem isStarRemoteFrom_def (T S : Sublocale L) :
    IsStarRemoteFrom T S = (IsRemoteFrom T S ∧ T ≤ (⊤ : Sublocale L) \ S) := by rfl

/-- Characterization of `IsStarRemoteFrom T S`. -/
theorem isStarRemoteFrom_iff {T S : Sublocale L} :
    IsStarRemoteFrom T S ↔ IsRemoteFrom T S ∧ T ≤ (⊤ : Sublocale L) \ S := by rfl

/-- Any sublocale $^*$-remote from `S` is remote from `S`. -/
theorem IsStarRemoteFrom.isRemoteFrom {T S : Sublocale L} (h : IsStarRemoteFrom T S) :
    IsRemoteFrom T S := h.1

/-- Any sublocale $^*$-remote from `S` lies below `⊤ \ S`. -/
theorem IsStarRemoteFrom.le_sdiff {T S : Sublocale L} (h : IsStarRemoteFrom T S) :
    T ≤ (⊤ : Sublocale L) \ S := h.2

/-- The void sublocale `⊥` is $^*$-remote from every sublocale `S`. -/
@[simp] theorem isStarRemoteFrom_bot (S : Sublocale L) : IsStarRemoteFrom ⊥ S :=
  ⟨isRemoteFrom_bot S, bot_le⟩

/-- Downward closure of $^*$-remoteness from `S` in the first argument. -/
theorem IsStarRemoteFrom.mono_left {A B S : Sublocale L} (hB : IsStarRemoteFrom B S)
    (hAB : A ≤ B) : IsStarRemoteFrom A S :=
  ⟨hB.1.mono_left hAB, hAB.trans hB.2⟩

/-- For `T ≤ ⊤ \ S`, `T` is remote from `S` iff `T` is $^*$-remote from `S`. -/
theorem isRemoteFrom_iff_isStarRemoteFrom {T S : Sublocale L}
    (hT : T ≤ (⊤ : Sublocale L) \ S) :
    IsRemoteFrom T S ↔ IsStarRemoteFrom T S :=
  ⟨fun h ↦ ⟨h, hT⟩, fun h ↦ h.1⟩

/-- The join $\mathrm{Rs}(L \ltimes S)$ of all sublocales of `L` remote from `S`. -/
def remoteJoinFrom (S : Sublocale L) : Sublocale L :=
  sSup {A : Sublocale L | IsRemoteFrom A S}

/-- Unfolding equation for `remoteJoinFrom`. -/
theorem remoteJoinFrom_def (S : Sublocale L) :
    remoteJoinFrom S = sSup {A : Sublocale L | IsRemoteFrom A S} := by rfl

/-- Every sublocale remote from `S` lies below `remoteJoinFrom S`. -/
theorem le_remoteJoinFrom {A S : Sublocale L} (hA : IsRemoteFrom A S) :
    A ≤ remoteJoinFrom S :=
  le_sSup hA

/-- `remoteJoinFrom S` is itself remote from `S`. -/
theorem isRemoteFrom_remoteJoinFrom (S : Sublocale L) :
    IsRemoteFrom (remoteJoinFrom S) S :=
  IsRemoteFrom.sSup fun _ hA ↦ hA

end RemoteDefinitions

/-! ### Self-remoteness vs. self-inaccessibility and complemented sublocale chains -/

section RemotenessAndInaccessibility

variable {L : Type*} [Order.Frame L]

/-- A frame `L` is Boolean if and only if `⊤ : Sublocale L` is remote in `L`. -/
theorem isRemoteSublocale_top_iff_isBooleanFrame :
    IsRemoteSublocale (⊤ : Sublocale L) ↔ IsBooleanFrame L := by
  rw [isRemoteSublocale_iff_le_booleanization, top_le_iff,
    isBooleanFrame_iff_booleanization_eq_top]

/-- On the three-element chain `Fin 3`, `⊤` is not remote in `Fin 3` while `⊤` is `⊤`-inaccessible,
separating remoteness from inaccessibility. -/
theorem not_isRemoteSublocale_top_and_isInaccessibleSublocale_top_fin_three :
    ¬ IsRemoteSublocale (⊤ : Sublocale (Fin 3)) ∧
      IsInaccessibleSublocale (⊤ : Sublocale (Fin 3)) ⊤ := by
  exact ⟨fun h ↦ not_isBooleanFrame_fin_three (isRemoteSublocale_top_iff_isBooleanFrame.mp h),
    isInaccessibleSublocale_top_self⟩

/-- For a complemented sublocale `S` of `L`, a sublocale `T` is `(⊤ \ S)`-inaccessible if and only
if `T` is $^*$-remote from `S`. -/
theorem IsComplementedSublocale.isInaccessible_sdiff_iff_isStarRemoteFrom
    {S T : Sublocale L} (hS : IsComplementedSublocale S) :
    IsInaccessibleSublocale T ((⊤ : Sublocale L) \ S) ↔ IsStarRemoteFrom T S := by
  have hsdiff : (⊤ : Sublocale L) \ ((⊤ : Sublocale L) \ S) = S := by
    rw [top_sdiff', top_sdiff', hS.hnot_hnot_eq]
  rw [isInaccessibleSublocale_iff, isStarRemoteFrom_iff, isRemoteFrom_iff, hsdiff, and_comm]

/-- For a complemented sublocale `S` of `L` and `T ≤ ⊤ \ S`, the chain of implications
`IsRemoteSublocale T → IsRemoteFrom T S ↔ IsStarRemoteFrom T S ↔`
`IsInaccessibleSublocale T (⊤ \ S) → IsAlmostInaccessibleSublocale T (⊤ \ S)` holds. -/
theorem IsComplementedSublocale.isRemoteSublocale_imp_and_tfae {S T : Sublocale L}
    (hS : IsComplementedSublocale S) (hT : T ≤ (⊤ : Sublocale L) \ S) :
    (IsRemoteSublocale T → IsRemoteFrom T S) ∧
      [IsRemoteFrom T S,
        IsStarRemoteFrom T S,
        IsInaccessibleSublocale T ((⊤ : Sublocale L) \ S)].TFAE ∧
      (IsInaccessibleSublocale T ((⊤ : Sublocale L) \ S) →
        IsAlmostInaccessibleSublocale T ((⊤ : Sublocale L) \ S)) := by
  refine ⟨IsRemoteSublocale.isRemoteFrom, ?_,
    IsInaccessibleSublocale.isAlmostInaccessibleSublocale⟩
  tfae_have 1 ↔ 2 := isRemoteFrom_iff_isStarRemoteFrom hT
  tfae_have 2 ↔ 3 := hS.isInaccessible_sdiff_iff_isStarRemoteFrom.symm
  tfae_finish

end RemotenessAndInaccessibility

/-! ### Remote points of the Stone--Čech remainder $\beta X \setminus X$ -/

section StoneCechRemotePoints

variable {X : Type*} [TopologicalSpace X]

/-- A point `p : StoneCech X` is a remote point of `X` if `p` lies in the Stone--Čech remainder
`(Set.range stoneCechUnit)ᶜ` and `p ∉ closure (stoneCechUnit '' F)` for every closed nowhere dense
subset `F : Set X`. -/
def IsRemotePoint (p : StoneCech X) : Prop :=
  p ∈ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ ∧
    ∀ F : Set X, IsClosed F → IsNowhereDense F → p ∉ closure (stoneCechUnit '' F)

/-- Unfolding equation for `IsRemotePoint`. -/
theorem isRemotePoint_def (p : StoneCech X) :
    IsRemotePoint p =
      (p ∈ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ ∧
        ∀ F : Set X, IsClosed F → IsNowhereDense F → p ∉ closure (stoneCechUnit '' F)) := by rfl

/-- Characterization of `IsRemotePoint p`. -/
theorem isRemotePoint_iff {p : StoneCech X} :
    IsRemotePoint p ↔
      p ∈ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ ∧
        ∀ F : Set X, IsClosed F → IsNowhereDense F → p ∉ closure (stoneCechUnit '' F) := by rfl

/-- Every remote point of `X` lies in the Stone--Čech remainder `(Set.range stoneCechUnit)ᶜ`. -/
theorem IsRemotePoint.mem_remainder {p : StoneCech X} (hp : IsRemotePoint p) :
    p ∈ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ := hp.1

/-- Testing arbitrary nowhere dense subsets of `X` is equivalent to testing closed nowhere dense
subsets in the definition of `IsRemotePoint`. -/
theorem isRemotePoint_iff_forall_isNowhereDense {p : StoneCech X} :
    IsRemotePoint p ↔
      p ∈ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ ∧
        ∀ N : Set X, IsNowhereDense N → p ∉ closure (stoneCechUnit '' N) where
  mp hp := ⟨hp.1, fun N hN hmem ↦
    hp.2 (closure N) isClosed_closure (by
      change interior (closure (closure N)) = ∅
      rw [closure_closure]; exact hN)
      (closure_mono (Set.image_mono subset_closure) hmem)⟩
  mpr hp := ⟨hp.1, fun F _ hF ↦ hp.2 F hF⟩

/-- For a Tychonoff space `X`, a point `p : StoneCech X` is remote if and only if it is
`(Set.range stoneCechUnit)ᶜ`-inaccessible in `StoneCech X`. -/
theorem isRemotePoint_iff_isInaccessiblePointSet [T35Space X] {p : StoneCech X} :
    IsRemotePoint p ↔
      IsInaccessiblePointSet p (Set.range (stoneCechUnit : X → StoneCech X))ᶜ := by
  let e : X → StoneCech X := stoneCechUnit
  have he : IsDenseEmbedding e :=
    TopologicalSpace.isHausdorffCompactification_stoneCechUnit.isDenseEmbedding
  let φ : X ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  have hval_comp : (Subtype.val : Set.range e → StoneCech X) ∘ φ = e :=
    funext fun x ↦ he.isEmbedding.toHomeomorph_apply_coe x
  rw [isRemotePoint_iff, isInaccessiblePointSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hrem M hM ↦ ?_, fun hinac F hF_cl hF_nd ↦ ?_⟩
  · rw [compl_compl] at hM
    obtain ⟨hM_sub, hM_cl, hM_nd⟩ := isClosedNowhereDenseSetIn_iff.mp hM
    let S : Set (Set.range e) := (Subtype.val : Set.range e → StoneCech X) ⁻¹' M
    let F : Set X := φ ⁻¹' S
    have hF_cl : IsClosed F := hM_cl.preimage φ.continuous
    have hF_nd : IsNowhereDense F := by
      change interior (closure (φ ⁻¹' S)) = ∅
      rw [← φ.preimage_closure, ← φ.preimage_interior, hM_nd, Set.preimage_empty]
    have himg : e '' F = M := by
      have hF_eq : F = e ⁻¹' M := by
        rw [← hval_comp, Set.preimage_comp]
      rw [hF_eq, Set.image_preimage_eq_iff.mpr hM_sub]
    exact himg ▸ hrem F hF_cl hF_nd
  · refine hinac (e '' F) ?_
    rw [compl_compl, isClosedNowhereDenseSetIn_iff]
    have hpre : (Subtype.val : Set.range e → StoneCech X) ⁻¹' (e '' F) = φ '' F := by
      ext ⟨y, x, rfl⟩
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨x', hx'F, hx'eq⟩
        exact ⟨x', hx'F, Subtype.ext ((he.isEmbedding.toHomeomorph_apply_coe x').trans hx'eq)⟩
      · rintro ⟨x', hx'F, hx'eq⟩
        exact ⟨x', hx'F, (he.isEmbedding.toHomeomorph_apply_coe x').symm.trans
          (congrArg Subtype.val hx'eq)⟩
    refine ⟨Set.image_subset_range e F, ?_, ?_⟩
    · rw [hpre]; exact φ.isClosed_image.mpr hF_cl
    · rw [hpre]
      change interior (closure (φ '' F)) = ∅
      rw [← φ.image_closure, ← φ.image_interior, hF_nd, Set.image_empty]

/-- Localic reformulation of Veksler's characterization: for a Tychonoff space `X`, a point
`p : StoneCech X` is remote if and only if `spacePointElement p` is an
`(inducedSublocale (Set.range stoneCechUnit)ᶜ)`-inaccessible point in
`Sublocale (TopologicalSpace.Opens (StoneCech X))`. -/
theorem isRemotePoint_iff_isInaccessiblePoint_spacePointElement [T35Space X] {p : StoneCech X} :
    IsRemotePoint p ↔
      IsInaccessiblePoint (spacePointElement p)
        (inducedSublocale (Set.range (stoneCechUnit : X → StoneCech X))ᶜ) :=
  isRemotePoint_iff_isInaccessiblePointSet.trans isInaccessiblePointSet_iff_spacePointElement

end StoneCechRemotePoints

/-! ### Inaccessibility of `S ⊓ remoteJoinFrom S` and of `Sublocale.booleanization` -/

section BooleanizationInaccessibility

variable {L : Type*} [Order.Frame L]

/-- For every open sublocale `S : Sublocale L`, the meet `S ⊓ remoteJoinFrom S` is
`S`-inaccessible. -/
theorem IsOpenSublocale.isInaccessibleSublocale_inf_remoteJoinFrom {S : Sublocale L}
    (hS : IsOpenSublocale S) :
    IsInaccessibleSublocale (S ⊓ remoteJoinFrom S) S :=
  hS.isInaccessibleSublocale_self.mono_left inf_le_left

/-- For every sublocale `S : Sublocale L`, `S ⊓ remoteJoinFrom S` equals the internal
Booleanization `booleanizationIn S`. -/
theorem inf_remoteJoinFrom_eq_booleanizationIn (S : Sublocale L) :
    S ⊓ remoteJoinFrom S = booleanizationIn S := by
  refine le_antisymm ?_
    (le_inf (booleanizationIn_le S) (le_remoteJoinFrom (isRemoteFrom_booleanizationIn S)))
  refine isRemoteIn_iff_le_booleanizationIn.mp ⟨inf_le_left, fun N hN ↦ ?_⟩
  exact le_bot_iff.mp <|
    (inf_le_inf inf_le_right N.le_closure).trans_eq (isRemoteFrom_remoteJoinFrom S N hN)

/-- For every dense sublocale `S : Sublocale L`, `Sublocale.booleanization = S ⊓ remoteJoinFrom S`.
-/
theorem booleanization_eq_inf_remoteJoinFrom {S : Sublocale L} (hS : S.IsDense) :
    (Sublocale.booleanization : Sublocale L) = S ⊓ remoteJoinFrom S := by
  rw [inf_remoteJoinFrom_eq_booleanizationIn, booleanizationIn_eq_of_isDense hS]

/-- For every open dense sublocale `S : Sublocale L`, `Sublocale.booleanization` is
`S`-inaccessible. -/
theorem IsOpenSublocale.isInaccessibleSublocale_booleanization {S : Sublocale L}
    (hS_open : IsOpenSublocale S) (hS_dense : S.IsDense) :
    IsInaccessibleSublocale (Sublocale.booleanization : Sublocale L) S := by
  rw [booleanization_eq_inf_remoteJoinFrom hS_dense]
  exact hS_open.isInaccessibleSublocale_inf_remoteJoinFrom

end BooleanizationInaccessibility

/-! ### Remoteness and maximal nowhere density -/

section RemotenessAndMaximality

variable {L : Type*} [Order.Frame L]

/-- If `S ≠ ⊤` is an open dense sublocale of `L` and `⊤ \ S` is $^*$-remote from `S`, then
`⊤ \ S` is maximal nowhere dense in `L`. -/
theorem IsOpenSublocale.isMaximalNowhereDense_sdiff_of_isStarRemoteFrom {S : Sublocale L}
    (hS_ne : S ≠ ⊤) (hS_open : IsOpenSublocale S) (hS_dense : S.IsDense)
    (hrem : IsStarRemoteFrom ((⊤ : Sublocale L) \ S) S) :
    IsMaximalNowhereDense ((⊤ : Sublocale L) \ S) := by
  have hS_comp : IsComplementedSublocale S := hS_open.isComplementedSublocale
  have hsdiff_ne : (⊤ : Sublocale L) \ S ≠ ⊥ := fun hbot ↦ hS_ne <| by
    have hsup : S ⊔ (⊤ : Sublocale L) \ S = ⊤ := by rw [top_sdiff']; exact sup_hnot_self S
    rwa [hbot, sup_bot_eq] at hsup
  have hsdiff_nd : IsNowhereDenseSublocale ((⊤ : Sublocale L) \ S) := by
    obtain ⟨a, rfl⟩ := isOpenSublocale_iff.mp hS_open
    rw [top_sdiff', supplement_openSublocale, isNowhereDenseSublocale_closedSublocale_iff]
    exact isDenseElement_iff_openSublocale_isDense.mpr hS_dense
  have hainac : IsAlmostInaccessibleSublocale ((⊤ : Sublocale L) \ S) ((⊤ : Sublocale L) \ S) :=
    (hS_comp.isInaccessible_sdiff_iff_isStarRemoteFrom.mpr hrem
      ).isAlmostInaccessibleSublocale
  exact hainac.isMaximalNowhereDense_of_self hsdiff_ne hsdiff_nd

/-- If `S` is a complemented sublocale of `L` whose supplement `⊤ \ S` is homogeneous maximal
nowhere dense, then every `(⊤ \ S)`-remote sublocale `A` is $^*$-remote from `S`. -/
theorem IsComplementedSublocale.isStarRemoteFrom_of_isRemoteIn_of_hmnd {S A : Sublocale L}
    (hS : IsComplementedSublocale S) (hF : IsHomogeneousMaximalNowhereDense ((⊤ : Sublocale L) \ S))
    (hA : IsRemoteIn A ((⊤ : Sublocale L) \ S)) :
    IsStarRemoteFrom A S := by
  set F : Sublocale L := (⊤ : Sublocale L) \ S
  refine ⟨fun N hN ↦ ?_, hA.le⟩
  have hsdiff_F : (⊤ : Sublocale L) \ F = S := by
    dsimp only [F]
    rw [top_sdiff', top_sdiff', hS.hnot_hnot_eq]
  have hN_in : IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) := hsdiff_F.symm ▸ hN
  have hF_ainac : IsAlmostInaccessibleSublocale F F :=
    isAlmostInaccessibleSublocale_of_le_hmnd hF le_rfl
  have hint_bot : interiorIn F (F ⊓ N.closure) = ⊥ := by
    have hbot := (isAlmostInaccessibleSublocale_iff_inf_interiorIn_eq_bot
      hF.isClosedSublocale.isComplementedSublocale le_rfl).mp hF_ainac N hN_in
    rwa [inf_eq_right.mpr (interiorIn_le_left F (F ⊓ N.closure))] at hbot
  have hcl_eq : closureIn F (F ⊓ N.closure) = F ⊓ N.closure := by
    rw [closureIn_def]
    exact le_antisymm
      (inf_le_inf_left F ((Sublocale.closure_mono inf_le_right).trans_eq N.closure_idem))
      (le_inf inf_le_left (Sublocale.le_closure _))
  have hFN_nd : IsNowhereDenseIn (F ⊓ N.closure) F :=
    isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot.mpr ⟨inf_le_left, hcl_eq.symm ▸ hint_bot⟩
  have hbot : A ⊓ (F ⊓ N.closure) = ⊥ := hA.2 (F ⊓ N.closure) hFN_nd
  rwa [← inf_assoc, inf_eq_left.mpr hA.le] at hbot

/-- Intrinsic `Sublocale (⊤ \ S)` form of
`IsComplementedSublocale.isStarRemoteFrom_of_isRemoteIn_of_hmnd` for open `S`: if `⊤ \ S` is
homogeneous maximal nowhere dense, then every remote sublocale `T` of `⊤ \ S` embeds as a
sublocale $^*$-remote from `S`. -/
theorem IsOpenSublocale.isStarRemoteFrom_sublocaleIsoIic_of_hmnd {S : Sublocale L}
    (hS_open : IsOpenSublocale S) (hF : IsHomogeneousMaximalNowhereDense ((⊤ : Sublocale L) \ S))
    {T : Sublocale (((⊤ : Sublocale L) \ S : Sublocale L))} (hT : IsRemoteSublocale T) :
    IsStarRemoteFrom (sublocaleIsoIic ((⊤ : Sublocale L) \ S) T).1 S :=
  hS_open.isComplementedSublocale.isStarRemoteFrom_of_isRemoteIn_of_hmnd hF
    (isRemoteIn_sublocaleIsoIic_iff.mpr hT)

end RemotenessAndMaximality

/-! ### Non-vacuity witnesses on `Fin 3` -/

section FinThreeWitnesses

/-- On `Fin 3`, the open dense sublocale `S = Sublocale.openSublocale 1` satisfies `S ≠ ⊤`,
`IsStarRemoteFrom (⊤ \ S) S`, `IsMaximalNowhereDense (⊤ \ S)`,
`IsHomogeneousMaximalNowhereDense (⊤ \ S)`, and
`IsInaccessibleSublocale Sublocale.booleanization S`. -/
theorem openSublocale_one_fin_three_witness :
    let S : Sublocale (Fin 3) := Sublocale.openSublocale (1 : Fin 3)
    S ≠ ⊤ ∧ IsOpenSublocale S ∧ S.IsDense ∧
      IsStarRemoteFrom ((⊤ : Sublocale (Fin 3)) \ S) S ∧
      IsMaximalNowhereDense ((⊤ : Sublocale (Fin 3)) \ S) ∧
      IsHomogeneousMaximalNowhereDense ((⊤ : Sublocale (Fin 3)) \ S) ∧
      IsInaccessibleSublocale (Sublocale.booleanization : Sublocale (Fin 3)) S := by
  let S : Sublocale (Fin 3) := Sublocale.openSublocale (1 : Fin 3)
  have hS_ne : S ≠ ⊤ := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ S := h ▸ Sublocale.mem_top (1 : Fin 3)
    have heq : (1 : Fin 3) ⇨ 1 = 1 := Sublocale.mem_openSublocale_iff.mp h1
    revert heq; decide
  have hS_open : IsOpenSublocale S := isOpenSublocale_openSublocale (1 : Fin 3)
  have h1_dense : IsDenseElement (1 : Fin 3) := by rw [isDenseElement_iff]; decide
  have hS_dense : S.IsDense := isDenseElement_iff_openSublocale_isDense.mp h1_dense
  have hsdiff_eq : (⊤ : Sublocale (Fin 3)) \ S = Sublocale.closedSublocale (1 : Fin 3) := by
    rw [top_sdiff', supplement_openSublocale]
  have hS_eq_bool : S = Sublocale.booleanization := by
    ext x
    simp only [S, Sublocale.mem_openSublocale_iff, Sublocale.mem_booleanization_iff]
    revert x; decide
  have hrem : IsStarRemoteFrom ((⊤ : Sublocale (Fin 3)) \ S) S := by
    refine ⟨fun N hN ↦ ?_, le_rfl⟩
    have hN_bot : N = ⊥ := by
      have hnd := (isNowhereDenseIn_of_isDense_iff hS_dense).mp hN
      have hinf : N ⊓ S = ⊥ := hS_eq_bool ▸ isNowhereDenseSublocale_iff.mp hnd.2
      rwa [inf_eq_left.mpr hnd.1] at hinf
    rw [hN_bot, isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot, inf_bot_eq]
  have hmnd : IsMaximalNowhereDense ((⊤ : Sublocale (Fin 3)) \ S) :=
    hS_open.isMaximalNowhereDense_sdiff_of_isStarRemoteFrom hS_ne hS_dense hrem
  have hhmnd : IsHomogeneousMaximalNowhereDense ((⊤ : Sublocale (Fin 3)) \ S) :=
    hsdiff_eq ▸ isHomogeneousMaximalNowhereDense_closedSublocale_one_fin_three
  have hinac : IsInaccessibleSublocale (Sublocale.booleanization : Sublocale (Fin 3)) S :=
    hS_open.isInaccessibleSublocale_booleanization hS_dense
  exact ⟨hS_ne, hS_open, hS_dense, hrem, hmnd, hhmnd, hinac⟩

end FinThreeWitnesses

end Papers.arxiv_2403_05508
