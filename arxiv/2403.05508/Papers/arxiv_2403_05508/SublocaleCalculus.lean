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

public import PaperLib.Order.Frame.ExtremallyDisconnected
public import PaperLib.Order.Frame.Nucleus

/-!
# Pointfree Sublocale Topology and Frame Predicates

Foundational frame element predicates, Boolean and strongly submaximal frames, coframe supplements,
complemented and linear sublocales, and localic open, closed, clopen, interior, boundary, and
regular-closed operations under standard Lean axioms for Mbekezeli Nxumalo, *On maximal nowhere
dense sublocales* (`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».IsDenseElement`, `Papers.«arxiv-2403.05508».IsDenseElementIn`,
  `Papers.«arxiv-2403.05508».IsComplementedElement`, `Papers.«arxiv-2403.05508».IsBooleanFrame`,
  `Papers.«arxiv-2403.05508».IsStronglySubmaximal`: dense and complemented frame elements, relative
  dense elements in a sublocale, Boolean frames, and strongly submaximal frames.
- `Papers.«arxiv-2403.05508».supplement_openSublocale`,
  `Papers.«arxiv-2403.05508».supplement_closedSublocale`,
  `Papers.«arxiv-2403.05508».IsComplementedSublocale`,
  `Papers.«arxiv-2403.05508».IsLinearSublocale`, `Papers.«arxiv-2403.05508».IsOpenSublocale`,
  `Papers.«arxiv-2403.05508».IsClosedSublocale`, `Papers.«arxiv-2403.05508».IsClopenSublocale`,
  `Papers.«arxiv-2403.05508».hnot_closure_eq_openSublocale_toNucleus_bot`,
  `Papers.«arxiv-2403.05508».sublocaleInterior`, `Papers.«arxiv-2403.05508».sublocaleBoundary`,
  `Papers.«arxiv-2403.05508».IsRegularClosedSublocale`: coframe supplements, complemented and
  linear sublocales, open/closed/clopen predicates, localic interior and boundary formulas, and
  regular-closed sublocales.

## Source correspondence

- Section 1 (`Preliminaries`, Subsections 1.1–1.2) and boundary/interior formulas in Sections 2 and
  4 of `main.tex` (`arXiv:2403.05508v1`).
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Frame and element predicates -/

section ElementPredicates

variable {L : Type*} [Order.Frame L]

/-- An element `a` of a frame `L` is dense if its pseudocomplement satisfies `aᶜ = ⊥`. -/
def IsDenseElement (a : L) : Prop := aᶜ = ⊥
/-- Unfolding equation for `IsDenseElement`. -/
theorem isDenseElement_def (a : L) : IsDenseElement a = (aᶜ = ⊥) := by rfl
theorem isDenseElement_iff {a : L} : IsDenseElement a ↔ aᶜ = ⊥ := by rfl
theorem isDenseElement_iff_himp_bot {a : L} : IsDenseElement a ↔ a ⇨ ⊥ = ⊥ := by
  rw [isDenseElement_iff, himp_bot]
theorem isDenseElement_iff_compl_compl_eq_top {a : L} : IsDenseElement a ↔ aᶜᶜ = ⊤ where
  mp h := by rw [h, compl_bot]
  mpr h := by rw [isDenseElement_iff, ← compl_top, ← h, compl_compl_compl]
theorem isDenseElement_iff_forall_inf_eq_bot {a : L} :
    IsDenseElement a ↔ ∀ x : L, a ⊓ x = ⊥ → x = ⊥ where
  mp ha _ hx := le_bot_iff.mp <| (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hx)).trans_eq ha
  mpr h := h aᶜ inf_compl_eq_bot
@[simp] theorem isDenseElement_top : IsDenseElement (⊤ : L) := compl_top
/-- Upward closure of dense elements in a frame. -/
theorem IsDenseElement.mono {a b : L} (ha : IsDenseElement a) (hab : a ≤ b) : IsDenseElement b :=
  le_bot_iff.mp ((compl_anti hab).trans_eq ha)
/-- The binary meet of two dense elements in a frame is dense. -/
theorem IsDenseElement.inf {a b : L} (ha : IsDenseElement a) (hb : IsDenseElement b) :
    IsDenseElement (a ⊓ b) := by
  rw [isDenseElement_iff_compl_compl_eq_top, compl_compl_inf_distrib,
    isDenseElement_iff_compl_compl_eq_top.mp ha, isDenseElement_iff_compl_compl_eq_top.mp hb,
    top_inf_eq]
/-- If `b : L` is dense, then `a ⇨ b` is dense for every `a : L`. -/
theorem IsDenseElement.himp_right {a b : L} (hb : IsDenseElement b) : IsDenseElement (a ⇨ b) :=
  hb.mono le_himp
/-- For every element `a : L`, `a ⊔ aᶜ` is dense. -/
theorem isDenseElement_sup_compl (a : L) : IsDenseElement (a ⊔ aᶜ) := by
  rw [isDenseElement_iff, compl_sup, inf_compl_eq_bot]
theorem isDenseElement_iff_openSublocale_isDense {a : L} :
    IsDenseElement a ↔ (Sublocale.openSublocale a).IsDense :=
  Sublocale.isDense_openSublocale_iff.symm

/-- An element `a : L` is dense in `S : Sublocale L` if `a ∈ S` and
`a ⇨ S.toNucleus ⊥ = S.toNucleus ⊥`. -/
def IsDenseElementIn (S : Sublocale L) (a : L) : Prop :=
  a ∈ S ∧ a ⇨ S.toNucleus ⊥ = S.toNucleus ⊥
/-- Unfolding equation for `IsDenseElementIn`. -/
theorem isDenseElementIn_def (S : Sublocale L) (a : L) :
    IsDenseElementIn S a = (a ∈ S ∧ a ⇨ S.toNucleus ⊥ = S.toNucleus ⊥) := by rfl
theorem isDenseElementIn_iff {S : Sublocale L} {a : L} :
    IsDenseElementIn S a ↔ a ∈ S ∧ a ⇨ S.toNucleus ⊥ = S.toNucleus ⊥ := by rfl
theorem isDenseElementIn_iff_compl_eq_bot {S : Sublocale L} {a : L} (ha : a ∈ S) :
    IsDenseElementIn S a ↔ (⟨a, ha⟩ : S)ᶜ = ⊥ where
  mp h := Subtype.ext <| by rw [Sublocale.coe_compl_carrier, Sublocale.coe_bot_carrier, h.2]
  mpr h := ⟨ha, by
    have hval := congrArg Subtype.val h
    rwa [Sublocale.coe_compl_carrier, Sublocale.coe_bot_carrier] at hval⟩
theorem isDenseElementIn_iff_isDenseElement_subtype {S : Sublocale L} {a : L} (ha : a ∈ S) :
    IsDenseElementIn S a ↔ IsDenseElement (⟨a, ha⟩ : S) := isDenseElementIn_iff_compl_eq_bot ha
@[simp] theorem isDenseElementIn_top_sublocale_iff {a : L} :
    IsDenseElementIn (⊤ : Sublocale L) a ↔ IsDenseElement a := by
  have hbot : (⊤ : Sublocale L).toNucleus ⊥ = ⊥ :=
    Sublocale.isDense_toNucleus_iff.mpr (Sublocale.mem_top ⊥)
  rw [isDenseElementIn_iff, hbot, himp_bot, isDenseElement_iff, and_iff_right (Sublocale.mem_top a)]
theorem isDenseElementIn_of_isDense_iff {S : Sublocale L} (hS : S.IsDense) {a : L} :
    IsDenseElementIn S a ↔ a ∈ S ∧ IsDenseElement a := by
  rw [isDenseElementIn_iff, Sublocale.isDense_toNucleus_iff.mpr hS, himp_bot, isDenseElement_iff]
theorem isDenseElementIn_closedSublocale_iff {y a : L} :
    IsDenseElementIn (Sublocale.closedSublocale y) a ↔ y ≤ a ∧ a ⇨ y = y := by
  rw [isDenseElementIn_iff, Sublocale.mem_closedSublocale_iff, Sublocale.toNucleus_closedSublocale,
    Nucleus.closedNucleus_apply, sup_bot_eq]

/-- An element `a` of a frame `L` is complemented if `a ⊔ aᶜ = ⊤`. -/
def IsComplementedElement (a : L) : Prop := a ⊔ aᶜ = ⊤
/-- Unfolding equation for `IsComplementedElement`. -/
theorem isComplementedElement_def (a : L) : IsComplementedElement a = (a ⊔ aᶜ = ⊤) := by rfl
theorem isComplementedElement_iff {a : L} :
    IsComplementedElement a ↔ a ⊔ aᶜ = ⊤ := by rfl
@[simp] theorem isComplementedElement_bot : IsComplementedElement (⊥ : L) := by
  rw [isComplementedElement_iff, compl_bot, bot_sup_eq]
@[simp] theorem isComplementedElement_top : IsComplementedElement (⊤ : L) := by
  rw [isComplementedElement_iff, compl_top, sup_bot_eq]
/-- Every complemented element of a frame is Heyting-regular (`aᶜᶜ = a`). -/
theorem IsComplementedElement.compl_compl_eq {a : L} (ha : IsComplementedElement a) : aᶜᶜ = a := by
  calc aᶜᶜ
    _ = aᶜᶜ ⊓ a ⊔ aᶜᶜ ⊓ aᶜ := by rw [← inf_sup_left, ha, inf_top_eq]
    _ = a := by rw [inf_eq_right.mpr le_compl_compl, compl_inf_eq_bot, sup_bot_eq]

end ElementPredicates

section FramePredicates

/-- A frame `L` is Boolean if every element of `L` is complemented. -/
def IsBooleanFrame (L : Type*) [Order.Frame L] : Prop := ∀ a : L, IsComplementedElement a
/-- Unfolding equation for `IsBooleanFrame`. -/
theorem isBooleanFrame_def (L : Type*) [Order.Frame L] :
    IsBooleanFrame L = ∀ a : L, IsComplementedElement a := by rfl
@[simp] theorem isBooleanFrame_iff (L : Type*) [Order.Frame L] :
    IsBooleanFrame L ↔ ∀ a : L, IsComplementedElement a := by rfl
theorem isBooleanFrame_iff_forall_compl_compl_eq (L : Type*) [Order.Frame L] :
    IsBooleanFrame L ↔ ∀ a : L, aᶜᶜ = a where
  mp h a := (h a).compl_compl_eq
  mpr h a := by
    rw [isComplementedElement_iff, ← h (a ⊔ aᶜ)]
    exact isDenseElement_iff_compl_compl_eq_top.mp (isDenseElement_sup_compl a)
theorem isBooleanFrame_iff_forall_isDenseElement_eq_top (L : Type*) [Order.Frame L] :
    IsBooleanFrame L ↔ ∀ a : L, IsDenseElement a → a = ⊤ where
  mp h a ha := by have hc : a ⊔ aᶜ = ⊤ := h a; rwa [ha, sup_bot_eq] at hc
  mpr h a := h (a ⊔ aᶜ) (isDenseElement_sup_compl a)
theorem isBooleanFrame_iff_booleanization_eq_top (L : Type*) [Order.Frame L] :
    IsBooleanFrame L ↔ (Sublocale.booleanization : Sublocale L) = ⊤ := by
  rw [isBooleanFrame_iff_forall_compl_compl_eq, Sublocale.ext_iff]
  simp only [Sublocale.mem_booleanization_iff, Sublocale.mem_top, iff_true]

/-- A frame `L` is strongly submaximal if every dense sublocale of `L` is an open sublocale. -/
def IsStronglySubmaximal (L : Type*) [Order.Frame L] : Prop :=
  ∀ S : Sublocale L, S.IsDense → ∃ a : L, S = Sublocale.openSublocale a
/-- Unfolding equation for `IsStronglySubmaximal`. -/
theorem isStronglySubmaximal_def (L : Type*) [Order.Frame L] :
    IsStronglySubmaximal L =
      ∀ S : Sublocale L, S.IsDense → ∃ a : L, S = Sublocale.openSublocale a := by rfl
@[simp] theorem isStronglySubmaximal_iff (L : Type*) [Order.Frame L] :
    IsStronglySubmaximal L ↔
      ∀ S : Sublocale L, S.IsDense → ∃ a : L, S = Sublocale.openSublocale a := by rfl

end FramePredicates

/-! ### Coframe supplement, complemented & linear sublocales, interior, and boundary -/

section SublocaleTopology

variable {L : Type*} [Order.Frame L]

/-- The coframe supplement of `Sublocale.openSublocale a` is `Sublocale.closedSublocale a`. -/
@[simp] theorem supplement_openSublocale (a : L) :
    ￢(Sublocale.openSublocale a) = Sublocale.closedSublocale a :=
  (Sublocale.isCompl_closedSublocale_openSublocale a).symm.hnot_eq
/-- The coframe supplement of `Sublocale.closedSublocale a` is `Sublocale.openSublocale a`. -/
@[simp] theorem supplement_closedSublocale (a : L) :
    ￢(Sublocale.closedSublocale a) = Sublocale.openSublocale a :=
  (Sublocale.isCompl_closedSublocale_openSublocale a).hnot_eq
@[simp] theorem openSublocale_top : Sublocale.openSublocale (⊤ : L) = ⊤ := by ext x; simp
@[simp] theorem openSublocale_bot : Sublocale.openSublocale (⊥ : L) = ⊥ := by ext x; simp [eq_comm]
@[simp] theorem closedSublocale_bot : Sublocale.closedSublocale (⊥ : L) = ⊤ := by ext x; simp
@[simp] theorem closedSublocale_top : Sublocale.closedSublocale (⊤ : L) = ⊥ := by
  ext x; simp [top_le_iff]
/-- `Sublocale.closedSublocale (a ⊔ b)` equals the meet of the two closed sublocales. -/
theorem closedSublocale_sup (a b : L) :
    Sublocale.closedSublocale (a ⊔ b) =
      Sublocale.closedSublocale a ⊓ Sublocale.closedSublocale b := by ext x; simp

/-- A sublocale `S : Sublocale L` is complemented in `Sublocale L` if `IsCompl S (￢S)`. -/
def IsComplementedSublocale (S : Sublocale L) : Prop := IsCompl S (￢S)
/-- Unfolding equation for `IsComplementedSublocale`. -/
theorem isComplementedSublocale_def (S : Sublocale L) :
    IsComplementedSublocale S = IsCompl S (￢S) := by rfl
theorem isComplementedSublocale_iff {S : Sublocale L} :
    IsComplementedSublocale S ↔ IsCompl S (￢S) := by rfl
theorem isComplementedSublocale_iff_exists_isCompl {S : Sublocale L} :
    IsComplementedSublocale S ↔ ∃ T : Sublocale L, IsCompl S T where
  mp h := ⟨￢S, h⟩
  mpr := by rintro ⟨T, hST⟩; rw [isComplementedSublocale_iff, hST.hnot_eq]; exact hST
theorem isComplementedSublocale_iff_inf_hnot_eq_bot {S : Sublocale L} :
    IsComplementedSublocale S ↔ S ⊓ ￢S = ⊥ :=
  ⟨IsCompl.inf_eq_bot, fun h ↦ IsCompl.of_eq h (sup_hnot_self S)⟩
/-- If `S` is complemented, then `S ⊓ ￢S = ⊥`. -/
theorem IsComplementedSublocale.inf_hnot_eq_bot {S : Sublocale L}
    (hS : IsComplementedSublocale S) : S ⊓ ￢S = ⊥ := hS.inf_eq_bot
/-- If `S` is complemented, then `￢S ⊓ S = ⊥`. -/
theorem IsComplementedSublocale.hnot_inf_eq_bot {S : Sublocale L}
    (hS : IsComplementedSublocale S) : ￢S ⊓ S = ⊥ := hS.symm.inf_eq_bot
/-- If `S` is complemented, then `￢(￢S) = S`. -/
theorem IsComplementedSublocale.hnot_hnot_eq {S : Sublocale L}
    (hS : IsComplementedSublocale S) : ￢(￢S) = S := hS.symm.hnot_eq
/-- If `S` is complemented, then `A \ S = A ⊓ ￢S` for every `A : Sublocale L`. -/
theorem IsComplementedSublocale.sdiff_eq_inf_hnot {S : Sublocale L}
    (hS : IsComplementedSublocale S) (A : Sublocale L) : A \ S = A ⊓ ￢S := by
  refine le_antisymm
    (le_inf sdiff_le ((sdiff_le_sdiff_right le_top).trans_eq (top_sdiff' S))) ?_
  calc A ⊓ ￢S
    _ ≤ S ⊓ ￢S ⊔ A \ S ⊓ ￢S := (inf_le_inf_right (￢S) le_sup_sdiff).trans_eq (inf_sup_right _ _ _)
    _ ≤ A \ S := by rw [hS.inf_hnot_eq_bot, bot_sup_eq]; exact inf_le_left
theorem IsComplementedSublocale.inf_eq_bot_iff_le_hnot {S A : Sublocale L}
    (hS : IsComplementedSublocale S) : A ⊓ S = ⊥ ↔ A ≤ ￢S where
  mp h := by
    calc A
      _ = A ⊓ S ⊔ A ⊓ ￢S := by rw [← inf_sup_left, sup_hnot_self, inf_top_eq]
      _ ≤ ￢S := by rw [h, bot_sup_eq]; exact inf_le_right
  mpr h := le_bot_iff.mp ((inf_le_inf_right S h).trans_eq hS.hnot_inf_eq_bot)
theorem IsComplementedSublocale.le_iff_inf_hnot_eq_bot {S A : Sublocale L}
    (hS : IsComplementedSublocale S) : A ≤ S ↔ A ⊓ ￢S = ⊥ where
  mp h := le_bot_iff.mp ((inf_le_inf_right (￢S) h).trans_eq hS.inf_hnot_eq_bot)
  mpr h := by
    calc A
      _ = A ⊓ S ⊔ A ⊓ ￢S := by rw [← inf_sup_left, sup_hnot_self, inf_top_eq]
      _ ≤ S := by rw [h, sup_bot_eq]; exact inf_le_right
@[simp] theorem isComplementedSublocale_openSublocale (a : L) :
    IsComplementedSublocale (Sublocale.openSublocale a) := by
  rw [isComplementedSublocale_iff, supplement_openSublocale]
  exact (Sublocale.isCompl_closedSublocale_openSublocale a).symm
@[simp] theorem isComplementedSublocale_closedSublocale (a : L) :
    IsComplementedSublocale (Sublocale.closedSublocale a) := by
  rw [isComplementedSublocale_iff, supplement_closedSublocale]
  exact Sublocale.isCompl_closedSublocale_openSublocale a
@[simp] theorem isComplementedSublocale_bot : IsComplementedSublocale (⊥ : Sublocale L) :=
  isComplementedSublocale_iff_inf_hnot_eq_bot.mpr (bot_inf_eq _)
@[simp] theorem isComplementedSublocale_top : IsComplementedSublocale (⊤ : Sublocale L) := by
  rw [isComplementedSublocale_iff_inf_hnot_eq_bot, hnot_top, inf_bot_eq]
/-- The supplement of a complemented sublocale is complemented. -/
theorem IsComplementedSublocale.hnot {S : Sublocale L} (hS : IsComplementedSublocale S) :
    IsComplementedSublocale (￢S) := by
  rw [isComplementedSublocale_iff, hS.hnot_hnot_eq]; exact hS.symm
/-- Binary meets of complemented sublocales are complemented. -/
theorem IsComplementedSublocale.inf {S T : Sublocale L} (hS : IsComplementedSublocale S)
    (hT : IsComplementedSublocale T) : IsComplementedSublocale (S ⊓ T) := by
  rw [isComplementedSublocale_iff_inf_hnot_eq_bot, hnot_inf_distrib, inf_sup_left]
  rw [le_bot_iff.mp ((inf_le_inf_right (￢S) inf_le_left).trans_eq hS.inf_hnot_eq_bot),
    le_bot_iff.mp ((inf_le_inf_right (￢T) inf_le_right).trans_eq hT.inf_hnot_eq_bot), bot_sup_eq]
/-- Binary joins of complemented sublocales are complemented. -/
theorem IsComplementedSublocale.sup {S T : Sublocale L} (hS : IsComplementedSublocale S)
    (hT : IsComplementedSublocale T) : IsComplementedSublocale (S ⊔ T) :=
  isComplementedSublocale_iff_exists_isCompl.mpr ⟨￢S ⊓ ￢T, hS.sup_inf hT⟩
@[simp] theorem isComplementedSublocale_closure (S : Sublocale L) :
    IsComplementedSublocale S.closure := by
  rw [Sublocale.closure_eq_closedSublocale_sInf]; exact isComplementedSublocale_closedSublocale _

/-- A sublocale `S : Sublocale L` is linear if `S ⊓ ·` distributes over arbitrary suprema. -/
def IsLinearSublocale (S : Sublocale L) : Prop :=
  ∀ 𝒞 : Set (Sublocale L), S ⊓ sSup 𝒞 = ⨆ T ∈ 𝒞, S ⊓ T
/-- Unfolding equation for `IsLinearSublocale`. -/
theorem isLinearSublocale_def (S : Sublocale L) :
    IsLinearSublocale S = ∀ 𝒞 : Set (Sublocale L), S ⊓ sSup 𝒞 = ⨆ T ∈ 𝒞, S ⊓ T := by rfl
@[simp] theorem isLinearSublocale_iff {S : Sublocale L} :
    IsLinearSublocale S ↔ ∀ 𝒞 : Set (Sublocale L), S ⊓ sSup 𝒞 = ⨆ T ∈ 𝒞, S ⊓ T := by rfl
/-- Indexed-join distributivity for a linear sublocale. -/
theorem IsLinearSublocale.inf_iSup {ι : Sort*} {S : Sublocale L} (hS : IsLinearSublocale S)
    (f : ι → Sublocale L) : S ⊓ ⨆ i, f i = ⨆ i, S ⊓ f i := by
  rw [iSup, hS (Set.range f), iSup_range]
/-- Every complemented sublocale is linear. -/
theorem IsComplementedSublocale.isLinearSublocale {S : Sublocale L}
    (hS : IsComplementedSublocale S) : IsLinearSublocale S := by
  intro 𝒞
  refine le_antisymm ?_ (iSup₂_le fun T hT ↦ inf_le_inf_left S (le_sSup hT))
  set B : Sublocale L := ⨆ T ∈ 𝒞, S ⊓ T
  have hle : sSup 𝒞 ≤ B ⊔ ￢S := sSup_le fun T hT ↦ by
    calc T
      _ = T ⊓ S ⊔ T ⊓ ￢S := by rw [← inf_sup_left, sup_hnot_self, inf_top_eq]
      _ ≤ B ⊔ ￢S := sup_le_sup (inf_comm T S ▸ le_iSup₂ (f := fun U _ ↦ S ⊓ U) T hT) inf_le_right
  calc S ⊓ sSup 𝒞
    _ ≤ S ⊓ B ⊔ S ⊓ ￢S := (inf_le_inf_left S hle).trans_eq (inf_sup_left S B (￢S))
    _ ≤ B := by rw [hS.inf_hnot_eq_bot, sup_bot_eq]; exact inf_le_right

/-- A sublocale `S : Sublocale L` is open if `S = Sublocale.openSublocale a` for some `a : L`. -/
def IsOpenSublocale (S : Sublocale L) : Prop := ∃ a : L, S = Sublocale.openSublocale a
/-- Unfolding equation for `IsOpenSublocale`. -/
theorem isOpenSublocale_def (S : Sublocale L) :
    IsOpenSublocale S = ∃ a : L, S = Sublocale.openSublocale a := by rfl
theorem isOpenSublocale_iff {S : Sublocale L} :
    IsOpenSublocale S ↔ ∃ a : L, S = Sublocale.openSublocale a := by rfl
@[simp] theorem isOpenSublocale_openSublocale (a : L) :
    IsOpenSublocale (Sublocale.openSublocale a) := ⟨a, rfl⟩
@[simp] theorem isOpenSublocale_bot : IsOpenSublocale (⊥ : Sublocale L) :=
  ⟨⊥, openSublocale_bot.symm⟩
@[simp] theorem isOpenSublocale_top : IsOpenSublocale (⊤ : Sublocale L) :=
  ⟨⊤, openSublocale_top.symm⟩
/-- Every open sublocale is complemented. -/
theorem IsOpenSublocale.isComplementedSublocale {S : Sublocale L} (hS : IsOpenSublocale S) :
    IsComplementedSublocale S := by
  rcases hS with ⟨a, rfl⟩; exact isComplementedSublocale_openSublocale a
/-- Binary meets of open sublocales are open. -/
theorem IsOpenSublocale.inf {S T : Sublocale L} (hS : IsOpenSublocale S)
    (hT : IsOpenSublocale T) : IsOpenSublocale (S ⊓ T) := by
  rcases hS with ⟨a, rfl⟩; rcases hT with ⟨b, rfl⟩
  exact ⟨a ⊓ b, (Sublocale.openSublocale_inf a b).symm⟩
/-- Arbitrary joins of open sublocales are open. -/
theorem IsOpenSublocale.sSup {𝒰 : Set (Sublocale L)} (h𝒰 : ∀ U ∈ 𝒰, IsOpenSublocale U) :
    IsOpenSublocale (sSup 𝒰) := by
  refine ⟨SupSet.sSup {a : L | Sublocale.openSublocale a ∈ 𝒰}, ?_⟩
  rw [Sublocale.openSublocale_sSup]
  refine le_antisymm (sSup_le fun U hU ↦ ?_) (sSup_le ?_)
  · obtain ⟨a, rfl⟩ := h𝒰 U hU; exact le_sSup (Set.mem_image_of_mem Sublocale.openSublocale hU)
  · rintro _ ⟨a, ha, rfl⟩; exact le_sSup ha
/-- Indexed joins of open sublocales are open. -/
theorem IsOpenSublocale.iSup {ι : Sort*} {f : ι → Sublocale L}
    (hf : ∀ i, IsOpenSublocale (f i)) : IsOpenSublocale (⨆ i, f i) :=
  IsOpenSublocale.sSup (Set.forall_mem_range.mpr hf)

/-- A sublocale `S : Sublocale L` is closed if `S = Sublocale.closedSublocale a` for `a : L`. -/
def IsClosedSublocale (S : Sublocale L) : Prop := ∃ a : L, S = Sublocale.closedSublocale a
/-- Unfolding equation for `IsClosedSublocale`. -/
theorem isClosedSublocale_def (S : Sublocale L) :
    IsClosedSublocale S = ∃ a : L, S = Sublocale.closedSublocale a := by rfl
theorem isClosedSublocale_iff {S : Sublocale L} :
    IsClosedSublocale S ↔ ∃ a : L, S = Sublocale.closedSublocale a := by rfl
@[simp] theorem isClosedSublocale_closedSublocale (a : L) :
    IsClosedSublocale (Sublocale.closedSublocale a) := ⟨a, rfl⟩
@[simp] theorem isClosedSublocale_closure (S : Sublocale L) : IsClosedSublocale S.closure :=
  ⟨sInf (S : Set L), Sublocale.closure_eq_closedSublocale_sInf S⟩
theorem isClosedSublocale_iff_closure_eq {S : Sublocale L} :
    IsClosedSublocale S ↔ S.closure = S where
  mp := by rintro ⟨a, rfl⟩; exact Sublocale.closure_closedSublocale a
  mpr h := h ▸ isClosedSublocale_closure S
@[simp] theorem isClosedSublocale_bot : IsClosedSublocale (⊥ : Sublocale L) :=
  ⟨⊤, closedSublocale_top.symm⟩
@[simp] theorem isClosedSublocale_top : IsClosedSublocale (⊤ : Sublocale L) :=
  ⟨⊥, closedSublocale_bot.symm⟩
/-- Every closed sublocale is complemented. -/
theorem IsClosedSublocale.isComplementedSublocale {S : Sublocale L} (hS : IsClosedSublocale S) :
    IsComplementedSublocale S := by
  rcases hS with ⟨a, rfl⟩; exact isComplementedSublocale_closedSublocale a
/-- Binary joins of closed sublocales are closed. -/
theorem IsClosedSublocale.sup {S T : Sublocale L} (hS : IsClosedSublocale S)
    (hT : IsClosedSublocale T) : IsClosedSublocale (S ⊔ T) := by
  rcases hS with ⟨a, rfl⟩; rcases hT with ⟨b, rfl⟩
  exact ⟨a ⊓ b, (Sublocale.closedSublocale_inf_eq_sup a b).symm⟩
/-- Localic closure distributes over binary joins of sublocales. -/
theorem closure_sup (S T : Sublocale L) : (S ⊔ T).closure = S.closure ⊔ T.closure := by
  refine le_antisymm ?_
    (sup_le (Sublocale.closure_mono le_sup_left) (Sublocale.closure_mono le_sup_right))
  obtain ⟨c, hc⟩ := (isClosedSublocale_closure S).sup (isClosedSublocale_closure T)
  rw [hc, Sublocale.closure_le_closedSublocale_iff, ← hc]
  exact sup_le_sup S.le_closure T.le_closure
/-- Arbitrary intersections of closed sublocales are closed. -/
theorem IsClosedSublocale.sInf {𝒞 : Set (Sublocale L)} (h𝒞 : ∀ C ∈ 𝒞, IsClosedSublocale C) :
    IsClosedSublocale (sInf 𝒞) := by
  refine ⟨SupSet.sSup {a : L | Sublocale.closedSublocale a ∈ 𝒞}, ?_⟩
  rw [Sublocale.closedSublocale_sSup]
  refine le_antisymm (le_sInf ?_) (le_sInf fun C hC ↦ ?_)
  · rintro _ ⟨a, ha, rfl⟩; exact sInf_le ha
  · obtain ⟨a, rfl⟩ := h𝒞 C hC; exact sInf_le (Set.mem_image_of_mem Sublocale.closedSublocale hC)
/-- Indexed intersections of closed sublocales are closed. -/
theorem IsClosedSublocale.iInf {ι : Sort*} {f : ι → Sublocale L}
    (hf : ∀ i, IsClosedSublocale (f i)) : IsClosedSublocale (⨅ i, f i) :=
  IsClosedSublocale.sInf (Set.forall_mem_range.mpr hf)
/-- The supplement of an open sublocale is closed. -/
theorem IsOpenSublocale.isClosedSublocale_hnot {S : Sublocale L} (hS : IsOpenSublocale S) :
    IsClosedSublocale (￢S) := by
  rcases hS with ⟨a, rfl⟩; rw [supplement_openSublocale]; exact isClosedSublocale_closedSublocale a
/-- The supplement of a closed sublocale is open. -/
theorem IsClosedSublocale.isOpenSublocale_hnot {S : Sublocale L} (hS : IsClosedSublocale S) :
    IsOpenSublocale (￢S) := by
  rcases hS with ⟨a, rfl⟩; rw [supplement_closedSublocale]; exact isOpenSublocale_openSublocale a
/-- If an open sublocale `U` misses `A`, then `U` also misses `A.closure`. -/
theorem IsOpenSublocale.inf_closure_eq_bot {U A : Sublocale L} (hU : IsOpenSublocale U)
    (hUA : U ⊓ A = ⊥) : U ⊓ A.closure = ⊥ := by
  obtain ⟨u, rfl⟩ := hU
  have hle : A ≤ Sublocale.closedSublocale u := by
    rw [← supplement_openSublocale]
    exact (isComplementedSublocale_openSublocale u).inf_eq_bot_iff_le_hnot.mp
      (inf_comm (Sublocale.openSublocale u) A ▸ hUA)
  have hcl : A.closure ≤ Sublocale.closedSublocale u :=
    Sublocale.closure_le_closedSublocale_iff.mpr hle
  exact le_bot_iff.mp ((inf_le_inf_left _ hcl).trans_eq
    (inf_comm (Sublocale.closedSublocale u) (Sublocale.openSublocale u) ▸
      Sublocale.closedSublocale_inf_openSublocale u))
/-- The supplement of any closure `S.closure` equals `Sublocale.openSublocale (S.toNucleus ⊥)`. -/
theorem hnot_closure_eq_openSublocale_toNucleus_bot (S : Sublocale L) :
    ￢S.closure = Sublocale.openSublocale (S.toNucleus ⊥) := by
  rw [Sublocale.closure_eq_closedSublocale_toNucleus_bot, supplement_closedSublocale]

/-- A sublocale `S : Sublocale L` is clopen if it is both closed and open. -/
def IsClopenSublocale (S : Sublocale L) : Prop := IsClosedSublocale S ∧ IsOpenSublocale S
/-- Unfolding equation for `IsClopenSublocale`. -/
theorem isClopenSublocale_def (S : Sublocale L) :
    IsClopenSublocale S = (IsClosedSublocale S ∧ IsOpenSublocale S) := by rfl
@[simp] theorem isClopenSublocale_iff {S : Sublocale L} :
    IsClopenSublocale S ↔ IsClosedSublocale S ∧ IsOpenSublocale S := by rfl

theorem le_openSublocale_iff_toNucleus_eq_top {S : Sublocale L} {x : L} :
    S ≤ Sublocale.openSublocale x ↔ S.toNucleus x = ⊤ where
  mp h := by
    have hxS : S.toNucleus x ∈ S := by
      rw [← SetLike.mem_coe, ← S.range_toNucleus]; exact Set.mem_range_self x
    have hmem : S.toNucleus x ∈ Sublocale.openSublocale x := h hxS
    rw [Sublocale.mem_openSublocale_iff] at hmem
    exact hmem.symm.trans (himp_eq_top_iff.mpr S.toNucleus.le_apply)
  mpr h y hy := by rw [Sublocale.mem_openSublocale_iff, ← S.toNucleus_himp_eq x hy, h, top_himp]

/-- The localic interior $\mathrm{int}(S)$ of a sublocale `S : Sublocale L`. -/
def sublocaleInterior (S : Sublocale L) : Sublocale L :=
  sSup {U : Sublocale L | IsOpenSublocale U ∧ U ≤ S}
/-- Unfolding equation for `sublocaleInterior`. -/
theorem sublocaleInterior_def (S : Sublocale L) :
    sublocaleInterior S = sSup {U : Sublocale L | IsOpenSublocale U ∧ U ≤ S} := by rfl
/-- The interior `sublocaleInterior S` is an open sublocale. -/
theorem isOpenSublocale_sublocaleInterior (S : Sublocale L) :
    IsOpenSublocale (sublocaleInterior S) := IsOpenSublocale.sSup fun _ hU ↦ hU.1
/-- The interior `sublocaleInterior S` is contained in `S`. -/
theorem sublocaleInterior_le (S : Sublocale L) : sublocaleInterior S ≤ S := sSup_le fun _ hU ↦ hU.2
theorem le_sublocaleInterior_iff {U S : Sublocale L} (hU : IsOpenSublocale U) :
    U ≤ sublocaleInterior S ↔ U ≤ S :=
  ⟨fun h ↦ h.trans (sublocaleInterior_le S), fun h ↦ le_sSup ⟨hU, h⟩⟩
@[simp] theorem openSublocale_le_sublocaleInterior_iff {a : L} {S : Sublocale L} :
    Sublocale.openSublocale a ≤ sublocaleInterior S ↔ Sublocale.openSublocale a ≤ S :=
  le_sublocaleInterior_iff (isOpenSublocale_openSublocale a)
/-- `sublocaleInterior` is monotone on `Sublocale L`. -/
theorem sublocaleInterior_mono : Monotone (sublocaleInterior (L := L)) :=
  fun _ _ hST ↦ sSup_le fun _ ⟨hU, hUS⟩ ↦ le_sSup ⟨hU, hUS.trans hST⟩
/-- Every open sublocale equals its interior. -/
theorem IsOpenSublocale.sublocaleInterior_eq {S : Sublocale L} (hS : IsOpenSublocale S) :
    sublocaleInterior S = S :=
  le_antisymm (sublocaleInterior_le S) ((le_sublocaleInterior_iff hS).mpr le_rfl)
@[simp] theorem sublocaleInterior_openSublocale (a : L) :
    sublocaleInterior (Sublocale.openSublocale a) = Sublocale.openSublocale a :=
  (isOpenSublocale_openSublocale a).sublocaleInterior_eq
@[simp] theorem sublocaleInterior_idem (S : Sublocale L) :
    sublocaleInterior (sublocaleInterior S) = sublocaleInterior S :=
  (isOpenSublocale_sublocaleInterior S).sublocaleInterior_eq
theorem sublocaleInterior_eq_self_iff_isOpenSublocale {S : Sublocale L} :
    sublocaleInterior S = S ↔ IsOpenSublocale S :=
  ⟨fun h ↦ h ▸ isOpenSublocale_sublocaleInterior S, IsOpenSublocale.sublocaleInterior_eq⟩
/-- Ferreira–Picado–Pinto formula: `sublocaleInterior S = ￢(￢S).closure`. -/
theorem sublocaleInterior_eq_hnot_closure_hnot (S : Sublocale L) :
    sublocaleInterior S = ￢(￢S).closure := by
  have hopen : IsOpenSublocale (￢(￢S).closure) :=
    (isClosedSublocale_closure (￢S)).isOpenSublocale_hnot
  refine le_antisymm ?_ ((le_sublocaleInterior_iff hopen).mpr ?_)
  · refine sSup_le fun U ⟨hU, hUS⟩ ↦ ?_
    obtain ⟨a, rfl⟩ := hU
    have hcl : (￢S).closure ≤ Sublocale.closedSublocale a :=
      Sublocale.closure_le_closedSublocale_iff.mpr
        ((hnot_anti hUS).trans_eq (supplement_openSublocale a))
    exact (supplement_closedSublocale a) ▸ hnot_anti hcl
  · rw [← top_sdiff', sdiff_le_iff, sup_comm]
    exact (sup_hnot_self S).symm.trans_le (sup_le_sup_left (￢S).le_closure S)
/-- Explicit formula `sublocaleInterior S = Sublocale.openSublocale (sInf ((￢S : Sublocale L)))`. -/
theorem sublocaleInterior_eq_openSublocale_sInf (S : Sublocale L) :
    sublocaleInterior S = Sublocale.openSublocale (sInf ((￢S : Sublocale L) : Set L)) := by
  rw [sublocaleInterior_eq_hnot_closure_hnot, Sublocale.closure_eq_closedSublocale_sInf,
    supplement_closedSublocale]
@[simp] theorem sublocaleInterior_closedSublocale (a : L) :
    sublocaleInterior (Sublocale.closedSublocale a) = Sublocale.openSublocale (aᶜ) := by
  rw [sublocaleInterior_eq_hnot_closure_hnot, supplement_closedSublocale,
    Sublocale.closure_openSublocale, supplement_closedSublocale]
@[simp] theorem sublocaleInterior_bot : sublocaleInterior (⊥ : Sublocale L) = ⊥ :=
  isOpenSublocale_bot.sublocaleInterior_eq
@[simp] theorem sublocaleInterior_top : sublocaleInterior (⊤ : Sublocale L) = ⊤ :=
  isOpenSublocale_top.sublocaleInterior_eq

/-- The localic boundary $\mathrm{bd}(S) = \overline{S} \setminus \mathrm{int}(S)$ of `S`. -/
def sublocaleBoundary (S : Sublocale L) : Sublocale L := S.closure \ sublocaleInterior S
/-- Unfolding equation for `sublocaleBoundary`. -/
theorem sublocaleBoundary_def (S : Sublocale L) :
    sublocaleBoundary S = S.closure \ sublocaleInterior S := by rfl
@[simp] theorem sublocaleBoundary_openSublocale (x : L) :
    sublocaleBoundary (Sublocale.openSublocale x) = Sublocale.closedSublocale (x ⊔ xᶜ) := by
  rw [sublocaleBoundary_def, Sublocale.closure_openSublocale, sublocaleInterior_openSublocale,
    (isComplementedSublocale_openSublocale x).sdiff_eq_inf_hnot, supplement_openSublocale,
    ← closedSublocale_sup, sup_comm]

/-- A sublocale `S : Sublocale L` is regular-closed if `S = U.closure` for some open sublocale `U`.
-/
def IsRegularClosedSublocale (S : Sublocale L) : Prop :=
  ∃ U : Sublocale L, IsOpenSublocale U ∧ S = U.closure
/-- Unfolding equation for `IsRegularClosedSublocale`. -/
theorem isRegularClosedSublocale_def (S : Sublocale L) :
    IsRegularClosedSublocale S = ∃ U : Sublocale L, IsOpenSublocale U ∧ S = U.closure := by rfl
theorem isRegularClosedSublocale_iff {S : Sublocale L} :
    IsRegularClosedSublocale S ↔ ∃ U : Sublocale L, IsOpenSublocale U ∧ S = U.closure := by rfl
/-- Every regular-closed sublocale is closed. -/
theorem IsRegularClosedSublocale.isClosedSublocale {S : Sublocale L}
    (hS : IsRegularClosedSublocale S) : IsClosedSublocale S := by
  rcases hS with ⟨U, _, rfl⟩; exact isClosedSublocale_closure U
@[simp] theorem isRegularClosedSublocale_top : IsRegularClosedSublocale (⊤ : Sublocale L) :=
  ⟨⊤, isOpenSublocale_top, (isClosedSublocale_iff_closure_eq.mp isClosedSublocale_top).symm⟩
@[simp] theorem isRegularClosedSublocale_bot : IsRegularClosedSublocale (⊥ : Sublocale L) :=
  ⟨⊥, isOpenSublocale_bot, (isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot).symm⟩

end SublocaleTopology


end Papers.arxiv_2403_05508
