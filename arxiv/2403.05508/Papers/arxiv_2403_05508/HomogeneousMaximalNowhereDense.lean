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

public import Papers.arxiv_2403_05508.MaximalNowhereDense

/-!
# Homogeneous Maximal Nowhere Dense Sublocales

Elementwise characterizations of homogeneous maximal nowhere dense closed sublocales, spatial
regular-closed subsets and $T_D$-space conservativity, regular-closed heredity, and non-void
implication to maximal nowhere density under standard Lean axioms for Mbekezeli Nxumalo, *On maximal
nowhere dense sublocales* (`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».isHomogeneousMaximalNowhereDense_closedSublocale_iff_forall_himp`,
  `Papers.«arxiv-2403.05508».isHomogeneousMaximalNowhereDense_closedSublocale_iff`,
  `Papers.«arxiv-2403.05508».isHomogeneousMaximalNowhereDense_closedSublocale_iff_compl`,
  `Papers.«arxiv-2403.05508».isHomogeneousMaximalNowhereDense_closedSublocale_tfae`:
  four-way equivalence for `Sublocale.closedSublocale x`, plus `Fin 3` and `Bool` counterexamples.
- `Papers.«arxiv-2403.05508».IsRegularClosedSetIn`,
  `Papers.«arxiv-2403.05508».IsHomogeneousMaximalNowhereDenseSet`,
  `Papers.«arxiv-2403.05508».isNowhereDenseSetIn_inter_iff_inducedSublocale`,
  `Papers.«arxiv-2403.05508».eq_closure_inter_iff_inducedSublocale`,
  `Papers.«arxiv-2403.05508».isRegularClosedSetIn_iff_isRegularClosedIn_inducedSublocale`,
  `Papers.«arxiv-2403.05508».isHomogeneousMaximalNowhereDenseSet_iff_inducedSublocale`:
  spatial regular-closed and homogeneous maximal nowhere dense sets and $T_D$-space conservativity.
- `Papers.«arxiv-2403.05508».IsWeaklyHomogeneousMaximalNowhereDense.of_isRegularClosedIn`,
  `Papers.«arxiv-2403.05508».IsHomogeneousMaximalNowhereDense.of_isRegularClosedIn`,
  `Papers.«arxiv-2403.05508».IsWeaklyHomogeneousMaximalNowhereDense.isMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».IsHomogeneousMaximalNowhereDense.isMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».bot_isHomogeneousMaximalNowhereDense_fin_three`:
  regular-closed heredity, non-void implication to maximal nowhere density, and `⊥` counterexample.

## Source correspondence

- Section 3 (lines 391–477) of `main.tex` (`arXiv:2403.05508v1`):
  Definition 3.1 (`\label{hmnd}`), Observation 3.2 (`\label{regularclosed}`, in
  `RelativeSublocales.lean`), Proposition 3.3 (`\label{hmndcharac}`), Lemma 3.4 (`\label{Knd}`),
  Corollary 3.5 (`\label{regularclosedF}`), Propositions 3.6–3.7, and Proposition 3.8
  (`\label{smndandmnd}`).

## Formalization notes

1. In Proposition 3.3 (`\label{hmndcharac}`, lines 415–422), items (2) and (3) omit $a \to x \neq 1$
   ($\mathfrak{c}(a \to x) \neq \mathsf{O}$), and item (3) omits `IsDenseElement x`: on `Fin 3` at
   $x = 1$, $\mathfrak{c}(1)$ is homogeneous maximal nowhere dense while $a = 1, y = 2$ refutes
   unguarded (2)–(3) (`not_forall_isMaximalNowhereDense_closedSublocale_himp_one_fin_three`,
   `not_forall_not_exists_isDenseElement_himp_one_fin_three`,
   `not_forall_not_exists_compl_closedSublocale_himp_one_fin_three`); on `Bool` at $x = \bot$,
   $a \to \bot \neq \top$ admits no dense $y \le a \to \bot$, while $\mathfrak{c}(\bot) = \top$ is
   not nowhere dense (`closedSublocale_bot_bool_counterexample`).
2. In Proposition 3.8 (`\label{smndandmnd}`, lines 473–476), besides writing "(strongly)" for the
   homogeneous and weakly homogeneous notions of Definition 3.1, maximal nowhere density requires
   $F \neq \mathsf{O}$, witnessed by $\bot : \mathrm{Sublocale}\ (\mathrm{Fin}\ 3)$
   (`bot_isHomogeneousMaximalNowhereDense_fin_three`).
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Characterizations of homogeneous maximal nowhere dense closed sublocales -/

section ClosedCharacterizations
variable {L : Type*} [Order.Frame L]

/-- A closed sublocale `Sublocale.closedSublocale a` equals `⊥` if and only if `a = ⊤`. -/
@[simp] theorem closedSublocale_eq_bot_iff {a : L} :
    Sublocale.closedSublocale a = ⊥ ↔ a = ⊤ where
  mp h := Sublocale.mem_bot_iff.mp (h ▸ Sublocale.mem_closedSublocale_iff.mpr le_rfl)
  mpr h := h ▸ closedSublocale_top
/-- A closed sublocale `Sublocale.closedSublocale a` is non-void if and only if `a ≠ ⊤`. -/
theorem closedSublocale_ne_bot_iff {a : L} : Sublocale.closedSublocale a ≠ ⊥ ↔ a ≠ ⊤ :=
  not_congr closedSublocale_eq_bot_iff
/-- The void sublocale `⊥` is vacuously weakly homogeneous maximal nowhere dense in every frame. -/
@[simp] theorem isWeaklyHomogeneousMaximalNowhereDense_bot :
    IsWeaklyHomogeneousMaximalNowhereDense (⊥ : Sublocale L) :=
  isWeaklyHomogeneousMaximalNowhereDense_iff.mpr
    ⟨isNowhereDenseSublocale_bot, fun _ hA hne ↦ False.elim (hne (le_bot_iff.mp hA.le))⟩
/-- The void sublocale `⊥` is vacuously homogeneous maximal nowhere dense in every frame. -/
@[simp] theorem isHomogeneousMaximalNowhereDense_bot :
    IsHomogeneousMaximalNowhereDense (⊥ : Sublocale L) :=
  isHomogeneousMaximalNowhereDense_iff_isClosed_and_weakly.mpr
    ⟨isClosedSublocale_bot, isWeaklyHomogeneousMaximalNowhereDense_bot⟩
/-- In a Boolean frame `L`, `⊥` is the unique homogeneous maximal nowhere dense sublocale. -/
theorem isHomogeneousMaximalNowhereDense_iff_eq_bot_of_isBooleanFrame
    (hB : IsBooleanFrame L) {N : Sublocale L} :
    IsHomogeneousMaximalNowhereDense N ↔ N = ⊥ where
  mp hN := le_bot_iff.mp <|
    (le_nowhereDenseJoin hN.isNowhereDenseSublocale).trans_eq
      (nowhereDenseJoin_eq_bot_iff_isBooleanFrame.mpr hB)
  mpr h := h ▸ isHomogeneousMaximalNowhereDense_bot
/-- Characterization of homogeneous maximal nowhere density of `Sublocale.closedSublocale x` via
maximal nowhere density of `Sublocale.closedSublocale (a ⇨ x)` for all `a : L` with `a ⇨ x ≠ ⊤`. -/
theorem isHomogeneousMaximalNowhereDense_closedSublocale_iff_forall_himp {x : L} :
    IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale x) ↔
      ∀ a : L, a ⇨ x ≠ ⊤ → IsMaximalNowhereDense (Sublocale.closedSublocale (a ⇨ x)) where
  mp h a ha :=
    (isHomogeneousMaximalNowhereDense_iff.mp h).2.2 (Sublocale.closedSublocale (a ⇨ x))
      (isRegularClosedIn_closedSublocale_iff.mpr ⟨a, rfl⟩)
      (closedSublocale_ne_bot_iff.mpr ha)
  mpr h := by
    have hx : IsDenseElement x := by
      rcases eq_or_ne x ⊤ with rfl | hx_ne
      · exact isDenseElement_top
      · have hmnd := h ⊤ (by rwa [top_himp])
        rw [top_himp] at hmnd
        exact isNowhereDenseSublocale_closedSublocale_iff.mp hmnd.isNowhereDenseSublocale
    refine isHomogeneousMaximalNowhereDense_iff.mpr
      ⟨isClosedSublocale_closedSublocale x,
        isNowhereDenseSublocale_closedSublocale_iff.mpr hx, fun A hA hA_ne ↦ ?_⟩
    obtain ⟨a, rfl⟩ := isRegularClosedIn_closedSublocale_iff.mp hA
    exact h a (closedSublocale_ne_bot_iff.mp hA_ne)
/-- Elementwise Heyting characterization of homogeneous maximal nowhere density of
`Sublocale.closedSublocale x`: `x` is dense in `L` and for every `a : L` with `a ⇨ x ≠ ⊤`, there is
no dense element `y : L` with `y ≤ a ⇨ x` and `(a ⇨ x) ⇨ y = y`. -/
theorem isHomogeneousMaximalNowhereDense_closedSublocale_iff {x : L} :
    IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale x) ↔
      IsDenseElement x ∧
        ∀ a : L, a ⇨ x ≠ ⊤ →
          ¬ ∃ y : L, IsDenseElement y ∧ y ≤ a ⇨ x ∧ (a ⇨ x) ⇨ y = y where
  mp h :=
    ⟨isNowhereDenseSublocale_closedSublocale_iff.mp h.isNowhereDenseSublocale, fun a ha ↦
      (isMaximalNowhereDense_closedSublocale_iff.mp
        (isHomogeneousMaximalNowhereDense_closedSublocale_iff_forall_himp.mp h a ha)).2⟩
  mpr := fun ⟨hx, h⟩ ↦
    isHomogeneousMaximalNowhereDense_closedSublocale_iff_forall_himp.mpr fun a ha ↦
      isMaximalNowhereDense_closedSublocale_iff.mpr ⟨hx.himp_right, h a ha⟩
/-- Relative-pseudocomplement characterization of homogeneous maximal nowhere density of
`Sublocale.closedSublocale x`: `x` is dense in `L` and for every `a : L` with `a ⇨ x ≠ ⊤`, there is
no dense `y ≤ a ⇨ x` whose relative pseudocomplement of `a ⇨ x` in `Sublocale.closedSublocale y`
equals `y`. -/
theorem isHomogeneousMaximalNowhereDense_closedSublocale_iff_compl {x : L} :
    IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale x) ↔
      IsDenseElement x ∧
        ∀ a : L, a ⇨ x ≠ ⊤ →
          ¬ ∃ y : L, IsDenseElement y ∧ ∃ hy : y ≤ a ⇨ x,
            (((⟨a ⇨ x, Sublocale.mem_closedSublocale_iff.mpr hy⟩ :
                Sublocale.closedSublocale y)ᶜ : Sublocale.closedSublocale y) : L) = y := by
  rw [isHomogeneousMaximalNowhereDense_closedSublocale_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ imp_congr_right fun _ ↦
    not_congr (exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
  exact ⟨fun ⟨hy, hh⟩ ↦ ⟨hy, (coe_compl_closedSublocale hy).trans hh⟩,
    fun ⟨hy, hh⟩ ↦ ⟨hy, (coe_compl_closedSublocale hy).symm.trans hh⟩⟩
/-- When `x : L` is already dense, `Sublocale.closedSublocale x` is homogeneous maximal nowhere
dense if and only if for every `a : L` with `a ⇨ x ≠ ⊤`, no dense `y ≤ a ⇨ x` satisfies
`(a ⇨ x) ⇨ y = y`. -/
theorem isHomogeneousMaximalNowhereDense_closedSublocale_of_isDenseElement_iff {x : L}
    (hx : IsDenseElement x) :
    IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale x) ↔
      ∀ a : L, a ⇨ x ≠ ⊤ →
        ¬ ∃ y : L, IsDenseElement y ∧ y ≤ a ⇨ x ∧ (a ⇨ x) ⇨ y = y := by
  rw [isHomogeneousMaximalNowhereDense_closedSublocale_iff, and_iff_right hx]
/-- Four-way equivalence characterizing when `Sublocale.closedSublocale x` is homogeneous maximal
nowhere dense in a frame `L`. -/
theorem isHomogeneousMaximalNowhereDense_closedSublocale_tfae (x : L) :
    List.TFAE
      [IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale x),
       ∀ a : L, a ⇨ x ≠ ⊤ → IsMaximalNowhereDense (Sublocale.closedSublocale (a ⇨ x)),
       IsDenseElement x ∧
         ∀ a : L, a ⇨ x ≠ ⊤ →
           ¬ ∃ y : L, IsDenseElement y ∧ y ≤ a ⇨ x ∧ (a ⇨ x) ⇨ y = y,
       IsDenseElement x ∧
         ∀ a : L, a ⇨ x ≠ ⊤ →
           ¬ ∃ y : L, IsDenseElement y ∧ ∃ hy : y ≤ a ⇨ x,
             (((⟨a ⇨ x, Sublocale.mem_closedSublocale_iff.mpr hy⟩ :
                 Sublocale.closedSublocale y)ᶜ : Sublocale.closedSublocale y) : L) = y] := by
  tfae_have 1 ↔ 2 := isHomogeneousMaximalNowhereDense_closedSublocale_iff_forall_himp
  tfae_have 1 ↔ 3 := isHomogeneousMaximalNowhereDense_closedSublocale_iff
  tfae_have 1 ↔ 4 := isHomogeneousMaximalNowhereDense_closedSublocale_iff_compl
  tfae_finish

end ClosedCharacterizations

/-! ### Counterexamples on `Fin 3` and `Bool` for unguarded closed-sublocale conditions -/

section ClosedCharacterizationCounterexamples

/-- On `Fin 3`, `Sublocale.closedSublocale (1 : Fin 3)` is maximal nowhere dense. -/
theorem isMaximalNowhereDense_closedSublocale_one_fin_three :
    IsMaximalNowhereDense (Sublocale.closedSublocale (1 : Fin 3)) := by
  rw [isMaximalNowhereDense_closedSublocale_iff]
  refine ⟨by rw [isDenseElement_iff]; decide, fun ⟨y, hy, hle, hhimp⟩ ↦ ?_⟩
  rw [isDenseElement_iff] at hy
  fin_cases y <;> revert hy hle hhimp <;> decide
/-- On `Fin 3`, `Sublocale.closedSublocale (1 : Fin 3)` is homogeneous maximal nowhere dense. -/
theorem isHomogeneousMaximalNowhereDense_closedSublocale_one_fin_three :
    IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale (1 : Fin 3)) := by
  rw [isHomogeneousMaximalNowhereDense_closedSublocale_iff_forall_himp]
  intro a ha
  have ha1 : a ⇨ (1 : Fin 3) = 1 := by
    fin_cases a
    · exact False.elim (ha (by decide))
    · exact False.elim (ha (by decide))
    · decide
  rw [ha1]; exact isMaximalNowhereDense_closedSublocale_one_fin_three
/-- On `Fin 3` at `x = 1`, `Sublocale.closedSublocale (a ⇨ 1)` is not maximal nowhere dense for all
`a : Fin 3` (failing at `a = 1`, where `1 ⇨ 1 = ⊤`). -/
theorem not_forall_isMaximalNowhereDense_closedSublocale_himp_one_fin_three :
    ¬ ∀ a : Fin 3, IsMaximalNowhereDense (Sublocale.closedSublocale (a ⇨ (1 : Fin 3))) := by
  intro h
  have h1 := h 1
  have htop : (1 : Fin 3) ⇨ (1 : Fin 3) = ⊤ := by decide
  rw [htop, closedSublocale_top] at h1
  exact not_isMaximalNowhereDense_bot h1
/-- On `Fin 3` at `x = 1`, omitting `a ⇨ 1 ≠ ⊤` allows the witness `a = 1, y = 2` in the Heyting
condition `IsDenseElement y ∧ y ≤ a ⇨ 1 ∧ (a ⇨ 1) ⇨ y = y`. -/
theorem not_forall_not_exists_isDenseElement_himp_one_fin_three :
    ¬ ∀ a : Fin 3,
        ¬ ∃ y : Fin 3, IsDenseElement y ∧ y ≤ a ⇨ (1 : Fin 3) ∧ (a ⇨ (1 : Fin 3)) ⇨ y = y :=
  fun h ↦ h 1 ⟨2, by rw [isDenseElement_iff]; decide, by decide, by decide⟩
/-- On `Fin 3` at `x = 1`, omitting `a ⇨ 1 ≠ ⊤` also refutes the relative-pseudocomplement
formulation in `Sublocale.closedSublocale y` (witnessed by `a = 1, y = 2`). -/
theorem not_forall_not_exists_compl_closedSublocale_himp_one_fin_three :
    ¬ ∀ a : Fin 3,
        ¬ ∃ y : Fin 3, IsDenseElement y ∧ ∃ hy : y ≤ a ⇨ (1 : Fin 3),
          (((⟨a ⇨ (1 : Fin 3), Sublocale.mem_closedSublocale_iff.mpr hy⟩ :
              Sublocale.closedSublocale y)ᶜ : Sublocale.closedSublocale y) : Fin 3) = y := by
  intro h
  have hy : (2 : Fin 3) ≤ (1 : Fin 3) ⇨ (1 : Fin 3) := by decide
  refine h 1 ⟨2, by rw [isDenseElement_iff]; decide, hy, ?_⟩
  rw [coe_compl_closedSublocale hy]; decide
/-- On the Boolean frame `Bool` at `x = ⊥`, both the Heyting and relative-pseudocomplement
conditions hold for all `a : Bool` with `a ⇨ ⊥ ≠ ⊤`, yet `Sublocale.closedSublocale (⊥ : Bool)` is
not homogeneous maximal nowhere dense because `⊥ : Bool` is not dense. -/
theorem closedSublocale_bot_bool_counterexample :
    (∀ a : Bool, a ⇨ (⊥ : Bool) ≠ ⊤ →
      ¬ ∃ y : Bool, IsDenseElement y ∧ y ≤ a ⇨ (⊥ : Bool) ∧ (a ⇨ (⊥ : Bool)) ⇨ y = y) ∧
    (∀ a : Bool, a ⇨ (⊥ : Bool) ≠ ⊤ →
      ¬ ∃ y : Bool, IsDenseElement y ∧ ∃ hy : y ≤ a ⇨ (⊥ : Bool),
        (((⟨a ⇨ (⊥ : Bool), Sublocale.mem_closedSublocale_iff.mpr hy⟩ :
            Sublocale.closedSublocale y)ᶜ : Sublocale.closedSublocale y) : Bool) = y) ∧
    ¬ IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale (⊥ : Bool)) := by
  have h1 : ∀ a : Bool, a ⇨ (⊥ : Bool) ≠ ⊤ →
      ¬ ∃ y : Bool, IsDenseElement y ∧ y ≤ a ⇨ (⊥ : Bool) ∧ (a ⇨ (⊥ : Bool)) ⇨ y = y := by
    rintro a ha ⟨y, hy, hle, -⟩
    rw [isDenseElement_iff] at hy
    cases a <;> cases y <;> revert ha hy hle <;> decide
  refine ⟨h1, fun a ha ⟨y, hy, hle, hh⟩ ↦
    h1 a ha ⟨y, hy, hle, (coe_compl_closedSublocale hle).symm.trans hh⟩, fun h ↦ ?_⟩
  have hd : IsDenseElement (⊥ : Bool) :=
    isNowhereDenseSublocale_closedSublocale_iff.mp h.isNowhereDenseSublocale
  rw [isDenseElement_iff] at hd; revert hd; decide

end ClosedCharacterizationCounterexamples

/-! ### Spatial regular-closed subsets in subspaces and $T_D$-space conservativity -/

section SpatialHomogeneousMaximalNowhereDense

private lemma image_subtype_val_preimage {X : Type*} (F U : Set X) :
    Subtype.val '' ((Subtype.val : F → X) ⁻¹' U) = F ∩ U := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
  exact ⟨fun ⟨a, haF, haU, hax⟩ ↦ hax ▸ ⟨haF, haU⟩, fun ⟨hxF, hxU⟩ ↦ ⟨x, hxF, hxU, rfl⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A : Set X` is `F`-regular-closed (`IsRegularClosedSetIn A F`) if `A ⊆ F` and
`A = closure (F ∩ U) ∩ F` for some open subset `U : Set X`. -/
def IsRegularClosedSetIn (A F : Set X) : Prop :=
  A ⊆ F ∧ ∃ U : Set X, IsOpen U ∧ A = closure (F ∩ U) ∩ F
/-- Unfolding equation for `IsRegularClosedSetIn`. -/
theorem isRegularClosedSetIn_def (A F : Set X) :
    IsRegularClosedSetIn A F =
      (A ⊆ F ∧ ∃ U : Set X, IsOpen U ∧ A = closure (F ∩ U) ∩ F) := by rfl
/-- Characterization of `IsRegularClosedSetIn A F`. -/
theorem isRegularClosedSetIn_iff {A F : Set X} :
    IsRegularClosedSetIn A F ↔
      A ⊆ F ∧ ∃ U : Set X, IsOpen U ∧ A = closure (F ∩ U) ∩ F := by rfl
/-- Every `F`-regular-closed subset is contained in `F`. -/
theorem IsRegularClosedSetIn.subset {A F : Set X} (h : IsRegularClosedSetIn A F) : A ⊆ F := h.1
/-- `IsRegularClosedSetIn A F` holds if and only if `A = closure (F ∩ U) ∩ F` for some open set
`U : Set X` (since containment in `F` is then automatic). -/
theorem isRegularClosedSetIn_iff_exists_isOpen {A F : Set X} :
    IsRegularClosedSetIn A F ↔ ∃ U : Set X, IsOpen U ∧ A = closure (F ∩ U) ∩ F where
  mp h := h.2
  mpr := by rintro ⟨U, hU, rfl⟩; exact ⟨Set.inter_subset_right, U, hU, rfl⟩
/-- Subspace characterization of `IsRegularClosedSetIn A F`: `A ⊆ F` and the preimage of `A` in the
subspace `F` equals the subspace closure of some open subset `W : Set F`. -/
theorem isRegularClosedSetIn_iff_subspace_exists_isOpen {A F : Set X} :
    IsRegularClosedSetIn A F ↔
      A ⊆ F ∧ ∃ W : Set F, IsOpen W ∧ (Subtype.val : F → X) ⁻¹' A = closure W := by
  rw [isRegularClosedSetIn_iff]
  refine and_congr_right fun hAF ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨(Subtype.val : F → X) ⁻¹' U, hU.preimage continuous_subtype_val, ?_⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_subtype_val_preimage]
    ext y; exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, y.2⟩⟩
  · rintro ⟨W, hW, hpre⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hW
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_subtype_val_preimage] at hpre
    refine ⟨U, hU, Set.ext fun x ↦ ⟨fun hxA ↦ ?_, fun ⟨hxcl, hxF⟩ ↦ ?_⟩⟩
    · have hmem : (⟨x, hAF hxA⟩ : F) ∈ (Subtype.val : F → X) ⁻¹' A := hxA
      rw [hpre] at hmem; exact ⟨hmem, hAF hxA⟩
    · have hmem : (⟨x, hxF⟩ : F) ∈ (Subtype.val : F → X) ⁻¹' closure (F ∩ U) := hxcl
      rw [← hpre] at hmem; exact hmem
/-- Classical subspace regular-closed characterization: `IsRegularClosedSetIn A F` holds if and only
if `A ⊆ F` and `(Subtype.val : F → X) ⁻¹' A` equals the closure of its interior in `F`. -/
theorem isRegularClosedSetIn_iff_closure_interior_preimage {A F : Set X} :
    IsRegularClosedSetIn A F ↔
      A ⊆ F ∧ closure (interior ((Subtype.val : F → X) ⁻¹' A)) = (Subtype.val : F → X) ⁻¹' A := by
  rw [isRegularClosedSetIn_iff_subspace_exists_isOpen]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨interior _, isOpen_interior, h.symm⟩⟩
  rintro ⟨W, hW, hpre⟩
  rw [hpre]
  exact Set.Subset.antisymm ((closure_mono interior_subset).trans_eq closure_closure)
    (closure_mono (interior_maximal subset_closure hW))
/-- The empty subset `∅` is regular-closed in every subset `F : Set X`. -/
@[simp] theorem isRegularClosedSetIn_empty (F : Set X) : IsRegularClosedSetIn ∅ F :=
  ⟨Set.empty_subset F, ∅, isOpen_empty, by simp⟩
/-- Every subset `F : Set X` is regular-closed in itself. -/
@[simp] theorem isRegularClosedSetIn_self (F : Set X) : IsRegularClosedSetIn F F :=
  ⟨Set.Subset.rfl, Set.univ, isOpen_univ,
    by rw [Set.inter_univ, Set.inter_eq_right.mpr subset_closure]⟩
/-- Every `F`-regular-closed subset of a closed set `F` is closed in `X`. -/
theorem IsRegularClosedSetIn.isClosed_of_isClosed {A F : Set X} (hAF : IsRegularClosedSetIn A F)
    (hF : IsClosed F) : IsClosed A := by
  obtain ⟨U, _, rfl⟩ := hAF.2; exact isClosed_closure.inter hF

/-- A subset `F : Set X` is *homogeneous maximal nowhere dense* if `F` is closed and nowhere dense
in `X` and every nonempty `F`-regular-closed subset is maximal nowhere dense in `X`. -/
def IsHomogeneousMaximalNowhereDenseSet (F : Set X) : Prop :=
  IsClosed F ∧ IsNowhereDense F ∧
    ∀ A : Set X, IsRegularClosedSetIn A F → A.Nonempty → IsMaximalNowhereDenseSet A
/-- Unfolding equation for `IsHomogeneousMaximalNowhereDenseSet`. -/
theorem isHomogeneousMaximalNowhereDenseSet_def (F : Set X) :
    IsHomogeneousMaximalNowhereDenseSet F =
      (IsClosed F ∧ IsNowhereDense F ∧
        ∀ A : Set X, IsRegularClosedSetIn A F → A.Nonempty → IsMaximalNowhereDenseSet A) := by rfl
/-- Characterization of `IsHomogeneousMaximalNowhereDenseSet F`. -/
theorem isHomogeneousMaximalNowhereDenseSet_iff {F : Set X} :
    IsHomogeneousMaximalNowhereDenseSet F ↔
      IsClosed F ∧ IsNowhereDense F ∧
        ∀ A : Set X, IsRegularClosedSetIn A F → A.Nonempty → IsMaximalNowhereDenseSet A := by rfl
/-- Every homogeneous maximal nowhere dense subset is closed. -/
theorem IsHomogeneousMaximalNowhereDenseSet.isClosed {F : Set X}
    (hF : IsHomogeneousMaximalNowhereDenseSet F) : IsClosed F := hF.1
/-- Every homogeneous maximal nowhere dense subset is nowhere dense. -/
theorem IsHomogeneousMaximalNowhereDenseSet.isNowhereDense {F : Set X}
    (hF : IsHomogeneousMaximalNowhereDenseSet F) : IsNowhereDense F := hF.2.1
/-- The empty subset `∅ : Set X` is vacuously homogeneous maximal nowhere dense. -/
@[simp] theorem isHomogeneousMaximalNowhereDenseSet_empty :
    IsHomogeneousMaximalNowhereDenseSet (∅ : Set X) :=
  ⟨isClosed_empty, isNowhereDense_empty, fun _ hA hne ↦
    False.elim (Set.not_nonempty_empty (Set.subset_empty_iff.mp hA.subset ▸ hne))⟩
/-- Every nonempty homogeneous maximal nowhere dense subset is maximal nowhere dense. -/
theorem IsHomogeneousMaximalNowhereDenseSet.isMaximalNowhereDenseSet {F : Set X}
    (hF : IsHomogeneousMaximalNowhereDenseSet F) (hF_ne : F.Nonempty) :
    IsMaximalNowhereDenseSet F :=
  hF.2.2 F (isRegularClosedSetIn_self F) hF_ne
/-- For any subset `F : Set X` and open set `U : Set X`, `inducedSublocale (closure (F ∩ U) ∩ F)`
equals `closureIn (inducedSublocale F) (inducedSublocale F ⊓ Sublocale.openSublocale ⟨U, hU⟩)`. -/
theorem inducedSublocale_closure_inter_self_of_isOpen (F : Set X) {U : Set X} (hU : IsOpen U) :
    inducedSublocale (closure (F ∩ U) ∩ F) =
      closureIn (inducedSublocale F)
        (inducedSublocale F ⊓ Sublocale.openSublocale ⟨U, hU⟩) := by
  rw [Set.inter_comm (closure (F ∩ U)) F,
    inducedSublocale_inter_of_isClosed_right F isClosed_closure,
    ← closure_inducedSublocale, inducedSublocale_inter_of_isOpen_right F hU,
    inducedSublocale_of_isOpen hU, closureIn_apply]

end SpatialHomogeneousMaximalNowhereDense

section SpatialConservativityTDSpace
variable {X : Type*} [TopologicalSpace X] [TDSpace X]

/-- On a `TDSpace`, if `inducedSublocale F` is complemented in
`Sublocale (TopologicalSpace.Opens X)`, then `U ∩ F` is `K`-nowhere dense
(`IsNowhereDenseSetIn (U ∩ F) K`) if and only if `inducedSublocale U ⊓ inducedSublocale F` is
`inducedSublocale K`-nowhere dense. -/
theorem isNowhereDenseSetIn_inter_iff_inducedSublocale {U F K : Set X}
    (hF : IsComplementedSublocale (inducedSublocale F)) :
    IsNowhereDenseSetIn (U ∩ F) K ↔
      IsNowhereDenseIn (inducedSublocale U ⊓ inducedSublocale F) (inducedSublocale K) := by
  rw [isNowhereDenseSetIn_iff_isNowhereDenseIn_inducedSublocale,
    inducedSublocale_inter_of_isCompl U (isComplementedSublocale_iff.mp hF)]
/-- Subspace-preimage form of `isNowhereDenseSetIn_inter_iff_inducedSublocale` under the explicit
containment `U ∩ F ⊆ K`. -/
theorem isNowhereDense_preimage_inter_iff_inducedSublocale {U F K : Set X}
    (hF : IsComplementedSublocale (inducedSublocale F)) (hUK : U ∩ F ⊆ K) :
    IsNowhereDense ((Subtype.val : K → X) ⁻¹' (U ∩ F)) ↔
      IsNowhereDenseIn (inducedSublocale U ⊓ inducedSublocale F) (inducedSublocale K) := by
  rw [← isNowhereDenseSetIn_inter_iff_inducedSublocale hF, isNowhereDenseSetIn_iff,
    and_iff_right hUK]
/-- On a `TDSpace`, when `inducedSublocale F` is complemented in
`Sublocale (TopologicalSpace.Opens X)`, `A = closure (F ∩ U) ∩ F` holds if and only if
`inducedSublocale A = (inducedSublocale F ⊓ inducedSublocale U).closure ⊓ inducedSublocale F`. -/
theorem eq_closure_inter_iff_inducedSublocale {A F U : Set X}
    (hF : IsComplementedSublocale (inducedSublocale F)) :
    A = closure (F ∩ U) ∩ F ↔
      inducedSublocale A =
        (inducedSublocale F ⊓ inducedSublocale U).closure ⊓ inducedSublocale F := by
  have hFc : IsCompl (inducedSublocale F) (￢inducedSublocale F) :=
    isComplementedSublocale_iff.mp hF
  rw [← inducedSublocale_injective.eq_iff, inducedSublocale_inter_of_isCompl _ hFc,
    ← closure_inducedSublocale, inducedSublocale_inter_of_isCompl_left hFc U]
/-- `closureIn` form of `eq_closure_inter_iff_inducedSublocale` on a `TDSpace`. -/
theorem eq_closure_inter_iff_inducedSublocale_closureIn {A F U : Set X}
    (hF : IsComplementedSublocale (inducedSublocale F)) :
    A = closure (F ∩ U) ∩ F ↔
      inducedSublocale A =
        closureIn (inducedSublocale F) (inducedSublocale F ⊓ inducedSublocale U) := by
  rw [eq_closure_inter_iff_inducedSublocale hF, closureIn_apply, inf_comm]
/-- On a `TDSpace`, a subset `A : Set X` is `F`-regular-closed (`IsRegularClosedSetIn A F`) if and
only if `inducedSublocale A` is `inducedSublocale F`-regular-closed
(`IsRegularClosedIn (inducedSublocale A) (inducedSublocale F)`). -/
theorem isRegularClosedSetIn_iff_isRegularClosedIn_inducedSublocale {A F : Set X} :
    IsRegularClosedSetIn A F ↔ IsRegularClosedIn (inducedSublocale A) (inducedSublocale F) where
  mp := by
    rintro ⟨-, U, hU, rfl⟩
    rw [inducedSublocale_closure_inter_self_of_isOpen F hU, closureIn_apply]
    exact isRegularClosedIn_iff_exists.mpr ⟨⟨U, hU⟩, rfl⟩
  mpr h := by
    obtain ⟨⟨U, hU⟩, h_eq⟩ := isRegularClosedIn_iff_exists.mp h
    rw [← closureIn_apply, ← inducedSublocale_closure_inter_self_of_isOpen F hU] at h_eq
    exact isRegularClosedSetIn_iff_exists_isOpen.mpr ⟨U, hU, inducedSublocale_injective h_eq⟩
/-- On a `TDSpace`, a subset `F : Set X` is closed in `X` if and only if `inducedSublocale F` is a
closed sublocale of `TopologicalSpace.Opens X`. -/
theorem isClosed_iff_isClosedSublocale_inducedSublocale {F : Set X} :
    IsClosed F ↔ IsClosedSublocale (inducedSublocale F) where
  mp hF := isClosedSublocale_iff.mpr ⟨⟨Fᶜ, hF.isOpen_compl⟩, inducedSublocale_of_isClosed hF⟩
  mpr h := by
    obtain ⟨Uo, h_eq⟩ := isClosedSublocale_iff.mp h
    let K : Set X := (Uo : Set X)ᶜ
    have hK_cl : IsClosed K := Uo.isOpen.isClosed_compl
    have hU : (⟨Kᶜ, hK_cl.isOpen_compl⟩ : TopologicalSpace.Opens X) = Uo := by ext x; simp [K]
    have hK_eq : inducedSublocale K = Sublocale.closedSublocale Uo := by
      rw [inducedSublocale_of_isClosed hK_cl, hU]
    exact (inducedSublocale_injective (h_eq.trans hK_eq.symm)) ▸ hK_cl
/-- Conservativity of homogeneous maximal nowhere density on a `TDSpace`: a subset `F : Set X` is
homogeneous maximal nowhere dense in `X` if and only if `inducedSublocale F` is homogeneous maximal
nowhere dense in `TopologicalSpace.Opens X`. -/
theorem isHomogeneousMaximalNowhereDenseSet_iff_inducedSublocale {F : Set X} :
    IsHomogeneousMaximalNowhereDenseSet F ↔
      IsHomogeneousMaximalNowhereDense (inducedSublocale F) := by
  rw [isHomogeneousMaximalNowhereDenseSet_iff, isHomogeneousMaximalNowhereDense_iff,
    isClosed_iff_isClosedSublocale_inducedSublocale,
    isNowhereDense_iff_isNowhereDenseSublocale_inducedSublocale]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h 𝒮 h𝒮 h𝒮_ne ↦ ?_, fun h A hAF hAne ↦ ?_⟩
  · obtain ⟨⟨U, hU⟩, h_eq⟩ := isRegularClosedIn_iff_exists.mp h𝒮
    let A : Set X := closure (F ∩ U) ∩ F
    have hA_rc : IsRegularClosedSetIn A F :=
      isRegularClosedSetIn_iff_exists_isOpen.mpr ⟨U, hU, rfl⟩
    have h𝒮_eq : 𝒮 = inducedSublocale A := by
      rw [h_eq, ← closureIn_apply, ← inducedSublocale_closure_inter_self_of_isOpen F hU]
    have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h_emp ↦
      h𝒮_ne (h𝒮_eq.trans (inducedSublocale_eq_bot_iff.mpr h_emp))
    rw [h𝒮_eq]
    exact isMaximalNowhereDenseSet_iff_inducedSublocale.mp (h A hA_rc hA_ne)
  · have hA_ne : inducedSublocale A ≠ ⊥ :=
      fun h_bot ↦ hAne.ne_empty (inducedSublocale_eq_bot_iff.mp h_bot)
    exact isMaximalNowhereDenseSet_iff_inducedSublocale.mpr
      (h (inducedSublocale A)
        (isRegularClosedSetIn_iff_isRegularClosedIn_inducedSublocale.mp hAF) hA_ne)

end SpatialConservativityTDSpace

section SierpinskiSpatialWitness

private lemma eq_univ_of_false_mem_sierpinski {s : Set Bool}
    (hs : @IsOpen Bool sierpinskiTopology s) (hf : false ∈ s) : s = Set.univ := by
  let _ : TopologicalSpace Bool := sierpinskiTopology
  induction hs with
  | basic t ht =>
    rw [Set.mem_singleton_iff] at ht; subst ht
    exact absurd (Set.mem_singleton_iff.mp hf) Bool.false_ne_true
  | univ => rfl
  | inter _ _ _ _ ihu ihv => rw [ihu hf.1, ihv hf.2, Set.univ_inter]
  | sUnion _ _ ih =>
    obtain ⟨t, htS, hft⟩ := hf
    exact Set.eq_univ_of_forall fun b ↦
      Set.mem_sUnion.mpr ⟨t, htS, ih t htS hft ▸ Set.mem_univ b⟩

/-- On `(Bool, sierpinskiTopology)` (a `TDSpace`), the nonempty closed singleton `{false}` is
homogeneous maximal nowhere dense, witnessing non-vacuity of `IsHomogeneousMaximalNowhereDenseSet`
and `isHomogeneousMaximalNowhereDenseSet_iff_inducedSublocale`. -/
theorem isHomogeneousMaximalNowhereDenseSet_singleton_false_sierpinski :
    @IsHomogeneousMaximalNowhereDenseSet Bool sierpinskiTopology ({false} : Set Bool) ∧
      @IsHomogeneousMaximalNowhereDense (@TopologicalSpace.Opens Bool sierpinskiTopology) _
        (@inducedSublocale Bool sierpinskiTopology ({false} : Set Bool)) := by
  let _ : TopologicalSpace Bool := sierpinskiTopology
  let _ : TDSpace Bool := tdSpace_sierpinski_bool
  have htrue_open : IsOpen ({true} : Set Bool) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _)
  have hfalse_eq : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  have hfalse_cl : IsClosed ({false} : Set Bool) := hfalse_eq ▸ htrue_open.isClosed_compl
  have hfalse_nd : IsNowhereDense ({false} : Set Bool) := by
    rw [IsNowhereDense, hfalse_cl.closure_eq, Set.eq_empty_iff_forall_notMem]
    intro b hb
    have hbf : b = false := Set.mem_singleton_iff.mp (interior_subset hb)
    have huniv : interior ({false} : Set Bool) = Set.univ :=
      eq_univ_of_false_mem_sierpinski isOpen_interior (hbf ▸ hb)
    have htr : true ∈ ({false} : Set Bool) := interior_subset (huniv ▸ Set.mem_univ true)
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp htr).symm
  have hfalse_mnd : IsMaximalNowhereDenseSet ({false} : Set Bool) := by
    rw [isMaximalNowhereDenseSet_iff]
    refine ⟨hfalse_nd, fun ⟨K, hK_nd, hFK⟩ ↦ ?_⟩
    have hfK : false ∈ K := hFK.subset (Set.mem_singleton false)
    by_cases htK : true ∈ K
    · have hK_univ : K = Set.univ := by ext b; cases b <;> simp [hfK, htK]
      rw [hK_univ, IsNowhereDense, closure_univ, interior_univ] at hK_nd
      exact Set.univ_nonempty.ne_empty hK_nd
    · have hK_eq : K = {false} := by ext b; cases b <;> simp [hfK, htK]
      rw [hK_eq, isNowhereDenseSetIn_self_iff] at hFK
      exact (Set.singleton_nonempty false).ne_empty hFK
  have hset : IsHomogeneousMaximalNowhereDenseSet ({false} : Set Bool) := by
    refine ⟨hfalse_cl, hfalse_nd, fun A hAF ⟨b, hbA⟩ ↦ ?_⟩
    have hA_eq : A = {false} := Set.Subset.antisymm hAF.subset
      (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hAF.subset hbA)) ▸ hbA))
    rwa [hA_eq]
  exact ⟨hset, isHomogeneousMaximalNowhereDenseSet_iff_inducedSublocale.mp hset⟩

end SierpinskiSpatialWitness

/-! ### Regular-closed heredity and implication to maximal nowhere density -/

section HeredityAndMaximality
variable {L : Type*} [Order.Frame L]

/-- Up-to-containment transitivity of relative regular-closedness: if `A` is `F`-regular-closed and
`N` is a non-void `A`-regular-closed sublocale, then `N` contains a non-void `F`-regular-closed
sublocale `C`. -/
theorem exists_isRegularClosedIn_ne_bot_le_of_trans {F A N : Sublocale L}
    (hAF : IsRegularClosedIn A F) (hNA : IsRegularClosedIn N A) (hN_ne : N ≠ ⊥) :
    ∃ C : Sublocale L, IsRegularClosedIn C F ∧ C ≠ ⊥ ∧ C ≤ N := by
  obtain ⟨x, rfl⟩ := isRegularClosedIn_iff_exists.mp hAF
  obtain ⟨y, rfl⟩ := isRegularClosedIn_iff_exists.mp hNA
  set A₀ : Sublocale L := F ⊓ (F ⊓ Sublocale.openSublocale x).closure
  set C : Sublocale L := F ⊓ (F ⊓ Sublocale.openSublocale (x ⊓ y)).closure
  have hxy : F ⊓ Sublocale.openSublocale (x ⊓ y) =
      (F ⊓ Sublocale.openSublocale x) ⊓ Sublocale.openSublocale y := by
    rw [Sublocale.openSublocale_inf, inf_assoc]
  have hC_rc : IsRegularClosedIn C F := isRegularClosedIn_iff_exists.mpr ⟨x ⊓ y, rfl⟩
  have hC_le_A₀ : C ≤ A₀ := inf_le_inf_left F (Sublocale.closure_mono (hxy ▸ inf_le_left))
  have hC_le_cl : (F ⊓ Sublocale.openSublocale (x ⊓ y)).closure ≤
      (A₀ ⊓ Sublocale.openSublocale y).closure :=
    Sublocale.closure_mono (hxy ▸ inf_le_inf_right (Sublocale.openSublocale y)
      (le_inf inf_le_left (Sublocale.le_closure _)))
  have hC_le_N : C ≤ A₀ ⊓ (A₀ ⊓ Sublocale.openSublocale y).closure :=
    le_inf hC_le_A₀ (inf_le_right.trans hC_le_cl)
  have hC_ne : C ≠ ⊥ := by
    intro hC_bot
    have hW_bot : Sublocale.openSublocale y ⊓ (F ⊓ Sublocale.openSublocale x) = ⊥ := by
      rw [inf_comm, ← hxy]
      exact le_bot_iff.mp ((le_inf inf_le_left (Sublocale.le_closure _)).trans_eq hC_bot)
    have hcl_bot : Sublocale.openSublocale y ⊓ (F ⊓ Sublocale.openSublocale x).closure = ⊥ :=
      (isOpenSublocale_openSublocale y).inf_closure_eq_bot hW_bot
    have hA₀y_bot : A₀ ⊓ Sublocale.openSublocale y = ⊥ := le_bot_iff.mp <|
      (inf_le_inf_right _ inf_le_right).trans_eq (inf_comm _ (Sublocale.openSublocale y) ▸ hcl_bot)
    have hN_bot : A₀ ⊓ (A₀ ⊓ Sublocale.openSublocale y).closure = ⊥ := by
      rw [hA₀y_bot, isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot, inf_bot_eq]
    exact hN_ne hN_bot
  exact ⟨C, hC_rc, hC_ne, hC_le_N⟩
/-- Regular-closed heredity for weakly homogeneous maximal nowhere density: every `F`-regular-closed
sublocale `A` of a weakly homogeneous maximal nowhere dense sublocale `F` is weakly homogeneous
maximal nowhere dense. -/
theorem IsWeaklyHomogeneousMaximalNowhereDense.of_isRegularClosedIn {F A : Sublocale L}
    (hF : IsWeaklyHomogeneousMaximalNowhereDense F) (hAF : IsRegularClosedIn A F) :
    IsWeaklyHomogeneousMaximalNowhereDense A := by
  have hA_nd : IsNowhereDenseSublocale A := hF.isNowhereDenseSublocale.mono hAF.le
  refine isWeaklyHomogeneousMaximalNowhereDense_iff.mpr ⟨hA_nd, fun N hNA hN_ne ↦ ?_⟩
  obtain ⟨C, hCF, hC_ne, hCN⟩ := exists_isRegularClosedIn_ne_bot_le_of_trans hAF hNA hN_ne
  have hC_mnd : IsMaximalNowhereDense C :=
    (isWeaklyHomogeneousMaximalNowhereDense_iff.mp hF).2 C hCF hC_ne
  exact hC_mnd.mono_of_isNowhereDenseSublocale (hA_nd.mono hNA.le) hCN
/-- Regular-closed heredity for homogeneous maximal nowhere density: every `F`-regular-closed
sublocale `A` of a homogeneous maximal nowhere dense sublocale `F` is homogeneous maximal nowhere
dense. -/
theorem IsHomogeneousMaximalNowhereDense.of_isRegularClosedIn {F A : Sublocale L}
    (hF : IsHomogeneousMaximalNowhereDense F) (hAF : IsRegularClosedIn A F) :
    IsHomogeneousMaximalNowhereDense A :=
  isHomogeneousMaximalNowhereDense_iff_isClosed_and_weakly.mpr
    ⟨hAF.isClosedSublocaleIn.isClosedSublocale hF.isClosedSublocale,
      hF.isWeaklyHomogeneousMaximalNowhereDense.of_isRegularClosedIn hAF⟩
/-- Every non-void weakly homogeneous maximal nowhere dense sublocale is maximal nowhere dense. -/
theorem IsWeaklyHomogeneousMaximalNowhereDense.isMaximalNowhereDense {F : Sublocale L}
    (hF : IsWeaklyHomogeneousMaximalNowhereDense F) (hF_ne : F ≠ ⊥) :
    IsMaximalNowhereDense F :=
  (isWeaklyHomogeneousMaximalNowhereDense_iff.mp hF).2 F (isRegularClosedIn_self F) hF_ne
/-- Every non-void homogeneous maximal nowhere dense sublocale is maximal nowhere dense. -/
theorem IsHomogeneousMaximalNowhereDense.isMaximalNowhereDense {F : Sublocale L}
    (hF : IsHomogeneousMaximalNowhereDense F) (hF_ne : F ≠ ⊥) :
    IsMaximalNowhereDense F :=
  hF.isWeaklyHomogeneousMaximalNowhereDense.isMaximalNowhereDense hF_ne
/-- Non-void `F`-regular-closed sublocales of a homogeneous maximal nowhere dense sublocale `F` are
simultaneously homogeneous maximal nowhere dense and maximal nowhere dense. -/
theorem IsHomogeneousMaximalNowhereDense.of_isRegularClosedIn_and_isMaximalNowhereDense
    {F A : Sublocale L} (hF : IsHomogeneousMaximalNowhereDense F) (hAF : IsRegularClosedIn A F)
    (hA_ne : A ≠ ⊥) :
    IsHomogeneousMaximalNowhereDense A ∧ IsMaximalNowhereDense A :=
  let hA := hF.of_isRegularClosedIn hAF
  ⟨hA, hA.isMaximalNowhereDense hA_ne⟩
/-- Counterexample on the non-Boolean frame `Fin 3` showing that `F ≠ ⊥` is essential in
`IsHomogeneousMaximalNowhereDense.isMaximalNowhereDense` and
`IsWeaklyHomogeneousMaximalNowhereDense.isMaximalNowhereDense`: the void sublocale `⊥` is both
homogeneous and weakly homogeneous maximal nowhere dense, yet not maximal nowhere dense. -/
theorem bot_isHomogeneousMaximalNowhereDense_fin_three :
    IsHomogeneousMaximalNowhereDense (⊥ : Sublocale (Fin 3)) ∧
      IsWeaklyHomogeneousMaximalNowhereDense (⊥ : Sublocale (Fin 3)) ∧
      ¬ IsMaximalNowhereDense (⊥ : Sublocale (Fin 3)) :=
  ⟨isHomogeneousMaximalNowhereDense_bot, isWeaklyHomogeneousMaximalNowhereDense_bot,
    not_isMaximalNowhereDense_bot⟩

end HeredityAndMaximality

end Papers.arxiv_2403_05508
