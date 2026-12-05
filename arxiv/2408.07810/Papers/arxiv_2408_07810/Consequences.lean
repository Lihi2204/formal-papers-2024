module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.ShiftedDuality
public import PaperLib.Combinatorics.Matroid.Threshold
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2408_07810.AlgorithmComplexity
public import Papers.arxiv_2408_07810.IsoAndBlockCounting
public import Papers.arxiv_2408_07810.MainCharacterization
public import Papers.arxiv_2408_07810.PavingAndBinaryForm
public import Papers.arxiv_2408_07810.UniformAsummability

import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Tactic.NormNum

/-!
# Consequences: Threshold Enumeration, Asymptotics, Deza–Onn Theorems, and Algorithm Summary

Formalizes the culminating consequences from Sections 1 and 6 of Ethan Partida, *Shifted and
threshold matroids* (`arXiv:2408.07810v2`, `submission.tex`,
lines 90–149 and 744–886), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Block-pattern equivalence and Table 1 terminology bridge**:
   `isThresholdBlockPattern_iff_isThreshold` and `table_terminology_equivalences`.
2. **Canonical finite ground-set isomorphism classes**: `ThresholdMatroidOn`, `ThresholdIsoClasses`,
   `PosRankShiftedMatroidOn`, `PosRankShiftedIsoClasses`, `ShiftedMatroidOn`, `ShiftedIsoClasses`,
   `equivThresholdBlockPattern`, `equivPosRankShiftedFinset`, `equivShiftedFinset`,
   `thrm_enumeration`, `card_posRankShiftedIsoClasses`, `card_shiftedIsoClasses_ground`,
   `thrm_almost`, `thrm_almost_of_ground_family`, and the sharp boundary computations
   (`isThreshold_of_isShifted_ncard_le_seven`,
   `eight_le_ncard_and_four_le_rank_of_isShifted_not_isThreshold`,
   `threshold_ratio_n14_approx_half`, `threshold_ratio_n35_lt_one_ten_thousandth`).
3. **Deza–Onn applications (`\label{thrm:DO}`, Section 6.2, L805–869)**:
   `prop_shifted_rank_le_three_isThreshold`, `prop_shifted_isPaving_isThreshold`,
   `prop_shifted_isBinary_isThreshold`, `thrm_dezaOnn_isThreshold`, and unconditional weak
   separability variants `thrm_dezaOnn_isSeparable`.
4. **End-to-end polynomial-time decision summary (`\label{thrm:polynomial}`, L871–886)**:
   `thrm_polynomial_threshold_algorithm`.

## Source correspondence

- `\label{thrm:almost}` & intro bounds (L90–98, L795–801): `thrm_almost`,
  `thrm_almost_of_ground_family`, `isThreshold_of_isShifted_ncard_le_seven`,
  `eight_le_ncard_and_four_le_rank_of_isShifted_not_isThreshold`,
  `smallest_nonThreshold_shifted_params_achieved`, `threshold_ratio_n14_approx_half`,
  `threshold_ratio_n35_lt_one_ten_thousandth`.
- `\label{thrm:enumeration}` (L100–105, L757–791): `isThresholdBlockPattern_iff_isThreshold`,
  `thrm_enumeration`.
- Table 1 `\label{tab:table}` (L135–149): `table_terminology_equivalences`.
- `\label{thrm:DO}` & Section 6.2 propositions (L805–869):
  `prop_shifted_rank_le_three_isThreshold`, `prop_shifted_rank_three_isThreshold`,
  `prop_shifted_isPaving_isThreshold`, `prop_shifted_isBinary_isThreshold`,
  `thrm_dezaOnn_isThreshold`, `thrm_dezaOnn_isSeparable`.
- `\label{thrm:polynomial}` (L871–886): `thrm_polynomial_threshold_algorithm`.
-/

public section

namespace Papers.arxiv_2408_07810

open Matroid

/-! ### Section 1: Threshold Block Pattern Equivalence and Table 1 -/

/-- For any `n : ℕ` and `T : Finset (Fin n)`, `T` satisfies the seven-case threshold block-gap
pattern `IsThresholdBlockPattern T` if and only if `Matroid.lowerSchubertMatroid T` is
threshold. -/
theorem isThresholdBlockPattern_iff_isThreshold {n : ℕ} (T : Finset (Fin n)) :
    IsThresholdBlockPattern T ↔ (Matroid.lowerSchubertMatroid T).IsThreshold := by
  let M := Matroid.lowerSchubertMatroid T
  have hM : M.IsShifted := Matroid.isShifted_lowerSchubertMatroid T
  have _ : M.Finite := Matroid.finite_of_isShifted hM
  have hcol : (M ／ M.coloops).IsIso
      (Matroid.lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)) :=
    (Matroid.isIso_refl M).contract_coloops_lowerSchubertMatroid
  rw [isThresholdBlockPattern_iff_reducedColoopShift]
  constructor
  · rintro ⟨hTne, hcond⟩
    have hk : 0 < M.rank := by
      rw [Matroid.lowerSchubertMatroid_rank]; exact hTne.card_pos
    refine (main_characterization_iff M hk hM hcol).mpr ?_
    rcases hcond with h2 | ⟨h3, hmid⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h3, by omega, hmid⟩
  · intro hth
    have hk : 0 < M.rank := hth.rank_pos
    have hTne : T.Nonempty := by
      rw [Matroid.lowerSchubertMatroid_rank] at hk
      exact Finset.card_pos.mp hk
    refine ⟨hTne, ?_⟩
    rcases (main_characterization_iff M hk hM hcol).mp hth with h2 | ⟨h3, _, hmid⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h3, hmid⟩

/-- Summary of Table 1 (`\label{tab:table}`, `submission.tex`, L135–149) linking Partida's
terminology with Deza–Onn's terminology for positive-rank finite matroids: threshold coincides
with separable, shifted coincides with the mutual basis-swap condition
("not exchangeable"), and threshold coincides with `2`-uniform asummable. -/
theorem table_terminology_equivalences {α : Type*} (M : Matroid α) [M.Finite]
    (hk : 0 < M.rank) :
    (M.IsThreshold ↔ M.IsSeparable) ∧
      (M.IsShifted ↔ ∀ B₁ B₂ : Set α, M.IsBase B₁ → M.IsBase B₂ →
        ∀ b₁ ∈ B₁ \ B₂, ∀ b₂ ∈ B₂ \ B₁,
          M.IsBase (insert b₂ (B₁ \ {b₁})) ∨ M.IsBase (insert b₁ (B₂ \ {b₂}))) ∧
      (M.IsThreshold ↔ M.IsUniformAsummable 2) :=
  ⟨isThreshold_iff_isSeparable_of_rank_pos hk,
    isShifted_iff_forall_isBase_swap M,
    threshold_iff_twoUniformAsummable M hk⟩

/-! ### Section 2: Isomorphism Classes on Finite Ground Sets, Enumeration, and Asymptotics -/

/-- A threshold matroid with ground set equal to `E`. -/
@[ext]
structure ThresholdMatroidOn {α : Type*} (E : Set α) where
  /-- Underlying matroid on `α`. -/
  matroid : Matroid α
  /-- Ground set equality `matroid.E = E`. -/
  ground_eq : matroid.E = E
  /-- Threshold witness property. -/
  isThreshold : matroid.IsThreshold

/-- A positive-rank shifted matroid with ground set equal to `E` (`T ≠ ∅` in Partida's
convention, L84 and L800). -/
@[ext]
structure PosRankShiftedMatroidOn {α : Type*} (E : Set α) where
  /-- Underlying matroid on `α`. -/
  matroid : Matroid α
  /-- Ground set equality `matroid.E = E`. -/
  ground_eq : matroid.E = E
  /-- Shiftedness property. -/
  isShifted : matroid.IsShifted
  /-- Strict positivity of rank (`T.Nonempty`). -/
  rank_pos : 0 < matroid.rank

/-- A shifted matroid (allowing rank `0`) with ground set equal to `E`. -/
@[ext]
structure ShiftedMatroidOn {α : Type*} (E : Set α) where
  /-- Underlying matroid on `α`. -/
  matroid : Matroid α
  /-- Ground set equality `matroid.E = E`. -/
  ground_eq : matroid.E = E
  /-- Shiftedness property. -/
  isShifted : matroid.IsShifted

/-- Matroid isomorphism equivalence relation on `ThresholdMatroidOn E`. -/
def thresholdIsoSetoid {α : Type*} (E : Set α) : Setoid (ThresholdMatroidOn E) where
  r M N := M.matroid.IsIso N.matroid
  iseqv :=
    ⟨fun M ↦ Matroid.isIso_refl M.matroid,
     fun h ↦ h.symm,
     fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Isomorphism classes of threshold matroids on ground set `E`. -/
abbrev ThresholdIsoClasses {α : Type*} (E : Set α) : Type _ :=
  Quotient (thresholdIsoSetoid E)

/-- Matroid isomorphism equivalence relation on `PosRankShiftedMatroidOn E`. -/
def posRankShiftedIsoSetoid {α : Type*} (E : Set α) : Setoid (PosRankShiftedMatroidOn E) where
  r M N := M.matroid.IsIso N.matroid
  iseqv :=
    ⟨fun M ↦ Matroid.isIso_refl M.matroid,
     fun h ↦ h.symm,
     fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Isomorphism classes of positive-rank shifted matroids on ground set `E`. -/
abbrev PosRankShiftedIsoClasses {α : Type*} (E : Set α) : Type _ :=
  Quotient (posRankShiftedIsoSetoid E)

/-- Matroid isomorphism equivalence relation on `ShiftedMatroidOn E`. -/
def shiftedIsoSetoid {α : Type*} (E : Set α) : Setoid (ShiftedMatroidOn E) where
  r M N := M.matroid.IsIso N.matroid
  iseqv :=
    ⟨fun M ↦ Matroid.isIso_refl M.matroid,
     fun h ↦ h.symm,
     fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Isomorphism classes of all shifted matroids (including rank `0`) on ground set `E`. -/
abbrev ShiftedIsoClasses {α : Type*} (E : Set α) : Type _ :=
  Quotient (shiftedIsoSetoid E)

private def setOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def transportLowerSchubert {α : Type*} {E : Set α} {n : ℕ} (φ : Fin n ≃ E)
    (T : Finset (Fin n)) : Matroid α :=
  (Matroid.lowerSchubertMatroid T).mapSetEquiv
    ((setOfEq (Matroid.lowerSchubertMatroid_ground T)).trans
      ((Equiv.Set.univ (Fin n)).trans φ))

private lemma transportLowerSchubert_ground {α : Type*} {E : Set α} {n : ℕ} (φ : Fin n ≃ E)
    (T : Finset (Fin n)) : (transportLowerSchubert φ T).E = E :=
  rfl

private lemma lowerSchubertMatroid_iso_transport {α : Type*} {E : Set α} {n : ℕ} (φ : Fin n ≃ E)
    (T : Finset (Fin n)) :
    (Matroid.lowerSchubertMatroid T).IsIso (transportLowerSchubert φ T) := by
  let e : (Matroid.lowerSchubertMatroid T).E ≃ E :=
    (setOfEq (Matroid.lowerSchubertMatroid_ground T)).trans
      ((Equiv.Set.univ (Fin n)).trans φ)
  have hNE : (transportLowerSchubert φ T).E = E := transportLowerSchubert_ground φ T
  let f : (Matroid.lowerSchubertMatroid T).E ≃ (transportLowerSchubert φ T).E :=
    e.trans (setOfEq hNE.symm)
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  change (Matroid.lowerSchubertMatroid T).Indep ((↑) '' I) ↔
    ((Matroid.lowerSchubertMatroid T).mapSetEquiv e).Indep ((↑) '' (f '' I))
  rw [Matroid.mapSetEquiv_indep_iff]
  have hsub : (↑) '' (f '' I) ⊆ E := by
    rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact Set.mem_of_mem_of_subset hy hNE.subset
  have himg : e.symm '' (Subtype.val ⁻¹' ((↑) '' (f '' I))) = I := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨z, ⟨w, hwI, rfl⟩, hyz⟩, hwx⟩
      have hfz : ((f w : (transportLowerSchubert φ T).E) : α) = (e w : α) := rfl
      have hex : (e x : α) = (e w : α) := by
        have hsym := congrArg (fun a : (Matroid.lowerSchubertMatroid T).E ↦ (e a : α)) hwx
        have h1 : (e (e.symm ⟨y, hy⟩) : α) = y := congrArg Subtype.val (e.apply_symm_apply _)
        exact hsym.symm.trans (h1.trans (hyz.symm.trans hfz))
      have heq : x = w := e.injective (Subtype.ext hex)
      exact heq ▸ hwI
    · intro hxI
      have heE : (e x : α) ∈ E := (e x).2
      refine ⟨⟨e x, heE⟩, ⟨f x, ⟨x, hxI, rfl⟩, rfl⟩, e.symm_apply_apply x⟩
  rw [himg]
  exact ⟨fun h ↦ ⟨h, hsub⟩, fun h ↦ h.1⟩

private noncomputable def equivFinOfNcard {α : Type*} {E : Set α} (hE : E.Finite) {n : ℕ}
    (hn : E.ncard = n) : Fin n ≃ E :=
  have _ : Finite E := hE.to_subtype
  (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hn])).symm

private noncomputable def shiftedRep {α : Type*} {n : ℕ} (M : Matroid α)
    (hM : M.IsShifted) (hn : M.E.ncard = n) : Finset (Fin n) :=
  Classical.choose (existsUnique_lowerSchubertMatroid_iso_of_isShifted hM hn)

private lemma shiftedRep_iso {α : Type*} {n : ℕ} {M : Matroid α}
    (hM : M.IsShifted) (hn : M.E.ncard = n) :
    M.IsIso (Matroid.lowerSchubertMatroid (shiftedRep M hM hn)) :=
  (Classical.choose_spec (existsUnique_lowerSchubertMatroid_iso_of_isShifted hM hn)).1

private lemma shiftedRep_eq_of_isIso {α : Type*} {n : ℕ} {M₁ M₂ : Matroid α}
    (h₁ : M₁.IsShifted) (h₂ : M₂.IsShifted)
    (hn₁ : M₁.E.ncard = n) (hn₂ : M₂.E.ncard = n) (hiso : M₁.IsIso M₂) :
    shiftedRep M₁ h₁ hn₁ = shiftedRep M₂ h₂ hn₂ :=
  (lowerSchubertMatroid_isIso_iff_eq _ _).mp
    ((shiftedRep_iso h₁ hn₁).symm.trans (hiso.trans (shiftedRep_iso h₂ hn₂)))

/-- Canonical bijection between isomorphism classes of positive-rank shifted matroids on a finite
ground set `E` of size `n` and nonempty defining bases `T : Finset (Fin n)`. -/
noncomputable def equivPosRankShiftedFinset {α : Type*} {E : Set α} (hE : E.Finite) {n : ℕ}
    (hn : E.ncard = n) : PosRankShiftedIsoClasses E ≃ { T : Finset (Fin n) // T.Nonempty } :=
  let φ := equivFinOfNcard hE hn
  { toFun := Quotient.lift
      (fun M ↦
        have hnc : M.matroid.E.ncard = n := by rw [M.ground_eq, hn]
        ⟨shiftedRep M.matroid M.isShifted hnc, by
          have hiso := shiftedRep_iso M.isShifted hnc
          obtain ⟨e⟩ := hiso
          have hrk :
              0 < (Matroid.lowerSchubertMatroid (shiftedRep M.matroid M.isShifted hnc)).rank :=
            e.rank_eq ▸ M.rank_pos
          rw [Matroid.lowerSchubertMatroid_rank] at hrk
          exact Finset.card_pos.mp hrk⟩)
      fun M₁ M₂ h ↦ Subtype.ext (shiftedRep_eq_of_isIso
        M₁.isShifted M₂.isShifted (by rw [M₁.ground_eq, hn]) (by rw [M₂.ground_eq, hn]) h)
    invFun := fun T ↦ Quotient.mk (posRankShiftedIsoSetoid E)
      { matroid := transportLowerSchubert φ T.1
        ground_eq := transportLowerSchubert_ground φ T.1
        isShifted :=
          ((lowerSchubertMatroid_iso_transport φ T.1).isShifted_iff).mp
            (Matroid.isShifted_lowerSchubertMatroid T.1)
        rank_pos := by
          obtain ⟨e⟩ := lowerSchubertMatroid_iso_transport φ T.1
          rw [← e.rank_eq, Matroid.lowerSchubertMatroid_rank]
          exact T.2.card_pos }
    left_inv := fun q ↦ Quotient.inductionOn q fun M ↦ Quotient.sound (by
      exact ((shiftedRep_iso M.isShifted (by rw [M.ground_eq, hn])).trans
        (lowerSchubertMatroid_iso_transport φ _)).symm)
    right_inv := fun T ↦ Subtype.ext (by
      let M := transportLowerSchubert φ T.1
      have hM : M.IsShifted :=
        ((lowerSchubertMatroid_iso_transport φ T.1).isShifted_iff).mp
          (Matroid.isShifted_lowerSchubertMatroid T.1)
      have hnc : M.E.ncard = n := by rw [transportLowerSchubert_ground, hn]
      exact (lowerSchubertMatroid_isIso_iff_eq _ _).mp
        ((shiftedRep_iso hM hnc).symm.trans (lowerSchubertMatroid_iso_transport φ T.1).symm)) }

/-- Canonical bijection between isomorphism classes of threshold matroids on a finite ground set
`E` of size `n` and threshold block-pattern subsets `T : Finset (Fin n)`. -/
noncomputable def equivThresholdBlockPattern {α : Type*} {E : Set α} (hE : E.Finite) {n : ℕ}
    (hn : E.ncard = n) :
    ThresholdIsoClasses E ≃ { T : Finset (Fin n) // IsThresholdBlockPattern T } :=
  let φ := equivFinOfNcard hE hn
  { toFun := Quotient.lift
      (fun M ↦
        have _ : M.matroid.Finite := ⟨M.ground_eq.symm ▸ hE⟩
        have hMsh : M.matroid.IsShifted := isShifted_of_isThreshold M.isThreshold
        have hnc : M.matroid.E.ncard = n := by rw [M.ground_eq, hn]
        ⟨shiftedRep M.matroid hMsh hnc,
          (isThresholdBlockPattern_iff_isThreshold _).mpr
            ((shiftedRep_iso hMsh hnc).isThreshold_iff.mp M.isThreshold)⟩)
      fun M₁ M₂ h ↦ by
        have _ : M₁.matroid.Finite := ⟨M₁.ground_eq.symm ▸ hE⟩
        have _ : M₂.matroid.Finite := ⟨M₂.ground_eq.symm ▸ hE⟩
        exact Subtype.ext (shiftedRep_eq_of_isIso
          (isShifted_of_isThreshold M₁.isThreshold) (isShifted_of_isThreshold M₂.isThreshold)
          (by rw [M₁.ground_eq, hn]) (by rw [M₂.ground_eq, hn]) h)
    invFun := fun T ↦ Quotient.mk (thresholdIsoSetoid E)
      { matroid := transportLowerSchubert φ T.1
        ground_eq := transportLowerSchubert_ground φ T.1
        isThreshold :=
          ((lowerSchubertMatroid_iso_transport φ T.1).isThreshold_iff).mp
            ((isThresholdBlockPattern_iff_isThreshold T.1).mp T.2) }
    left_inv := fun q ↦ Quotient.inductionOn q fun M ↦ Quotient.sound (by
      have _ : M.matroid.Finite := ⟨M.ground_eq.symm ▸ hE⟩
      exact ((shiftedRep_iso (isShifted_of_isThreshold M.isThreshold)
        (by rw [M.ground_eq, hn])).trans (lowerSchubertMatroid_iso_transport φ _)).symm)
    right_inv := fun T ↦ Subtype.ext (by
      let M := transportLowerSchubert φ T.1
      have _ : M.Finite := ⟨(transportLowerSchubert_ground φ T.1).symm ▸ hE⟩
      have hth : M.IsThreshold :=
        ((lowerSchubertMatroid_iso_transport φ T.1).isThreshold_iff).mp
          ((isThresholdBlockPattern_iff_isThreshold T.1).mp T.2)
      have hnc : M.E.ncard = n := by rw [transportLowerSchubert_ground, hn]
      exact (lowerSchubertMatroid_isIso_iff_eq _ _).mp
        ((shiftedRep_iso (isShifted_of_isThreshold hth) hnc).symm.trans
          (lowerSchubertMatroid_iso_transport φ T.1).symm)) }

/-- Canonical bijection between isomorphism classes of all shifted matroids (including rank `0`)
on a finite ground set `E` of size `n` and subsets `T : Finset (Fin n)`. -/
noncomputable def equivShiftedFinset {α : Type*} {E : Set α} (hE : E.Finite) {n : ℕ}
    (hn : E.ncard = n) : ShiftedIsoClasses E ≃ Finset (Fin n) :=
  let φ := equivFinOfNcard hE hn
  { toFun := Quotient.lift
      (fun M ↦
        shiftedRep M.matroid M.isShifted (by rw [M.ground_eq, hn]))
      fun M₁ M₂ h ↦ shiftedRep_eq_of_isIso
        M₁.isShifted M₂.isShifted
        (by rw [M₁.ground_eq, hn]) (by rw [M₂.ground_eq, hn]) h
    invFun := fun T ↦ Quotient.mk (shiftedIsoSetoid E)
      { matroid := transportLowerSchubert φ T
        ground_eq := transportLowerSchubert_ground φ T
        isShifted :=
          ((lowerSchubertMatroid_iso_transport φ T).isShifted_iff).mp
            (Matroid.isShifted_lowerSchubertMatroid T) }
    left_inv := fun q ↦ Quotient.inductionOn q fun M ↦ Quotient.sound (by
      have _ : M.matroid.Finite := ⟨M.ground_eq.symm ▸ hE⟩
      exact ((shiftedRep_iso M.isShifted (by rw [M.ground_eq, hn])).trans
        (lowerSchubertMatroid_iso_transport φ _)).symm)
    right_inv := fun T ↦ by
      let M := transportLowerSchubert φ T
      have _ : M.Finite := ⟨(transportLowerSchubert_ground φ T).symm ▸ hE⟩
      have hM : M.IsShifted :=
        ((lowerSchubertMatroid_iso_transport φ T).isShifted_iff).mp
          (Matroid.isShifted_lowerSchubertMatroid T)
      have hnc : M.E.ncard = n := by rw [transportLowerSchubert_ground, hn]
      exact (lowerSchubertMatroid_isIso_iff_eq _ _).mp
        ((shiftedRep_iso hM hnc).symm.trans (lowerSchubertMatroid_iso_transport φ T).symm) }

/-- **Exact enumeration of threshold matroid isomorphism classes**:
on any finite ground set `E` of cardinality `n`, the number of isomorphism classes of threshold
matroids is $\binom{n+1}{2} + \binom{n+1}{4} + \binom{n+1}{6} + \binom{n-1}{6}$. -/
theorem thrm_enumeration {α : Type*} {E : Set α} (hE : E.Finite) {n : ℕ} (hn : E.ncard = n) :
    Nat.card (ThresholdIsoClasses E) =
      Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose (n + 1) 6 +
        Nat.choose (n - 1) 6 := by
  rw [Nat.card_congr (equivThresholdBlockPattern hE hn), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact card_isThresholdBlockPattern n

/-- Exact count of isomorphism classes of positive-rank shifted matroids on a finite ground set
`E` of size `n` (`2 ^ n - 1`, matching `submission.tex`, L800). -/
theorem card_posRankShiftedIsoClasses {α : Type*} {E : Set α} (hE : E.Finite) {n : ℕ}
    (hn : E.ncard = n) :
    Nat.card (PosRankShiftedIsoClasses E) = 2 ^ n - 1 := by
  rw [Nat.card_congr (equivPosRankShiftedFinset hE hn), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact card_shifted_isoClasses n

/-- Exact count of isomorphism classes of all shifted matroids (including rank `0`) on a finite
ground set `E` of size `n` (`2 ^ n`). -/
theorem card_shiftedIsoClasses_ground {α : Type*} {E : Set α} (hE : E.Finite) {n : ℕ}
    (hn : E.ncard = n) :
    Nat.card (ShiftedIsoClasses E) = 2 ^ n := by
  rw [Nat.card_congr (equivShiftedFinset hE hn), Nat.card_eq_fintype_card, Fintype.card_finset,
    Fintype.card_fin]

/-- **Theorem `\label{thrm:almost}`** (ground sets `Fin n`): almost all shifted matroids are not
threshold. -/
theorem thrm_almost :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin n))) : ℝ) /
          (Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin n))) : ℝ))
      Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦
      (Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin n))) : ℝ) /
        (Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin n))) : ℝ)) =
      fun n : ℕ ↦
        ((Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose (n + 1) 6 +
            Nat.choose (n - 1) 6 : ℝ) / ((2 : ℝ) ^ n - 1)) := by
    funext n
    have hnc : (Set.univ : Set (Fin n)).ncard = n := by simp
    rw [thrm_enumeration Set.finite_univ hnc, card_posRankShiftedIsoClasses Set.finite_univ hnc]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    push_cast [Nat.cast_sub hpow]
    rfl
  rw [heq]
  exact tendsto_threshold_div_shifted_atTop

/-- **Theorem `\label{thrm:almost}`** for an arbitrary sequence of finite ground sets `E n` with
`(E n).ncard = n`. -/
theorem thrm_almost_of_ground_family {α : ℕ → Type*} (E : ∀ n, Set (α n))
    (hE : ∀ n, (E n).Finite) (hn : ∀ n, (E n).ncard = n) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card (ThresholdIsoClasses (E n)) : ℝ) /
          (Nat.card (PosRankShiftedIsoClasses (E n)) : ℝ))
      Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦
      (Nat.card (ThresholdIsoClasses (E n)) : ℝ) /
        (Nat.card (PosRankShiftedIsoClasses (E n)) : ℝ)) =
      (fun n : ℕ ↦
        (Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin n))) : ℝ) /
          (Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin n))) : ℝ)) := by
    funext n
    have hnc : (Set.univ : Set (Fin n)).ncard = n := by simp
    rw [thrm_enumeration (hE n) (hn n), thrm_enumeration Set.finite_univ hnc,
      card_posRankShiftedIsoClasses (hE n) (hn n),
      card_posRankShiftedIsoClasses Set.finite_univ hnc]
  rw [heq]
  exact thrm_almost

/-- **Theorem `\label{thrm:almost}`** including rank-`0` shifted matroids (`2 ^ n` denominator). -/
theorem thrm_almost_all_ranks {α : ℕ → Type*} (E : ∀ n, Set (α n))
    (hE : ∀ n, (E n).Finite) (hn : ∀ n, (E n).ncard = n) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card (ThresholdIsoClasses (E n)) : ℝ) / (Nat.card (ShiftedIsoClasses (E n)) : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    (thrm_almost_of_ground_family E hE hn)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  rw [card_shiftedIsoClasses_ground (hE n) (hn n), card_posRankShiftedIsoClasses (hE n) (hn n)]
  have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hpow2 : 2 ≤ 2 ^ n := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn1
  gcongr
  · have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub hpow1]; push_cast; rfl
    rw [hcast]
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow2
    linarith
  · exact Nat.sub_le (2 ^ n) 1

/-! ### Section 3: Deza–Onn Applications (`\label{thrm:DO}` and `\label{prop:easy}`) -/

/-- **Theorem `\label{thrm:DO}` item 1 (Deza–Onn Theorem 5.4, L817–822)**: every positive-rank
shifted matroid of rank at most `3` is threshold. -/
theorem prop_shifted_rank_le_three_isThreshold {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hk : 0 < M.rank) (hrk : M.rank ≤ 3) : M.IsThreshold := by
  obtain ⟨n, T, hiso⟩ := (Matroid.isShifted_iff M).mp hM
  have hT_card : T.card ≤ 3 := by
    obtain ⟨e⟩ := hiso
    rwa [e.rank_eq, Matroid.lowerSchubertMatroid_rank] at hrk
  have hcol := hiso.contract_coloops_lowerSchubertMatroid
  obtain ⟨hlen_le, hmid⟩ := blocks_reducedColoopShift_of_card_le_three hT_card
  obtain ⟨_, h2, h3⟩ := main_characterization M hk hM hcol
  rcases le_or_gt (blocks (FlaggedWeyl.reducedColoopShift T)).length 2 with hlen2 | hgt2
  · exact h2 hlen2
  · have hlen3 : (blocks (FlaggedWeyl.reducedColoopShift T)).length = 3 := by omega
    exact (h3 hlen3).1 (Or.inl (hmid hlen3))

/-- Exact rank-`3` form of `\label{thrm:DO}` item 1 (L817–819). -/
theorem prop_shifted_rank_three_isThreshold {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hrk : M.rank = 3) : M.IsThreshold :=
  prop_shifted_rank_le_three_isThreshold hM (by omega) hrk.le

/-- Weak separability form of `\label{thrm:DO}` item 1 (all ranks including `0`, matching
Deza–Onn's "separable" in Table 1). -/
theorem prop_shifted_rank_le_three_isSeparable {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hrk : M.rank ≤ 3) : M.IsSeparable := by
  have : M.Finite := Matroid.finite_of_isShifted hM
  rcases Nat.eq_zero_or_pos M.rank with h0 | hk
  · exact Matroid.isSeparable_of_rank_eq_zero h0
  · exact (isThreshold_iff_isSeparable_of_rank_pos hk).mp
      (prop_shifted_rank_le_three_isThreshold hM hk hrk)

/-- **Theorem `\label{thrm:DO}` item 2 (`\label{prop:easy}`, Deza–Onn Theorem 5.1, L838–844)**:
every positive-rank paving shifted matroid is threshold. -/
theorem prop_shifted_isPaving_isThreshold {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hk : 0 < M.rank) (hP : M.IsPaving) : M.IsThreshold := by
  obtain ⟨n, T, hiso⟩ := (Matroid.isShifted_iff M).mp hM
  have hTne : T.Nonempty := by
    obtain ⟨e⟩ := hiso
    have hrk : 0 < T.card := by rwa [← Matroid.lowerSchubertMatroid_rank T, ← e.rank_eq]
    exact Finset.card_pos.mp hrk
  have _ : NeZero n :=
    ⟨by obtain ⟨x, _⟩ := hTne; exact Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)⟩
  have hP_T : (Matroid.lowerSchubertMatroid T).IsPaving := by
    obtain ⟨e⟩ := hiso; exact hP.iso e
  have hlen2 := paving_implies_reducedColoopShift_le_two hTne hP_T
  exact (main_characterization M hk hM hiso.contract_coloops_lowerSchubertMatroid).2.1 hlen2

/-- Weak separability form of `\label{thrm:DO}` item 2 (all ranks including `0`). -/
theorem prop_shifted_isPaving_isSeparable {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hP : M.IsPaving) : M.IsSeparable := by
  have : M.Finite := Matroid.finite_of_isShifted hM
  rcases Nat.eq_zero_or_pos M.rank with h0 | hk
  · exact Matroid.isSeparable_of_rank_eq_zero h0
  · exact (isThreshold_iff_isSeparable_of_rank_pos hk).mp
      (prop_shifted_isPaving_isThreshold hM hk hP)

/-- **Theorem `\label{thrm:DO}` item 3 (Deza–Onn Theorem 5.5, L864–869)**: every positive-rank
binary shifted matroid is threshold. -/
theorem prop_shifted_isBinary_isThreshold {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hk : 0 < M.rank) (hB : M.IsBinary) : M.IsThreshold := by
  obtain ⟨n, T, hiso⟩ := (Matroid.isShifted_iff M).mp hM
  have hTne : T.Nonempty := by
    obtain ⟨e⟩ := hiso
    have hrk : 0 < T.card := by rwa [← Matroid.lowerSchubertMatroid_rank T, ← e.rank_eq]
    exact Finset.card_pos.mp hrk
  have _ : NeZero n :=
    ⟨by obtain ⟨x, _⟩ := hTne; exact Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)⟩
  have hB_T : (Matroid.lowerSchubertMatroid T).IsBinary := hiso.isBinary_iff.mp hB
  have hlen2 := binary_implies_reducedColoopShift_le_two hTne hB_T
  exact (main_characterization M hk hM hiso.contract_coloops_lowerSchubertMatroid).2.1 hlen2

/-- Weak separability form of `\label{thrm:DO}` item 3 (all ranks including `0`). -/
theorem prop_shifted_isBinary_isSeparable {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hB : M.IsBinary) : M.IsSeparable := by
  have : M.Finite := Matroid.finite_of_isShifted hM
  rcases Nat.eq_zero_or_pos M.rank with h0 | hk
  · exact Matroid.isSeparable_of_rank_eq_zero h0
  · exact (isThreshold_iff_isSeparable_of_rank_pos hk).mp
      (prop_shifted_isBinary_isThreshold hM hk hB)

/-- **Combined Deza–Onn theorem (`\label{thrm:DO}`, L805–813)**: every positive-rank shifted
matroid that has rank at most `3`, is paving, or is binary is threshold. -/
theorem thrm_dezaOnn_isThreshold {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hk : 0 < M.rank) :
    (M.rank ≤ 3 → M.IsThreshold) ∧
      (M.IsPaving → M.IsThreshold) ∧
      (M.IsBinary → M.IsThreshold) :=
  ⟨prop_shifted_rank_le_three_isThreshold hM hk,
    prop_shifted_isPaving_isThreshold hM hk,
    prop_shifted_isBinary_isThreshold hM hk⟩

/-- Unconditional weak-separability form of `\label{thrm:DO}` (including rank `0`). -/
theorem thrm_dezaOnn_isSeparable {α : Type*} {M : Matroid α} (hM : M.IsShifted) :
    (M.rank ≤ 3 → M.IsSeparable) ∧
      (M.IsPaving → M.IsSeparable) ∧
      (M.IsBinary → M.IsSeparable) :=
  ⟨prop_shifted_rank_le_three_isSeparable hM,
    prop_shifted_isPaving_isSeparable hM,
    prop_shifted_isBinary_isSeparable hM⟩

/-! ### Section 4: Smallest Non-Threshold Bounds and Numerical Threshold Density -/

/-- Every positive-rank shifted matroid on a ground set of cardinality at most `7` is threshold
(`submission.tex`, L96). -/
theorem isThreshold_of_isShifted_ncard_le_seven {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hk : 0 < M.rank) (hcard : M.E.ncard ≤ 7) : M.IsThreshold := by
  obtain ⟨n, T, hiso⟩ := (Matroid.isShifted_iff M).mp hM
  have hn_eq : M.E.ncard = n := by
    obtain ⟨e⟩ := hiso
    have hnc := e.ncard_image (Set.Subset.refl _)
    rw [Matroid.Iso.image_ground, Matroid.lowerSchubertMatroid_ground,
      Set.ncard_univ, Nat.card_fin] at hnc
    exact hnc.symm
  have hn7 : n ≤ 7 := hn_eq ▸ hcard
  have hTne : T.Nonempty := by
    obtain ⟨e⟩ := hiso
    have hrk : 0 < T.card := by rwa [← Matroid.lowerSchubertMatroid_rank T, ← e.rank_eq]
    exact Finset.card_pos.mp hrk
  have hsub : Finset.univ.filter (IsThresholdBlockPattern (n := n)) ⊆
      Finset.univ.filter fun S : Finset (Fin n) ↦ S.Nonempty := fun S hS ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.nonempty⟩
  have hcard_eq : (Finset.univ.filter (IsThresholdBlockPattern (n := n))).card =
      (Finset.univ.filter fun S : Finset (Fin n) ↦ S.Nonempty).card := by
    rw [card_isThresholdBlockPattern, card_shifted_isoClasses]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hTpat : IsThresholdBlockPattern T := by
    have hm : T ∈ Finset.univ.filter (IsThresholdBlockPattern (n := n)) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTne⟩
    exact (Finset.mem_filter.mp hm).2
  exact hiso.isThreshold_iff.mpr ((isThresholdBlockPattern_iff_isThreshold T).mp hTpat)

/-- Lower bounds for the smallest non-threshold shifted matroids (`submission.tex`, L96): any
non-threshold positive-rank shifted matroid has ground set size at least `8` and rank at least
`4`. -/
theorem eight_le_ncard_and_four_le_rank_of_isShifted_not_isThreshold {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) (hk : 0 < M.rank) (hnot : ¬ M.IsThreshold) :
    8 ≤ M.E.ncard ∧ 4 ≤ M.rank := by
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact hnot (isThreshold_of_isShifted_ncard_le_seven hM hk (by omega))
  · by_contra hlt; push Not at hlt
    exact hnot (prop_shifted_rank_le_three_isThreshold hM hk (by omega))

/-- Sharpness witness for `eight_le_ncard_and_four_le_rank_of_isShifted_not_isThreshold`: the
matroid `counterexample2468` (`⟨2468⟩` on `Fin 8`) achieves `E.ncard = 8` and `rank = 4`. -/
theorem smallest_nonThreshold_shifted_params_achieved :
    counterexample2468.IsShifted ∧
      ¬ counterexample2468.IsThreshold ∧
      counterexample2468.E.ncard = 8 ∧
      counterexample2468.rank = 4 :=
  ⟨isShifted_counterexample2468,
    not_isThreshold_counterexample2468,
    by rw [counterexample2468_ground, Set.ncard_univ, Nat.card_fin],
    counterexample2468_rank⟩

private lemma choose_succ_right_div (n k : ℕ) :
    Nat.choose n (k + 1) = Nat.choose n k * (n - k) / (k + 1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private lemma choose_two_eq (n : ℕ) : Nat.choose n 2 = n * (n - 1) / 2 :=
  Nat.choose_two_right n

private lemma choose_four_eq (n : ℕ) :
    Nat.choose n 4 = (n * (n - 1) / 2 * (n - 2) / 3) * (n - 3) / 4 := by
  rw [choose_succ_right_div n 3, choose_succ_right_div n 2, choose_two_eq n]

private lemma choose_six_eq (n : ℕ) :
    Nat.choose n 6 =
      ((n * (n - 1) / 2 * (n - 2) / 3) * (n - 3) / 4 * (n - 4) / 5) * (n - 5) / 6 := by
  rw [choose_succ_right_div n 5, choose_succ_right_div n 4, choose_four_eq n]

/-- On a ground set of size `14`, `8191 / 16383` of all shifted matroids are threshold, rounding
to `50.00%` (`|(100 * ratio) - 50| < 1 / 200`; `submission.tex`, L96). -/
theorem threshold_ratio_n14_approx_half :
    Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin 14))) = 8191 ∧
      Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin 14))) = 16383 ∧
      |(100 : ℝ) * ((Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin 14))) : ℝ) /
        (Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin 14))) : ℝ)) - 50| <
        (1 : ℝ) / 200 := by
  have hnc : (Set.univ : Set (Fin 14)).ncard = 14 := by simp
  have ht : Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin 14))) = 8191 := by
    rw [thrm_enumeration Set.finite_univ hnc]
    simp only [choose_two_eq, choose_four_eq, choose_six_eq]
  have hs : Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin 14))) = 16383 := by
    rw [card_posRankShiftedIsoClasses Set.finite_univ hnc]; norm_num
  refine ⟨ht, hs, ?_⟩
  rw [ht, hs]
  norm_num

/-- On a ground set of size `35`, `3352231 / 34359738367 < 1 / 10000` (less than `0.01%`) of all
shifted matroids are threshold (`submission.tex`, L96). -/
theorem threshold_ratio_n35_lt_one_ten_thousandth :
    Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin 35))) = 3352231 ∧
      Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin 35))) = 34359738367 ∧
      (Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin 35))) : ℝ) /
        (Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin 35))) : ℝ) <
        (1 : ℝ) / 10000 := by
  have hnc : (Set.univ : Set (Fin 35)).ncard = 35 := by simp
  have ht : Nat.card (ThresholdIsoClasses (Set.univ : Set (Fin 35))) = 3352231 := by
    rw [thrm_enumeration Set.finite_univ hnc]
    simp only [choose_two_eq, choose_four_eq, choose_six_eq]
  have hs : Nat.card (PosRankShiftedIsoClasses (Set.univ : Set (Fin 35))) = 34359738367 := by
    rw [card_posRankShiftedIsoClasses Set.finite_univ hnc]; norm_num
  refine ⟨ht, hs, ?_⟩
  rw [ht, hs]
  norm_num

/-! ### Section 5: End-to-End Polynomial-Time Algorithm -/

/-- **Polynomial-time recognition of threshold matroids (`\label{thrm:polynomial}`,
`submission.tex`, L871–886)**: combines exact soundness and completeness of
`thresholdMatroidAlgo`, the `O(m^2 k^2 + n log n)` step bound, and formal `Computability.InP`
membership for the bit-packed matroid threshold language. -/
theorem thrm_polynomial_threshold_algorithm :
    (∀ {n k : ℕ} (_ : 0 < k) (bases : List (Finset (Fin n))) (M : Matroid (Fin n)),
      M.E = Set.univ →
      (∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases) →
      (∀ B ∈ bases, B.card = k) →
      ((thresholdMatroidAlgo bases).1 = true ↔ M.IsThreshold) ∧
        (thresholdMatroidAlgo bases).2 ≤
          16 * (bases.length * bases.length * k * k + n * (Nat.clog 2 n + 1) + 1)) ∧
    Computability.InP
      (Computability.encodeProdList Computability.unaryUnit (id : List Bool → List Bool))
      {p : ℕ × List Bool |
        0 < p.1 ∧ 0 < p.2.length ∧ p.2.length % p.1 = 0 ∧
          ∃ M : Matroid (Fin p.1),
            M.E = Set.univ ∧
            (∀ B : Finset (Fin p.1),
              M.IsBase (B : Set (Fin p.1)) ↔ B ∈ matroidBasesOfBits p.1 p.2) ∧
            M.IsThreshold} :=
  ⟨fun hk bases M hME hbases hcard ↦
      ⟨thresholdMatroidAlgo_eq_true_iff_isThreshold hk bases M hME hbases hcard,
        thresholdMatroidAlgo_steps_le hk bases hcard⟩,
    thresholdMatroidLanguage_inP⟩

end Papers.arxiv_2408_07810
