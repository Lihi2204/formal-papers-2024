module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ramsay, "Proving the 5-Engel identity
   in the 2-generator group of exponent four", arXiv:2401.13859,
   https://arxiv.org/abs/2401.13859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13859.BurnsideOrder

import TauCeti.Data.Nat.BitField
import TauCeti.GroupTheory.Coset.Enumeration

/-!
# Exact Order $2^{13} = 2 |B(2, 4)|$ and 8-Relator Reduction of the `CR` Presentation

Formalization of the remaining `CR` group-order and relator-reduction results from Section 3 of
Colin Ramsay, *Proving the 5-Engel identity in the 2-generator group of exponent four*
(`main.tex`, `arXiv:2401.13859`):

1. **8-relator reduction of `crPresentation` (`main.tex:335-337`)**: selecting the 8 base words
   `cr8Bases` (`A, AAb, AB, ABaB, ABab, Ab, Abb, B`, a strict subset of `cr13Bases`) defines
   `PresentedGroup.cr8Presentation` (`expectedRelatorCount := 8`). Kernel-verified coset
   enumeration (`TauCeti.CosetEnumeration.run`) over the cyclic subgroup $\langle a^2 b^2 \rangle$
   returns `(1024, 8)`, proving `Finite cr8Presentation.Group` and
   `Nat.card cr8Presentation.Group ≤ 2 ^ 13`.
2. **Degree-64 non-$B(2,4)$ permutation witness & order lower bound**: constructing a concrete
   action `PresentedGroup.crPermHom64 : crPresentation.Group →* Equiv.Perm (Fin 64)` on which
   $(a^2 b^2)^4 \ne 1$, and pairing it with the surjection `crToB24Perm : crPresentation.Group ↠
   FreeBurnsideGroup.b24PermModel` (where $(a^2 b^2)^4 = 1$), yields `2 ^ 13 ≤ Nat.card
   crPresentation.Group`.
3. **Exact order $2^{13} = 2 |B(2, 4)|$ and presentation isomorphism (`main.tex:273, 307-308,
   335-337`)**: squeezing `2 ^ 13 ≤ Nat.card crPresentation.Group ≤ Nat.card cr8Presentation.Group
   ≤ 2 ^ 13` establishes `Nat.card crPresentation.Group = 2 ^ 13 = 2 * Nat.card (FreeBurnsideGroup
   2 4)`, `cr8Presentation.Group ≃* crPresentation.Group`, equality of normal closures
   `Subgroup.normalClosure cr8Relators = Subgroup.normalClosure cr13Relators`, and fifth-Engel
   triviality in `cr8Presentation.Group`.

## Main declarations

- **Degree-64 quotient witness (`PresentedGroup`)**: `get64`, `checkInv64`, `mkPerm64`,
  `crPermA64`, `crPermB64`, `crPermGen64`, `crPermHom64`, `crPermHom64_of`,
  `crPermHom64_aabb_pow_four_ne_one`, `crToB24Perm`, `crToB24Perm_of`, `crToB24Perm_surjective`.
- **8-relator presentation (`PresentedGroup`)**: `cr8Bases`, `cr8Bases_def`,
  `cr8Bases_subset_cr13Bases`, `cr8Relators`, `cr8Relators_def`, `mem_cr8Relators_iff`,
  `cr8Relators_subset_cr13Relators`, `cr8Transcribed`, `cr8Transcribed_def`, `cr8Presentation`,
  `cr8Presentation_def`, `cr8Presentation_matchesMetadata`,
  `cr8Presentation_relatorsCyclicallyReduced`, `cr8Presentation_relatorSet`.
- **Coset enumeration, order $2^{13}$, and equivalence (`PresentedGroup`)**:
  `finite_cr8Presentation`, `natCard_cr8Presentation_le`, `cr8ToCr13`, `cr8ToCr13_of`,
  `cr8ToCr13_surjective`, `finite_crPresentation`, `natCard_crPresentation`,
  `natCard_crPresentation_eq_two_mul_b24`, `natCard_cr8Presentation`,
  `cr8PresentationEquivCrPresentation`, `cr8PresentationEquivCrPresentation_apply`,
  `normalClosure_cr8Relators_eq_cr13Relators`, `fifthEngelWord_mem_normalClosure_cr8`,
  `mk_cr8Relators_fifthEngelWord`, `crPresentation_aabb_pow_four_ne_one`,
  `crProofWord_generatedFromEmpty`, `crPresentation_two_mul_b24_and_reducible_to_eight`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.13859`), Section 3:
- Table 2 (`\label{tab1}`, `CR` column, line 273: `group order 2^{13}`) and lines 307–308
  ("these present a finite group of order $2 |B(2,4)|$"):
  `PresentedGroup.finite_crPresentation`, `PresentedGroup.natCard_crPresentation`,
  `PresentedGroup.natCard_crPresentation_eq_two_mul_b24`.
- Lines 335–337 ("in the presentation implicit in the `CR` proof word, the 13 distinct relators
  can be reduced to 8 without altering the group presented"):
  `PresentedGroup.cr8Bases`, `PresentedGroup.cr8Presentation`,
  `PresentedGroup.cr8PresentationEquivCrPresentation`,
  `PresentedGroup.normalClosure_cr8Relators_eq_cr13Relators`,
  `PresentedGroup.crPresentation_two_mul_b24_and_reducible_to_eight`.
- Theorem 1 (`\label{thm1}`) specialization to `crProofWord`:
  `PresentedGroup.crProofWord_generatedFromEmpty`.
-/

public section

namespace Papers.arxiv_2401_13859

namespace PresentedGroup

/-! ### Degree-64 Quotient Permutation Witness and Surjection onto $B(2, 4)$ -/

/-- Reads 6-bit field `i` from a split pair `(lo, hi)` of 32-field natural numbers on `Fin 64`. -/
def get64 (lo hi i : ℕ) : ℕ :=
  if i < 32 then Nat.bitField 6 lo i else Nat.bitField 6 hi (i - 32)

/-- Checks that split 6-bit tables `(fLo, fHi)` and `(gLo, gHi)` define mutually inverse maps on
`Fin 64`. -/
def checkInv64 (fLo fHi gLo gHi : ℕ) : Bool :=
  (List.range 64).all fun i ↦
    let y := get64 fLo fHi i
    let z := get64 gLo gHi i
    y < 64 && z < 64 && get64 gLo gHi y == i && get64 fLo fHi z == i

/-- Constructs an `Equiv.Perm (Fin 64)` from verified split 6-bit forward and inverse tables. -/
def mkPerm64 (fLo fHi gLo gHi : ℕ) (h : checkInv64 fLo fHi gLo gHi = true) :
    Equiv.Perm (Fin 64) where
  toFun i := ⟨get64 fLo fHi i.1, by
    have h1 := List.all_eq_true.1 h i.1 (List.mem_range.2 i.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1⟩
  invFun i := ⟨get64 gLo gHi i.1, by
    have h1 := List.all_eq_true.1 h i.1 (List.mem_range.2 i.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.2⟩
  left_inv i := Fin.ext <| by
    have h1 := List.all_eq_true.1 h i.1 (List.mem_range.2 i.2)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.2
  right_inv i := Fin.ext <| by
    have h1 := List.all_eq_true.1 h i.1 (List.mem_range.2 i.2)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.2

/-- First generator `a` of a degree-64 quotient action of `crPresentation.Group`. -/
def crPermA64 : Equiv.Perm (Fin 64) := mkPerm64
  4074225187488084838110450673555958278782993243239396683778
  6171356888779855384602588369643967912920890498234408348385
  3563593265419586465716738526313630895874977452154891534529
  6080819534075180302727843530837196364950504745686904727594 (by decide)

/-- Second generator `b` of a degree-64 quotient action of `crPresentation.Group`. -/
def crPermB64 : Equiv.Perm (Fin 64) := mkPerm64
  2095862971339349367863105802360315170216550435060088328256
  6275352170578835824870423163910526536931894371591151076904
  2219547245969220716575264031460394660812420313605152981056
  6275373917804747988154547708660887099764263327280626240279 (by decide)

/-- Two-element generator family `![crPermA64, crPermB64]` on `Fin 64`. -/
def crPermGen64 : Fin 2 → Equiv.Perm (Fin 64) := ![crPermA64, crPermB64]

/-- Unfolding identity for `PresentedGroup.crPermGen64`. -/
theorem crPermGen64_def : crPermGen64 = ![crPermA64, crPermB64] := (rfl)

@[simp, grind =]
theorem crPermGen64_zero : crPermGen64 0 = crPermA64 := (rfl)

@[simp, grind =]
theorem crPermGen64_one : crPermGen64 1 = crPermB64 := (rfl)

private lemma crPermGen64_rel_check :
    cr13Bases.all (fun b ↦
      decide ((b.map fun l ↦
        cond l.2 (crPermGen64 l.1) (crPermGen64 l.1)⁻¹).prod ^ 4 = 1)) = true := by
  decide +kernel

/-- Verification that `PresentedGroup.crPermGen64` annihilates every relator of
`crPresentation`. -/
theorem crPermGen64_satisfies_cr13 {r : FreeGroup (Fin 2)} (hr : r ∈ crPresentation.relatorSet) :
    FreeGroup.lift crPermGen64 r = 1 := by
  have hr' : r ∈ cr13Relators := by
    rw [← crPresentation_relatorSet]
    exact hr
  obtain ⟨b, hb, rfl⟩ := mem_cr13Relators_iff.mp hr'
  have h1 := of_decide_eq_true (List.all_eq_true.mp crPermGen64_rel_check b hb)
  rw [map_pow, FreeGroup.lift_mk]
  exact h1

/-- Homomorphism from `crPresentation.Group` into `Equiv.Perm (Fin 64)` witnessing that
$(a^2 b^2)^4 \neq 1$ in `crPresentation.Group`. -/
def crPermHom64 : crPresentation.Group →* Equiv.Perm (Fin 64) :=
  PresentedGroup.toGroup (f := crPermGen64) fun _ hr ↦ crPermGen64_satisfies_cr13 hr

/-- Unfolding identity for `PresentedGroup.crPermHom64`. -/
theorem crPermHom64_def :
    crPermHom64 =
      PresentedGroup.toGroup (f := crPermGen64) fun _ hr ↦ crPermGen64_satisfies_cr13 hr :=
  (rfl)

/-- Evaluating `crPermHom64` on generator `i` gives `crPermGen64 i`. -/
@[simp, grind =]
theorem crPermHom64_of (i : Fin 2) :
    crPermHom64 (PresentedGroup.of (rels := crPresentation.relatorSet) i) = crPermGen64 i :=
  PresentedGroup.toGroup.of _

/-- On the degree-64 permutation quotient, $(a^2 b^2)^4 \neq 1$. -/
theorem crPermHom64_aabb_pow_four_ne_one :
    crPermHom64 ((PresentedGroup.of (rels := crPresentation.relatorSet) (0 : Fin 2) ^ 2 *
      PresentedGroup.of (rels := crPresentation.relatorSet) (1 : Fin 2) ^ 2) ^ 4) ≠ 1 := by
  rw [map_pow, map_mul, map_pow, map_pow, crPermHom64_of, crPermHom64_of,
    crPermGen64_zero, crPermGen64_one]
  decide +kernel

/-- Canonical homomorphism from `crPresentation.Group` onto `FreeBurnsideGroup.b24PermModel`. -/
def crToB24Perm : crPresentation.Group →* FreeBurnsideGroup.b24PermModel :=
  PresentedGroup.toGroup
    (f := fun i : Fin 2 ↦ ⟨FreeBurnsideGroup.b24PermGen i, by
      rcases i with ⟨_ | _ | _, hi⟩
      · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, FreeBurnsideGroup.b24PermGen_zero]
        exact FreeBurnsideGroup.aB24_mem_b24PermModel
      · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, FreeBurnsideGroup.b24PermGen_one]
        exact FreeBurnsideGroup.bB24_mem_b24PermModel
      · omega⟩)
    fun (r : FreeGroup (Fin 2)) hr ↦ by
      have hr' : r ∈ cr13Relators := by
        rw [← crPresentation_relatorSet]
        exact hr
      obtain ⟨_, _, rfl⟩ := mem_cr13Relators_iff.mp hr'
      rw [map_pow]
      exact FreeBurnsideGroup.hasExponentDividing_b24PermModel.2 _

/-- Unfolding identity for `PresentedGroup.crToB24Perm`. -/
theorem crToB24Perm_def :
    crToB24Perm =
      PresentedGroup.toGroup
        (f := fun i : Fin 2 ↦ ⟨FreeBurnsideGroup.b24PermGen i, by
          rcases i with ⟨_ | _ | _, hi⟩
          · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, FreeBurnsideGroup.b24PermGen_zero]
            exact FreeBurnsideGroup.aB24_mem_b24PermModel
          · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, FreeBurnsideGroup.b24PermGen_one]
            exact FreeBurnsideGroup.bB24_mem_b24PermModel
          · omega⟩)
        fun (r : FreeGroup (Fin 2)) hr ↦ by
          have hr' : r ∈ cr13Relators := by
            rw [← crPresentation_relatorSet]
            exact hr
          obtain ⟨_, _, rfl⟩ := mem_cr13Relators_iff.mp hr'
          rw [map_pow]
          exact FreeBurnsideGroup.hasExponentDividing_b24PermModel.2 _ := (rfl)

/-- Evaluating `crToB24Perm` on generator `i` gives `b24PermGen i`. -/
@[simp, grind =]
theorem crToB24Perm_of (i : Fin 2) :
    (crToB24Perm (PresentedGroup.of (rels := crPresentation.relatorSet) i) :
      Equiv.Perm (Fin 56)) = FreeBurnsideGroup.b24PermGen i := by
  rw [crToB24Perm_def]
  exact congrArg Subtype.val (PresentedGroup.toGroup.of _)

/-- `PresentedGroup.crToB24Perm` is surjective onto `FreeBurnsideGroup.b24PermModel`. -/
theorem crToB24Perm_surjective : Function.Surjective crToB24Perm := by
  rintro ⟨u, hu⟩
  rw [FreeBurnsideGroup.b24PermModel_def] at hu
  refine Subgroup.closure_induction
    (p := fun u _ ↦ ∃ x : crPresentation.Group, (crToB24Perm x : Equiv.Perm (Fin 56)) = u)
    ?_ ?_ ?_ ?_ hu |>.imp fun x hx ↦ Subtype.ext hx
  · rintro _ (rfl | rfl)
    · exact ⟨PresentedGroup.of (rels := crPresentation.relatorSet) (0 : Fin 2), by
        rw [crToB24Perm_of, FreeBurnsideGroup.b24PermGen_zero]⟩
    · exact ⟨PresentedGroup.of (rels := crPresentation.relatorSet) (1 : Fin 2), by
        rw [crToB24Perm_of, FreeBurnsideGroup.b24PermGen_one]⟩
  · exact ⟨1, by simp⟩
  · rintro _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    exact ⟨x₁ * x₂, by simp [map_mul, hx₁, hx₂]⟩
  · rintro _ _ ⟨x, hx⟩
    exact ⟨x⁻¹, by simp [map_inv, hx]⟩

/-! ### 8-Relator Sub-Presentation of `crPresentation` -/

/-- Eight base words `A, AAb, AB, ABaB, ABab, Ab, Abb, B` selected from `cr13Bases`. -/
@[expose] def cr8Bases : List (List (Fin 2 × Bool)) :=
  [ [(0, false)],
    [(0, false), (0, false), (1, true)],
    [(0, false), (1, false)],
    [(0, false), (1, false), (0, true), (1, false)],
    [(0, false), (1, false), (0, true), (1, true)],
    [(0, false), (1, true)],
    [(0, false), (1, true), (1, true)],
    [(1, false)] ]

/-- Unfolding identity for `PresentedGroup.cr8Bases`. -/
theorem cr8Bases_def :
    cr8Bases =
      [ [(0, false)],
        [(0, false), (0, false), (1, true)],
        [(0, false), (1, false)],
        [(0, false), (1, false), (0, true), (1, false)],
        [(0, false), (1, false), (0, true), (1, true)],
        [(0, false), (1, true)],
        [(0, false), (1, true), (1, true)],
        [(1, false)] ] := (rfl)

/-- Every base word in `PresentedGroup.cr8Bases` belongs to `PresentedGroup.cr13Bases`. -/
theorem cr8Bases_subset_cr13Bases : ∀ b ∈ cr8Bases, b ∈ cr13Bases := by
  decide

/-- The 8 fourth-power relators `{ (FreeGroup.mk b) ^ 4 | b ∈ cr8Bases }` in `FreeGroup (Fin 2)`. -/
@[expose] def cr8Relators : Set (FreeGroup (Fin 2)) :=
  {r : FreeGroup (Fin 2) | ∃ b ∈ cr8Bases, FreeGroup.mk b ^ 4 = r}

/-- Unfolding identity for `PresentedGroup.cr8Relators`. -/
theorem cr8Relators_def :
    cr8Relators = {r : FreeGroup (Fin 2) | ∃ b ∈ cr8Bases, FreeGroup.mk b ^ 4 = r} := (rfl)

/-- Membership characterization for `PresentedGroup.cr8Relators`. -/
@[simp, grind =]
theorem mem_cr8Relators_iff {r : FreeGroup (Fin 2)} :
    r ∈ cr8Relators ↔ ∃ b ∈ cr8Bases, FreeGroup.mk b ^ 4 = r := Iff.rfl

/-- Inclusion `cr8Relators ⊆ cr13Relators`. -/
theorem cr8Relators_subset_cr13Relators : cr8Relators ⊆ cr13Relators := by
  rintro r ⟨b, hb, rfl⟩
  exact ⟨b, cr8Bases_subset_cr13Bases b hb, rfl⟩

/-- The 8 fourth-power relator expressions for `PresentedGroup.cr8Presentation`. -/
@[expose] def cr8Transcribed : List (TauCeti.Relator (Fin 2)) :=
  [ .pow (.inv (.gen 0)) 4,
    .pow (.mul (.pow (.inv (.gen 0)) 2) (.gen 1)) 4,
    .pow (.mul (.inv (.gen 0)) (.inv (.gen 1))) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.inv (.gen 1))))) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
    .pow (.mul (.inv (.gen 0)) (.gen 1)) 4,
    .pow (.mul (.inv (.gen 0)) (.pow (.gen 1) 2)) 4,
    .pow (.inv (.gen 1)) 4 ]

/-- Unfolding identity for `PresentedGroup.cr8Transcribed`. -/
theorem cr8Transcribed_def :
    cr8Transcribed =
      [ .pow (.inv (.gen 0)) 4,
        .pow (.mul (.pow (.inv (.gen 0)) 2) (.gen 1)) 4,
        .pow (.mul (.inv (.gen 0)) (.inv (.gen 1))) 4,
        .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.inv (.gen 1))))) 4,
        .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
        .pow (.mul (.inv (.gen 0)) (.gen 1)) 4,
        .pow (.mul (.inv (.gen 0)) (.pow (.gen 1) 2)) 4,
        .pow (.inv (.gen 1)) 4 ] := (rfl)

/-- Auditable `TauCeti.GroupPresentation` for the 8-relator reduction of `crPresentation`
(`generatorCount := 2`, `expectedRelatorCount := 8`, with `0 ↦ a` and `1 ↦ b`). -/
@[expose] def cr8Presentation : TauCeti.GroupPresentation where
  generatorCount := 2
  expectedRelatorCount := 8
  transcribed := cr8Transcribed

/-- Unfolding identity for `PresentedGroup.cr8Presentation`. -/
theorem cr8Presentation_def :
    cr8Presentation =
      { generatorCount := 2
        expectedRelatorCount := 8
        transcribed := cr8Transcribed } := (rfl)

/-- Generator count of `cr8Presentation` is `2`. -/
@[simp, grind =]
theorem cr8Presentation_generatorCount : cr8Presentation.generatorCount = 2 := (rfl)

/-- Every base word in `PresentedGroup.cr8Bases` is freely and cyclically reduced. -/
theorem isCyclicallyReduced_cr8Bases :
    ∀ b ∈ cr8Bases, FreeGroup.IsCyclicallyReduced b := by
  decide

private lemma cr8Presentation_relators_body :
    (TauCeti.GroupPresentation.mk 2 8 cr8Transcribed).relators =
      cr8Bases.map fun b ↦ (List.replicate 4 b).flatten := by
  simp only [TauCeti.GroupPresentation.relators_def, cr8Transcribed_def, cr8Bases_def,
    List.map_cons, List.map_nil, TauCeti.Relator.toWord_pow, TauCeti.Relator.toWord_mul,
    TauCeti.Relator.toWord_inv, TauCeti.Relator.toWord_gen, FreeGroup.invRev]
  decide

/-- `cr8Presentation` passes its metadata relator-count check (`8`). -/
theorem cr8Presentation_matchesMetadata : cr8Presentation.matchesMetadata := by
  rw [TauCeti.GroupPresentation.matchesMetadata_iff, cr8Presentation_def, cr8Transcribed_def]
  rfl

/-- Every compiled relator word of `cr8Presentation` is cyclically reduced. -/
theorem cr8Presentation_relatorsCyclicallyReduced : cr8Presentation.relatorsCyclicallyReduced := by
  rw [cr8Presentation_def, TauCeti.GroupPresentation.relatorsCyclicallyReduced_iff,
    cr8Presentation_relators_body]
  intro w hw
  rw [List.mem_map] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  exact (isCyclicallyReduced_cr8Bases b hb).flatten_replicate 4

/-- The relator set of `cr8Presentation` coincides with `cr8Relators`. -/
theorem cr8Presentation_relatorSet : cr8Presentation.relatorSet = cr8Relators := by
  dsimp only [cr8Presentation]
  change (TauCeti.GroupPresentation.mk 2 8 cr8Transcribed).relatorSet = cr8Relators
  ext r
  rw [TauCeti.GroupPresentation.mem_relatorSet_iff, mem_cr8Relators_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hmem : t.toWord ∈ (TauCeti.GroupPresentation.mk 2 8 cr8Transcribed).relators :=
      (TauCeti.GroupPresentation.mem_relators_iff _ _).mpr ⟨t, ht, rfl⟩
    rw [cr8Presentation_relators_body, List.mem_map] at hmem
    obtain ⟨b, hb, hbw⟩ := hmem
    exact ⟨b, hb, by rw [← TauCeti.Relator.toWord_toFreeGroup t, ← hbw, FreeGroup.pow_mk]⟩
  · rintro ⟨b, hb, rfl⟩
    have hmem : (List.replicate 4 b).flatten ∈
        (TauCeti.GroupPresentation.mk 2 8 cr8Transcribed).relators := by
      rw [cr8Presentation_relators_body, List.mem_map]
      exact ⟨b, hb, rfl⟩
    obtain ⟨t, ht, htw⟩ := (TauCeti.GroupPresentation.mem_relators_iff _ _).mp hmem
    exact ⟨t, ht, by rw [← TauCeti.Relator.toWord_toFreeGroup t, htw, FreeGroup.pow_mk]⟩

/-! ### Coset Enumeration Upper Bound (`≤ 2 ^ 13`) on `cr8Presentation` -/

private def cr8Rels : List (List ℕ) :=
  [ [1, 1, 1, 1],
    [1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2],
    [1, 3, 1, 3, 1, 3, 1, 3],
    [1, 3, 0, 3, 1, 3, 0, 3, 1, 3, 0, 3, 1, 3, 0, 3],
    [1, 3, 0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3, 0, 2],
    [1, 2, 1, 2, 1, 2, 1, 2],
    [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2],
    [3, 3, 3, 3] ]

private lemma cr8Presentation_relatorLetters_signed :
    cr8Presentation.relatorLetters.map (List.map TauCeti.CosetEnumeration.signedLetter) =
      cr8Rels := by
  rw [cr8Presentation_def, TauCeti.GroupPresentation.relatorLetters_def,
    cr8Presentation_relators_body]
  decide

private def cr8ParentCodes : List ℕ := [
  2, 6, 8, 0, 3, 4, 5, 14, 15, 18, 19, 20, 21, 24, 26, 27, 30, 31, 32, 33, 34, 36, 37, 40, 41, 42,
  44, 45, 48, 50, 51, 54, 55, 58, 59, 60, 61, 62, 64, 65, 68, 69, 70, 72, 73, 76, 79, 82, 83, 84,
  85, 88, 90, 91, 94, 96, 98, 99, 103, 104, 105, 108, 110, 114, 115, 118, 119, 121, 122, 125, 128,
  130, 132, 136, 137, 138, 144, 147, 150, 151, 152, 153, 156, 158, 162, 163, 164, 166, 167, 171,
  172, 173, 176, 178, 179, 182, 186, 187, 188, 189, 192, 194, 196, 197, 200, 202, 203, 210, 211,
  212, 213, 214, 217, 220, 221, 226, 227, 229, 230, 232, 233, 236, 237, 240, 242, 243, 250, 251,
  252, 253, 256, 257, 258, 260, 264, 265, 266, 274, 275, 276, 277, 282, 283, 286, 287, 288, 289,
  294, 295, 298, 299, 302, 303, 304, 305, 310, 311, 312, 313, 316, 318, 320, 321, 324, 326, 327,
  330, 331, 334, 335, 336, 337, 340, 341, 342, 344, 350, 351, 353, 354, 356, 357, 360, 361, 364,
  366, 367, 370, 371, 374, 375, 376, 377, 378, 381, 384, 385, 388, 389, 390, 392, 393, 396, 398,
  399, 402, 403, 406, 407, 408, 409, 412, 414, 415, 418, 419, 422, 423, 425, 428, 432, 433, 434,
  436, 437, 440, 443, 446, 447, 448, 449, 454, 455, 456, 458, 459, 463, 466, 468, 469, 474, 475,
  476, 477, 480, 482, 483, 486, 487, 488, 490, 491, 494, 495, 498, 499, 501, 504, 508, 509, 510,
  516, 519, 522, 523, 524, 526, 527, 531, 532, 533, 538, 539, 542, 543, 546, 547, 548, 549, 552,
  554, 556, 557, 560, 566, 567, 568, 569, 570, 572, 577, 578, 580, 581, 584, 586, 587, 592, 593,
  594, 597, 601, 602, 604, 608, 610, 613, 616, 618, 619, 622, 623, 624, 625, 626, 628, 629, 632,
  634, 635, 638, 639, 642, 643, 644, 645, 648, 650, 651, 654, 655, 658, 659, 661, 664, 665, 668,
  670, 672, 673, 676, 677, 678, 680, 681, 684, 687, 690, 691, 692, 694, 695, 699, 700, 701, 706,
  707, 710, 712, 713, 718, 719, 720, 721, 724, 726, 727, 732, 738, 739, 742, 743, 745, 746, 748,
  749, 752, 756, 757, 760, 761, 762, 768, 771, 776, 777, 782, 783, 784, 791, 794, 795, 800, 801,
  804, 806, 816, 817, 818, 821, 824, 825, 828, 833, 834, 836, 837, 840, 842, 843, 846, 847, 852,
  853, 857, 860, 861, 862, 864, 868, 869, 870, 872, 873, 878, 882, 884, 886, 887, 891, 892, 893,
  898, 899, 908, 909, 912, 920, 926, 927, 930, 932, 941, 948, 949, 952, 953, 956, 958, 959, 964,
  966, 968, 969, 972, 974, 975, 978, 979, 984, 985, 986, 989, 1012, 1013, 1014, 1016, 1020, 1021,
  1022, 1024, 1025, 1030, 1034, 1036, 1039, 1044, 1045, 1052, 1053, 1076, 1077, 1080, 1082, 1083,
  1090, 1093, 1097, 1098, 1100, 1104, 1106, 1109, 1112, 1114, 1115, 1118, 1119, 1122, 1123, 1138,
  1139, 1142, 1162, 1163, 1166, 1167, 1182, 1183, 1186, 1206, 1207, 1210, 1211, 1212, 1213, 1218,
  1219, 1222, 1223, 1224, 1225, 1230, 1231, 1234, 1235, 1237, 1238, 1241, 1244, 1246, 1248, 1254,
  1255, 1258, 1259, 1260, 1261, 1264, 1270, 1271, 1275, 1276, 1277, 1278, 1284, 1285, 1294, 1296,
  1297, 1312, 1313, 1320, 1321, 1322, 1328, 1329, 1330, 1332, 1333, 1338, 1350, 1352, 1364, 1370,
  1371, 1372, 1373, 1378, 1379, 1382, 1383, 1386, 1388, 1389, 1412, 1413, 1426, 1432, 1433, 1436,
  1438, 1439, 1446, 1448, 1449, 1464, 1465, 1466, 1475, 1476, 1477, 1478, 1484, 1485, 1486, 1488,
  1489, 1494, 1497, 1510, 1520, 1522, 1523, 1528, 1529, 1536, 1537, 1550, 1558, 1560, 1561, 1565,
  1568, 1572, 1574, 1575, 1578, 1579, 1582, 1583, 1584, 1588, 1596, 1597, 1620, 1621, 1626, 1627,
  1634, 1635, 1638, 1648, 1649, 1662, 1663, 1664, 1672, 1673, 1678, 1679, 1688, 1689, 1692, 1694,
  1695, 1699, 1700, 1705, 1711, 1713, 1724, 1726, 1727, 1730, 1731, 1732, 1737, 1740, 1750, 1751,
  1754, 1755, 1758, 1765, 1776, 1784, 1786, 1787, 1790, 1791, 1794, 1795, 1801, 1808, 1809, 1818,
  1819, 1822, 1823, 1834, 1840, 1848, 1849, 1854, 1855, 1856, 1864, 1865, 1880, 1881, 1884, 1887,
  1890, 1891, 1892, 1897, 1903, 1904, 1908, 1910, 1911, 1914, 1915, 1916, 1924, 1934, 1935, 1938,
  1944, 1954, 1955, 1962, 1963, 1966, 1967, 1974, 1975, 1978, 1979, 1981, 1982, 1990, 1998, 2004,
  2005, 2006, 2008, 2009, 2012, 2018, 2026, 2032, 2033, 2034, 2036, 2037, 2041, 2046, 2052, 2054,
  2056, 2057, 2060, 2062, 2068, 2069, 2070, 2073, 2077, 2078, 2080, 2081, 2084, 2087, 2092, 2093,
  2094, 2096, 2100, 2101, 2102, 2110, 2113, 2119, 2122, 2124, 2131, 2133, 2134, 2140, 2148, 2150,
  2151, 2154, 2158, 2159, 2180, 2181, 2186, 2192, 2193, 2198, 2212, 2220, 2221, 2232, 2233, 2236,
  2238, 2239, 2243, 2244, 2249, 2254, 2255, 2259, 2268, 2270, 2271, 2275, 2276, 2278, 2285, 2304,
  2313, 2316, 2318, 2322, 2323, 2326, 2327, 2336, 2337, 2343, 2348, 2356, 2357, 2372, 2373, 2384,
  2385, 2388, 2391, 2394, 2395, 2396, 2402, 2403, 2405, 2411, 2420, 2423, 2426, 2427, 2428, 2436,
  2454, 2455, 2458, 2459, 2462, 2463, 2465, 2472, 2474, 2477, 2480, 2482, 2495, 2496, 2507, 2512,
  2514, 2520, 2521, 2522, 2535, 2542, 2552, 2560, 2562, 2568, 2570, 2571, 2578, 2585, 2588, 2595,
  2601, 2607, 2610, 2611, 2614, 2616, 2617, 2624, 2625, 2631, 2635, 2642, 2650, 2652, 2653, 2666,
  2670, 2671, 2673, 2674, 2676, 2680, 2690, 2707, 2709, 2710, 2716, 2732, 2741, 2742, 2752, 2760,
  2762, 2763, 2770, 2773, 2780, 2791, 2799, 2802, 2803, 2809, 2814, 2816, 2833, 2846, 2854, 2862,
  2870, 2876, 2877, 2878, 2889, 2892, 2896, 2908, 2909, 2914, 2929, 2940, 2941, 2950, 2963, 2964,
  2965, 2970, 2971, 2975, 2978, 2979, 2981, 2990, 2991, 2992, 2993, 2998, 3003, 3004, 3005, 3011,
  3018, 3019, 3020, 3032, 3033, 3038, 3042, 3043, 3046, 3047, 3058, 3059, 3070, 3071, 3078, 3079,
  3086, 3087, 3090, 3093, 3106, 3112, 3124, 3127, 3132, 3140, 3142, 3148, 3150, 3151, 3154, 3155,
  3158, 3160, 3162, 3165, 3168, 3175, 3182, 3200, 3201, 3205, 3211, 3219, 3230, 3236, 3246, 3252,
  3259, 3261, 3268, 3274, 3276, 3294, 3297, 3301, 3302, 3304, 3314, 3323, 3340, 3354, 3362, 3372,
  3373, 3378, 3396, 3397, 3406, 3407, 3423, 3426, 3427, 3433, 3436, 3443, 3449, 3464, 3465, 3470,
  3474, 3502, 3511, 3514, 3524, 3548, 3549, 3551, 3706, 3707, 3728, 3734, 3738, 3739, 3740, 3745,
  3748, 3754, 3764, 3779, 3785, 3790, 3791, 3794, 3797, 3802, 3815, 3826, 3834, 3858, 3866, 3872,
  3880, 3887, 3891, 3902, 3903, 3920, 3922, 3928, 3942, 3943, 3946, 3958, 3966, 4044, 4045, 4048,
  4049, 4055, 4067, 4076, 4077, 4080, 4084, 4089, 4100, 4101, 4162, 4163, 4172, 4173, 4202, 4203,
  4236, 4237, 4240, 4241, 4252, 4253, 4264, 4265]

private def cr8StepCodes : List ℕ := [
  0, 0, 0, 1, 0, 322, 0, 238, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1122, 0, 0, 0, 0, 0, 0, 0, 1758, 0, 0, 0,
  0, 0, 2158, 0, 0, 0, 2322, 0, 0, 0, 0, 0, 0, 0, 2899, 0, 0, 3118, 0, 3179, 0, 0, 0, 2219, 0,
  3518, 0, 0, 1539, 0, 3682, 0, 0, 2538, 0, 0, 0, 0, 4162, 0, 0, 4378, 0, 0, 4482, 0, 4578, 0, 0,
  0, 0, 0, 4962, 0, 0, 0, 2418, 0, 0, 0, 0, 5598, 0, 0, 0, 5838, 0, 0, 0, 2806, 5922, 0, 6158, 0,
  6162, 0, 4478, 0, 0, 0, 0, 0, 6642, 0, 6798, 0, 0, 0, 6962, 0, 0, 0, 5118, 0, 0, 0, 7442, 0, 0,
  0, 7758, 0, 0, 0, 0, 0, 8082, 0, 8238, 0, 0, 0, 8402, 0, 0, 8628, 8558, 0, 0, 0, 0, 0, 9038, 0,
  5682, 0, 0, 0, 0, 0, 5842, 0, 9598, 0, 0, 0, 0, 0, 9922, 0, 0, 10148, 10078, 0, 0, 0, 0, 0, 0,
  0, 10718, 0, 10722, 0, 0, 5366, 10802, 0, 11038, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12018,
  0, 7058, 0, 7658, 0, 12298, 0, 0, 0, 0, 0, 0, 0, 0, 12958, 0, 0, 0, 13122, 0, 0, 13348, 13278,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 14078, 0, 0, 0, 0, 0, 14478, 0, 0, 0, 0, 0, 14802, 0, 0, 0, 11267, 0,
  11278, 0, 0, 0, 0, 0, 15598, 0, 0, 0, 0, 0, 10246, 15842, 0, 16078, 0, 0, 0, 16242, 0, 0, 16458,
  0, 0, 0, 0, 0, 0, 0, 16962, 0, 0, 0, 0, 8498, 0, 0, 0, 8819, 0, 17659, 0, 0, 0, 17918, 0, 17927,
  0, 9282, 0, 18082, 0, 0, 0, 0, 0, 0, 0, 0, 18722, 0, 0, 0, 0, 19118, 0, 0, 0, 0, 0, 0, 0, 19602,
  0, 0, 19818, 0, 0, 0, 20002, 0, 0, 0, 0, 10018, 0, 0, 0, 10339, 0, 20699, 0, 0, 0, 20958, 0,
  20962, 0, 0, 0, 0, 21282, 0, 0, 0, 0, 0, 0, 0, 0, 21938, 0, 11538, 0, 11978, 0, 22218, 0, 0, 0,
  0, 22558, 0, 0, 0, 22722, 0, 0, 0, 0, 0, 23198, 0, 0, 0, 23438, 0, 0, 0, 23602, 0, 0, 0, 0, 0,
  24078, 0, 0, 14082, 0, 24318, 0, 24322, 0, 24402, 0, 24558, 0, 12802, 0, 24642, 0, 0, 0, 0, 0,
  0, 15286, 25042, 0, 25278, 0, 25339, 0, 0, 25442, 0, 0, 25658, 0, 15747, 0, 15758, 0, 0, 0, 0,
  20228, 20158, 0, 26162, 26168, 0, 0, 26388, 26318, 0, 0, 13218, 0, 0, 0, 23859, 0, 26859, 0,
  23499, 0, 0, 27118, 0, 0, 13699, 0, 27299, 0, 0, 27518, 0, 27527, 0, 14162, 0, 27682, 0, 0,
  14707, 0, 14718, 0, 28002, 19608, 0, 0, 28228, 28158, 0, 0, 0, 18948, 18878, 0, 0, 0, 28718, 0,
  0, 20739, 0, 0, 0, 29107, 29118, 0, 0, 29202, 29208, 0, 0, 29418, 0, 29442, 0, 0, 14898, 0, 0,
  0, 0, 29998, 0, 30059, 0, 0, 30219, 0, 30259, 0, 15379, 0, 0, 16139, 0, 30638, 0, 30642, 16968,
  0, 0, 30867, 30878, 0, 0, 0, 0, 31122, 0, 0, 31298, 15162, 30162, 14966, 29602, 0, 21378, 17162,
  31419, 17118, 30548, 31358, 31322, 0, 0, 0, 31602, 0, 31758, 16658, 0, 0, 0, 31998, 0, 17602, 0,
  0, 18886, 32082, 0, 0, 0, 32478, 0, 32487, 0, 18562, 0, 32642, 0, 32738, 0, 0, 18467, 0, 18478,
  0, 33047, 0, 19842, 0, 0, 0, 0, 33518, 0, 33522, 18326, 18318, 24066, 26482, 13446, 26962, 0, 0,
  0, 33838, 0, 0, 0, 34078, 0, 34158, 0, 34162, 0, 34258, 0, 0, 0, 0, 0, 20218, 0, 34762, 18019,
  34718, 17747, 18818, 0, 0, 0, 0, 35042, 0, 0, 23698, 0, 35358, 0, 0, 0, 0, 0, 0, 0, 35842, 0, 0,
  36058, 36068, 35998, 0, 0, 36238, 0, 36247, 0, 21762, 0, 36402, 0, 0, 36628, 36558, 0, 23818,
  36647, 35202, 0, 0, 0, 0, 37038, 0, 20642, 0, 0, 0, 37358, 0, 37362, 0, 0, 0, 37678, 0, 0, 0,
  37918, 0, 37998, 0, 38002, 0, 38148, 21898, 28878, 0, 0, 0, 0, 0, 0, 0, 38642, 0, 0, 38858,
  22886, 22802, 0, 38958, 0, 0, 23202, 0, 22067, 0, 39202, 0, 39282, 0, 39438, 0, 22402, 0, 39522,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 40318, 0, 0, 0, 0, 0, 0, 0, 40878, 0, 0, 0, 24858, 0, 0, 41259, 0,
  37368, 0, 0, 41498, 0, 41538, 0, 0, 41699, 0, 32019, 0, 0, 24738, 0, 0, 0, 0, 42318, 42306,
  25459, 0, 27688, 0, 42408, 0, 29978, 42558, 0, 42579, 0, 25804, 0, 25778, 0, 26378, 42819,
  34466, 0, 32638, 42922, 0, 0, 0, 43122, 0, 0, 25858, 39948, 39927, 43202, 43219, 39038, 0, 0,
  43459, 0, 43565, 0, 43678, 0, 32203, 43687, 0, 27922, 32205, 0, 43918, 0, 43927, 43979, 0,
  28482, 35485, 0, 33163, 44087, 44099, 43549, 38738, 38638, 43442, 0, 28162, 32099, 33165, 0,
  35563, 44259, 0, 35579, 44365, 0, 26547, 0, 0, 0, 44718, 0, 0, 0, 44958, 0, 45038, 0, 0, 45122,
  0, 28618, 45226, 0, 45286, 40402, 32349, 45278, 0, 0, 0, 27898, 0, 45642, 0, 28124, 36307, 0,
  28098, 36318, 0, 0, 45979, 45946, 33405, 0, 32802, 33389, 37245, 0, 46123, 46139, 0, 37139,
  36925, 0, 46318, 0, 0, 0, 46482, 0, 0, 40506, 46698, 28887, 46562, 46587, 35438, 0, 46798, 0,
  46807, 46843, 0, 30962, 32259, 0, 38523, 46979, 0, 38539, 47085, 0, 29427, 0, 0, 38363, 47307,
  47338, 0, 35122, 38379, 34843, 0, 29667, 0, 0, 0, 47758, 0, 0, 0, 47998, 0, 0, 48158, 0, 48162,
  0, 48258, 48268, 0, 48326, 31042, 36099, 48318, 0, 0, 0, 48603, 48619, 0, 33299, 31885, 0,
  31107, 0, 0, 36827, 48923, 48898, 0, 36722, 31779, 36868, 0, 32242, 0, 49122, 0, 49202, 0, 0, 0,
  0, 0, 0, 49686, 33602, 48419, 0, 49762, 0, 49842, 0, 0, 33619, 0, 0, 33739, 0, 32938, 0, 50378,
  0, 0, 0, 32867, 0, 50647, 50659, 0, 36562, 33059, 0, 40364, 40058, 0, 40338, 50886, 0, 50962, 0,
  51099, 0, 0, 39178, 0, 51286, 0, 0, 0, 51522, 51528, 33939, 0, 35338, 0, 51738, 0, 34098, 0, 0,
  0, 0, 35362, 0, 52162, 0, 0, 0, 0, 0, 52562, 0, 34962, 0, 52722, 0, 52818, 52844, 0, 40602,
  52886, 0, 0, 0, 35267, 0, 0, 53282, 0, 53362, 0, 0, 0, 0, 0, 0, 53846, 37579, 37442, 0, 36082,
  0, 54019, 0, 0, 54178, 0, 36498, 0, 0, 0, 36787, 0, 54562, 0, 0, 37459, 0, 39404, 0, 39378, 0,
  54962, 0, 55099, 0, 0, 0, 0, 55362, 55368, 46379, 0, 55498, 0, 55538, 0, 37938, 0, 0, 0, 0,
  55922, 0, 56002, 0, 0, 0, 0, 0, 56402, 0, 56482, 0, 0, 0, 38867, 0, 0, 39738, 50486, 0, 0, 0,
  57178, 39767, 0, 57218, 0, 0, 0, 39618, 0, 0, 0, 0, 57838, 57818, 56578, 0, 40858, 57918, 39858,
  0, 40067, 0, 0, 0, 58238, 0, 0, 0, 0, 58558, 0, 58638, 0, 0, 0, 58878, 0, 0, 0, 0, 41027, 0,
  59202, 59219, 0, 59358, 0, 59367, 0, 45842, 51005, 0, 59522, 0, 59678, 0, 0, 47206, 59682,
  52739, 0, 59918, 0, 42402, 52099, 0, 42562, 53979, 0, 60158, 0, 60167, 60203, 0, 48802, 0,
  60322, 0, 41838, 0, 0, 43366, 60482, 60619, 0, 60718, 0, 55947, 60722, 0, 0, 42086, 60802, 0,
  61038, 0, 61058, 61118, 0, 45042, 0, 49628, 45918, 0, 52058, 61358, 0, 61362, 0, 53778, 48878,
  0, 42722, 0, 42787, 0, 61682, 0, 61762, 0, 0, 61978, 61988, 61918, 0, 56764, 51827, 58419, 0,
  57498, 62082, 0, 62166, 62218, 44482, 0, 62299, 62318, 0, 55549, 55659, 0, 43827, 0, 62499, 0,
  55789, 56859, 0, 44067, 0, 62722, 0, 62859, 0, 44499, 0, 0, 0, 63122, 63128, 44819, 0, 46298, 0,
  63338, 0, 44978, 53678, 0, 63459, 0, 51059, 50228, 0, 56807, 63618, 0, 63686, 50082, 0, 56898,
  63762, 0, 63842, 58408, 0, 63938, 63949, 0, 55198, 0, 50588, 55118, 0, 64162, 0, 64318, 0,
  45762, 0, 64402, 0, 50099, 51165, 0, 64562, 0, 64668, 64718, 64619, 0, 55747, 0, 58578, 55758,
  0, 52967, 64898, 0, 56098, 64966, 47522, 0, 51867, 65059, 0, 47659, 0, 46958, 0, 65282, 0,
  65419, 0, 58019, 0, 51627, 65539, 0, 47539, 56228, 0, 0, 0, 65842, 65848, 49418, 0, 49358,
  65978, 0, 66018, 0, 48098, 0, 66187, 66219, 0, 51607, 66242, 0, 54018, 66326, 0, 58299, 0,
  57228, 54402, 0, 66562, 0, 54506, 50078, 66579, 0, 59178, 49987, 0, 49998, 0, 66882, 0, 66987,
  67019, 0, 56218, 0, 49298, 0, 67218, 0, 67338, 0, 0, 0, 49859, 0, 67608, 0, 50618, 67758, 49538,
  0, 58242, 49779, 0, 67859, 54398, 0, 49747, 0, 54348, 57322, 0, 68082, 0, 51198, 0, 68242, 0,
  68398, 0, 68419, 68442, 0, 56962, 0, 68638, 53788, 0, 50798, 0, 50947, 0, 68802, 0, 68882, 0,
  69038, 0, 69042, 0, 0, 69268, 69198, 0, 69358, 0, 51842, 0, 69442, 0, 53278, 0, 56579, 56708, 0,
  52258, 69686, 58642, 0, 0, 0, 69938, 69998, 0, 70059, 0, 52728, 0, 70179, 0, 52579, 0, 70362, 0,
  53458, 0, 52947, 0, 55898, 70638, 0, 70647, 0, 57042, 56419, 0, 57404, 56698, 0, 0, 0, 0, 71198,
  71186, 54579, 40778, 0, 71202, 71208, 0, 55003, 0, 53907, 0, 54718, 0, 54242, 0, 54307, 0,
  71682, 0, 71762, 0, 54882, 0, 54947, 0, 72002, 0, 72082, 0, 0, 72308, 72238, 0, 55907, 0, 55682,
  0, 72482, 0, 56878, 0, 72646, 72698, 58002, 0, 0, 0, 56408, 0, 56778, 73038, 0, 73059, 0, 57362,
  0, 73278, 0, 73358, 0, 73438, 0, 73518, 0, 0, 57606, 73522, 0, 73758, 0, 58402, 0, 73842, 0,
  73939, 0, 0, 0, 58538, 0, 58765, 0, 0, 0, 59164, 0, 64258, 67838, 0, 66923, 74658, 0, 73362, 0,
  62458, 60547, 0, 60558, 74922, 0, 59618, 67678, 0, 74167, 75058, 0, 64818, 75126, 0, 59699,
  70148, 0, 65258, 60307, 0, 60318, 75402, 0, 75447, 0, 73442, 62765, 0, 64284, 69747, 58166,
  74322, 0, 71278, 75738, 0, 75767, 0, 73202, 64419, 0, 71118, 75962, 0, 66727, 76002, 0, 76086,
  73922, 0, 76187, 76219, 0, 76259, 76282, 0, 73282, 0, 61607, 76478, 0, 76498, 22266, 76508, 0,
  61298, 61306, 69628, 0, 61498, 76658, 0, 70578, 61068, 0, 73907, 0, 73918, 0, 0, 77108, 77038,
  0, 66647, 71164, 0, 72978, 77206, 0, 66844, 68218, 0, 61858, 69548, 0, 69258, 51386, 77518, 0,
  69522, 62739, 0, 71658, 77678, 0, 77682, 77699, 0, 77762, 71848, 0, 70268, 70202, 62958, 0,
  68827, 77939, 0, 78002, 0, 70007, 78098, 78158, 0, 78162, 0, 78258, 29707, 78268, 69848, 78269,
  70898, 69838, 0, 67378, 70908, 74078, 0, 0, 0, 68386, 63827, 0, 78642, 78648, 0, 71287, 78738,
  78798, 0, 63442, 0, 68267, 78882, 0, 70442, 74558, 78966, 0, 69178, 63747, 0, 64347, 79127, 0,
  71442, 64408, 0, 67682, 64179, 0, 64658, 69948, 0, 72578, 64748, 0, 79538, 79598, 0, 65323,
  79602, 0, 65027, 79698, 0, 79762, 79779, 0, 67058, 65438, 79846, 0, 69368, 71779, 0, 80002, 0,
  73047, 67244, 73987, 0, 80162, 80179, 0, 80266, 80318, 0, 66162, 71539, 0, 66962, 80408, 0,
  67127, 67564, 66147, 0, 80562, 0, 66387, 80658, 0, 67618, 74238, 80726, 0, 80802, 80819, 0,
  67187, 0, 67347, 0, 0, 0, 71964, 68067, 0, 81287, 0, 72322, 0, 70524, 72467, 0, 72478, 0, 68978,
  71358, 0, 68698, 73187, 0, 73198, 81802, 0, 71699, 70685, 0, 72027, 81939, 0, 72558, 0, 70739,
  72925, 0, 82167, 0, 71362, 0, 71827, 0, 72067, 0, 70467, 0, 71938, 70878, 0, 70387, 0, 70683,
  82739, 0, 0, 0, 56078, 0, 0, 0, 83202, 0, 76858, 80867, 83298, 0, 75507, 0, 75518, 0, 83522, 0,
  77922, 81299, 81405, 0, 81067, 83682, 83699, 0, 75187, 83778, 83058, 0, 82187, 83842, 82248, 0,
  76978, 77068, 77598, 0, 76402, 0, 76387, 0, 76398, 0, 77004, 77098, 79267, 0, 76162, 82909,
  82859, 0, 83127, 84478, 84402, 0, 76898, 76828, 79678, 0, 81047, 76627, 84562, 0, 82807, 76787,
  84658, 0, 77267, 0, 77427, 0, 83067, 84882, 83128, 0, 84962, 0, 80398, 0, 78428, 80478, 78546,
  0, 80627, 0, 80638, 0, 85362, 85368, 85379, 0, 79098, 78547, 85458, 0, 85522, 0, 80067, 0,
  80078, 0, 80227, 0, 79507, 0, 79427, 0, 0, 82646, 86002, 0, 86167, 0, 82482, 0, 82578, 81228,
  81198, 0, 82738, 81468, 81438, 0, 86487, 0, 82402, 0, 82827, 86642, 82888, 0, 86722, 0, 81922,
  82259, 82205, 0, 86887, 0, 82322, 0, 85244, 83418, 85027, 0, 85218, 83388, 85038, 0, 86747,
  87207, 87219, 0, 84162, 86728, 83539, 0, 84124, 85738, 85587, 0, 84098, 85708, 85598, 0, 86267,
  87527, 87539, 0, 85922, 86579, 86285, 0, 86507, 87687, 87699, 0, 85842, 86488, 86979, 0, 86027,
  87847, 87859, 0, 85762, 86899, 86045, 0, 86187, 88007, 88019, 0, 85602, 86168, 86099]

private theorem run_cr8 :
    TauCeti.CosetEnumeration.run cr8Presentation.generatorCount
      (cr8Presentation.relatorLetters.map (List.map TauCeti.CosetEnumeration.signedLetter))
      [0, 0, 2, 2] cr8ParentCodes cr8StepCodes = some (1024, 8) := by
  rw [cr8Presentation_generatorCount, cr8Presentation_relatorLetters_signed]
  decide +kernel

/-- The group presented by the 8-relator sub-presentation `cr8Presentation` is finite. -/
theorem finite_cr8Presentation : Finite cr8Presentation.Group :=
  TauCeti.GroupPresentation.finite_of_run _ run_cr8 (by decide)

/-- Coset-enumeration upper bound: `cr8Presentation.Group` has order at most `2 ^ 13` (`8192`). -/
theorem natCard_cr8Presentation_le : Nat.card cr8Presentation.Group ≤ 2 ^ 13 :=
  (TauCeti.GroupPresentation.natCard_le_of_run _ run_cr8 (by decide)).trans_eq (by decide)

/-! ### Canonical Surjection, Exact Order $2^{13}$, and Presentation Isomorphism -/

/-- Canonical homomorphism from `cr8Presentation.Group` onto `crPresentation.Group`, sending
generator `i` to `PresentedGroup.of i`. -/
def cr8ToCr13 : cr8Presentation.Group →* crPresentation.Group :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦
      PresentedGroup.of (rels := crPresentation.relatorSet) i)
    fun (r : FreeGroup (Fin 2)) hr ↦ by
      have hr' : r ∈ cr8Relators := by
        rw [← cr8Presentation_relatorSet]
        exact hr
      have hr13 : r ∈ crPresentation.relatorSet := by
        rw [crPresentation_relatorSet]
        exact cr8Relators_subset_cr13Relators hr'
      have hlift :
          FreeGroup.lift (fun i : Fin 2 ↦
            PresentedGroup.of (rels := crPresentation.relatorSet) i) =
            PresentedGroup.mk crPresentation.relatorSet := by
        ext i
        rfl
      rw [hlift]
      exact PresentedGroup.one_of_mem hr13

/-- Unfolding identity for `PresentedGroup.cr8ToCr13`. -/
theorem cr8ToCr13_def :
    cr8ToCr13 =
      PresentedGroup.toGroup (f := fun i : Fin 2 ↦
          PresentedGroup.of (rels := crPresentation.relatorSet) i)
        fun (r : FreeGroup (Fin 2)) hr ↦ by
          have hr' : r ∈ cr8Relators := by
            rw [← cr8Presentation_relatorSet]
            exact hr
          have hr13 : r ∈ crPresentation.relatorSet := by
            rw [crPresentation_relatorSet]
            exact cr8Relators_subset_cr13Relators hr'
          have hlift :
              FreeGroup.lift (fun i : Fin 2 ↦
                PresentedGroup.of (rels := crPresentation.relatorSet) i) =
                PresentedGroup.mk crPresentation.relatorSet := by
            ext i
            rfl
          rw [hlift]
          exact PresentedGroup.one_of_mem hr13 := (rfl)

/-- Evaluating `cr8ToCr13` on a generator `PresentedGroup.of i` gives `PresentedGroup.of i`. -/
@[simp, grind =]
theorem cr8ToCr13_of (i : Fin 2) :
    cr8ToCr13 (PresentedGroup.of (rels := cr8Presentation.relatorSet) i) =
      PresentedGroup.of (rels := crPresentation.relatorSet) i :=
  PresentedGroup.toGroup.of _

/-- `PresentedGroup.cr8ToCr13` is surjective onto `crPresentation.Group`. -/
theorem cr8ToCr13_surjective : Function.Surjective cr8ToCr13 := by
  intro y
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (rels := crPresentation.relatorSet) y
  refine FreeGroup.induction_on w ⟨1, map_one _⟩
    (fun i : Fin 2 ↦ ⟨PresentedGroup.of (rels := cr8Presentation.relatorSet) i, cr8ToCr13_of i⟩)
    (fun (i : Fin 2) _ ↦ ⟨(PresentedGroup.of (rels := cr8Presentation.relatorSet) i)⁻¹, by
      rw [map_inv, cr8ToCr13_of]; rfl⟩)
    (fun _ _ hx hy ↦ by
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x * y', by rw [map_mul, hx, hy', ← map_mul]⟩)

/-- The 13-relator `CR` group `crPresentation.Group` is finite. -/
theorem finite_crPresentation : Finite crPresentation.Group :=
  @Finite.of_surjective _ _ finite_cr8Presentation cr8ToCr13 cr8ToCr13_surjective

private lemma two_pow_thirteen_le_natCard_crPresentation :
    2 ^ 13 ≤ Nat.card crPresentation.Group := by
  have : Finite crPresentation.Group := finite_crPresentation
  let Φ : crPresentation.Group →* FreeBurnsideGroup.b24PermModel × Equiv.Perm (Fin 64) :=
    crToB24Perm.prod crPermHom64
  let H := Φ.range
  let fstHom : H →* FreeBurnsideGroup.b24PermModel := (MonoidHom.fst _ _).comp H.subtype
  have hfst_surj : Function.Surjective fstHom := fun y ↦ by
    obtain ⟨g, hg⟩ := crToB24Perm_surjective y
    exact ⟨⟨Φ g, g, rfl⟩, hg⟩
  let z : crPresentation.Group :=
    (PresentedGroup.of (rels := crPresentation.relatorSet) (0 : Fin 2) ^ 2 *
      PresentedGroup.of (rels := crPresentation.relatorSet) (1 : Fin 2) ^ 2) ^ 4
  have hz_ker : (⟨Φ z, z, rfl⟩ : H) ∈ fstHom.ker := by
    rw [MonoidHom.mem_ker]
    change crToB24Perm z = 1
    dsimp only [z]
    rw [map_pow]
    exact FreeBurnsideGroup.hasExponentDividing_b24PermModel.2 _
  have hz_ne : (⟨⟨Φ z, z, rfl⟩, hz_ker⟩ : fstHom.ker) ≠ 1 := by
    intro h
    have h2 : crPermHom64 z = 1 := by
      have hfst := congrArg (fun x : fstHom.ker ↦ x.1.1.2) h
      simpa [Φ, z] using hfst
    exact crPermHom64_aabb_pow_four_ne_one h2
  have : Finite H := inferInstance
  have : Fintype fstHom.ker := Fintype.ofFinite _
  have hker_gt : 1 < Nat.card fstHom.ker := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨⟨Φ z, z, rfl⟩, hz_ker⟩, 1, hz_ne⟩
  have hidx_card : fstHom.ker.index = Nat.card FreeBurnsideGroup.b24PermModel := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fstHom hfst_surj).toEquiv
  have hcardH : 2 ^ 13 ≤ Nat.card H := by
    rw [← fstHom.ker.card_mul_index, hidx_card, FreeBurnsideGroup.natCard_b24PermModel]
    have hker2 : 2 ≤ Nat.card fstHom.ker := hker_gt
    calc
      2 ^ 13 = 2 * 2 ^ 12 := by decide
      _ ≤ Nat.card fstHom.ker * 2 ^ 12 := Nat.mul_le_mul_right _ hker2
  exact hcardH.trans (Nat.card_le_card_of_surjective Φ.rangeRestrict
    (MonoidHom.rangeRestrict_surjective Φ))

/-- Exact order of the 13-relator `CR` group: `Nat.card crPresentation.Group = 2 ^ 13` (`8192`). -/
theorem natCard_crPresentation : Nat.card crPresentation.Group = 2 ^ 13 := by
  have : Finite cr8Presentation.Group := finite_cr8Presentation
  have : Finite crPresentation.Group := finite_crPresentation
  have hup : Nat.card crPresentation.Group ≤ 2 ^ 13 :=
    (Nat.card_le_card_of_surjective _ cr8ToCr13_surjective).trans natCard_cr8Presentation_le
  exact le_antisymm hup two_pow_thirteen_le_natCard_crPresentation

/-- Exact order relation `|G_CR| = 2 |B(2, 4)|` for the 13-relator `CR` group. -/
theorem natCard_crPresentation_eq_two_mul_b24 :
    Nat.card crPresentation.Group = 2 * Nat.card (FreeBurnsideGroup 2 4) := by
  rw [natCard_crPresentation, FreeBurnsideGroup.natCard_freeBurnsideGroup_two_four]
  decide

/-- Exact order of the 8-relator reduction `cr8Presentation.Group`: `2 ^ 13` (`8192`). -/
theorem natCard_cr8Presentation : Nat.card cr8Presentation.Group = 2 ^ 13 := by
  have : Finite cr8Presentation.Group := finite_cr8Presentation
  have hlow : 2 ^ 13 ≤ Nat.card cr8Presentation.Group := by
    rw [← natCard_crPresentation]
    exact Nat.card_le_card_of_surjective _ cr8ToCr13_surjective
  exact le_antisymm natCard_cr8Presentation_le hlow

/-- `PresentedGroup.cr8ToCr13` is a multiplicative isomorphism between `cr8Presentation.Group`
and `crPresentation.Group`. -/
noncomputable def cr8PresentationEquivCrPresentation :
    cr8Presentation.Group ≃* crPresentation.Group :=
  MulEquiv.ofBijective cr8ToCr13
    (@Function.Surjective.bijective_of_nat_card_le _ _ finite_cr8Presentation
      cr8ToCr13 cr8ToCr13_surjective
      (by rw [natCard_cr8Presentation, natCard_crPresentation]))

/-- Applying `cr8PresentationEquivCrPresentation` agrees with `cr8ToCr13`. -/
@[simp, grind =]
theorem cr8PresentationEquivCrPresentation_apply (x : cr8Presentation.Group) :
    cr8PresentationEquivCrPresentation x = cr8ToCr13 x := (rfl)

/-- The 8 relators of `cr8Relators` generate the exact same normal subgroup of `FreeGroup (Fin 2)`
as all 13 relators of `cr13Relators`. -/
theorem normalClosure_cr8Relators_eq_cr13Relators :
    Subgroup.normalClosure cr8Relators = Subgroup.normalClosure cr13Relators := by
  refine le_antisymm (Subgroup.normalClosure_mono cr8Relators_subset_cr13Relators) ?_
  refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
  have hcomp : cr8ToCr13.comp (PresentedGroup.mk cr8Presentation.relatorSet) =
      PresentedGroup.mk crPresentation.relatorSet := by
    ext i
    exact cr8ToCr13_of i
  have hr1 : PresentedGroup.mk crPresentation.relatorSet r = 1 := by
    apply PresentedGroup.one_of_mem
    rw [crPresentation_relatorSet]
    exact hr
  have hmk : PresentedGroup.mk cr8Presentation.relatorSet r = 1 := by
    apply MulEquiv.injective cr8PresentationEquivCrPresentation
    rw [cr8PresentationEquivCrPresentation_apply]
    have happ := DFunLike.congr_fun hcomp r
    change cr8ToCr13 (PresentedGroup.mk cr8Presentation.relatorSet r) =
      PresentedGroup.mk crPresentation.relatorSet r at happ
    rw [happ, hr1, map_one]
  have hmem : r ∈ Subgroup.normalClosure cr8Presentation.relatorSet :=
    PresentedGroup.mk_eq_one_iff.mp hmk
  rwa [cr8Presentation_relatorSet] at hmem

/-- `FreeGroup.fifthEngelWord` lies in the normal closure of the 8 relators `cr8Relators`. -/
theorem fifthEngelWord_mem_normalClosure_cr8 :
    FreeGroup.fifthEngelWord ∈ Subgroup.normalClosure cr8Relators := by
  rw [normalClosure_cr8Relators_eq_cr13Relators]
  exact fifthEngelWord_mem_normalClosure_cr13

/-- `FreeGroup.fifthEngelWord` is trivial in `PresentedGroup cr8Relators`. -/
theorem mk_cr8Relators_fifthEngelWord :
    PresentedGroup.mk cr8Relators FreeGroup.fifthEngelWord = 1 :=
  PresentedGroup.mk_eq_one_iff.mpr fifthEngelWord_mem_normalClosure_cr8

/-- Strict separation from $B(2, 4)$: $(a^2 b^2)^4 \neq 1$ in `crPresentation.Group`. -/
theorem crPresentation_aabb_pow_four_ne_one :
    (PresentedGroup.of (rels := crPresentation.relatorSet) (0 : Fin 2) ^ 2 *
      PresentedGroup.of (rels := crPresentation.relatorSet) (1 : Fin 2) ^ 2) ^ 4 ≠
      (1 : crPresentation.Group) := fun h ↦
  crPermHom64_aabb_pow_four_ne_one (by rw [h, map_one])

/-- `crProofWord` is generated from `ReducedProofWord.empty` by relator-append and conjugation moves
over fourth powers. -/
theorem crProofWord_generatedFromEmpty :
    GeneratedFromEmpty {w ^ 4 | w : FreeGroup (Fin 2)} crProofWord := by
  refine theorem1_reducedProofWord_generatedFromEmpty fun rs hrs ↦ ?_
  rw [crProofWord_rels, List.mem_map] at hrs
  obtain ⟨b, _, rfl⟩ := hrs
  exact ⟨FreeGroup.mk b, rfl⟩

/-- Combined characterization of the `CR` presentation: `crPresentation.Group` is finite of order
$2^{13} = 2 |B(2,4)|$, admits a strict 8-relator subset `cr8Relators ⊆ cr13Relators` generating the
identical normal closure and isomorphic presented group, and strictly avoids $B(2,4)$ via
$(a^2 b^2)^4 \neq 1$. -/
theorem crPresentation_two_mul_b24_and_reducible_to_eight :
    Finite crPresentation.Group ∧
    Nat.card crPresentation.Group = 2 ^ 13 ∧
    Nat.card crPresentation.Group = 2 * Nat.card (FreeBurnsideGroup 2 4) ∧
    cr8Bases.length = 8 ∧
    cr8Relators ⊆ cr13Relators ∧
    Subgroup.normalClosure cr8Relators = Subgroup.normalClosure cr13Relators ∧
    Nonempty (cr8Presentation.Group ≃* crPresentation.Group) ∧
    (PresentedGroup.of (rels := crPresentation.relatorSet) (0 : Fin 2) ^ 2 *
      PresentedGroup.of (rels := crPresentation.relatorSet) (1 : Fin 2) ^ 2) ^ 4 ≠
      (1 : crPresentation.Group) :=
  ⟨finite_crPresentation, natCard_crPresentation, natCard_crPresentation_eq_two_mul_b24,
    rfl, cr8Relators_subset_cr13Relators, normalClosure_cr8Relators_eq_cr13Relators,
    ⟨cr8PresentationEquivCrPresentation⟩, crPresentation_aabb_pow_four_ne_one⟩

end PresentedGroup

end Papers.arxiv_2401_13859

end
