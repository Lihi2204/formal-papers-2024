module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Sentinelli, "Reflections and
   quotients in Coxeter groups", arXiv:2405.10985, https://arxiv.org/abs/2405.10985. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10985.ParabolicBruhat

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Boolean Posets of Parabolic Quotient Reflection Inversions

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`. For `w : W` and `K : Set B`, consider the family of left reflection inversion sets
of minimal coset representatives
`cs.quotientInversionFamily w K = {T_L(w^{K ∪ J}) : J ⊆ cs.rightDescents w} ⊆ Set W`,
ordered by subset inclusion. Without any finiteness or decidability assumptions on `B` or `W`, this
module establishes the Boolean-poset structure, atom characterization, and maximal-quotient union
minimality from `main.tex`:

1. **Parabolic quotient inversion families**: definition, reflection-subset property, finiteness,
   and canonical `OrderBot` / `OrderTop` structure on `cs.quotientInversionFamily w K`.
2. **Antitone bijection and Boolean order isomorphisms**: for `K ⊆ (cs.rightDescents w)ᶜ` and
   `I, J ⊆ cs.rightDescents w`, inclusion `T_L(w^{K ∪ I}) ⊆ T_L(w^{K ∪ J})` is equivalent to
   `J ⊆ I`, yielding an explicit `Classical.choose`-free order isomorphism
   `cs.quotientInversionOrderIsoSetRightDescents w hK` onto `Set (cs.rightDescents w)`, an order
   isomorphism `cs.quotientInversionOrderIsoBool w hK` onto the finite Boolean poset
   `Set (Fin (cs.rightDescents w).ncard)`, and the cardinality identity
   `(cs.quotientInversionFamily w K).ncard = 2 ^ (cs.rightDescents w).ncard`.
3. **Atoms and union minimality**: the atoms of `cs.quotientInversionFamily w (cs.rightDescents w)ᶜ`
   are precisely `cs.leftInversions (cs.maxParabolicProj s w)` for `s ∈ cs.rightDescents w`, and for
   each `s ∈ cs.rightDescents w` the reflection `w * cs.simple s * w⁻¹` separates
   `cs.leftInversions (cs.maxParabolicProj s w)` from the union over `r ∈ cs.rightDescents w \ {s}`.

## Main declarations

* `CoxeterSystem.quotientInversionFamily`: the family
  `{T_L(w^{K ∪ J}) : J ⊆ cs.rightDescents w}` of left reflection inversion sets, finite and
  contained in `{t : W | cs.IsReflection t}`.
* `CoxeterSystem.leftInversions_minimalCosetRep_union_subset_iff`,
  `CoxeterSystem.leftInversions_minimalCosetRep_union_eq_iff`: antitone inclusion and injectivity of
  `J ↦ cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)` on subsets of `cs.rightDescents w` when
  `K ⊆ (cs.rightDescents w)ᶜ`.
* `CoxeterSystem.quotientInversionOrderIsoSetRightDescents`,
  `CoxeterSystem.quotientInversionOrderIsoBool`,
  `CoxeterSystem.ncard_quotientInversionFamily`: canonical order isomorphisms onto
  `Set (cs.rightDescents w)` and `Set (Fin (cs.rightDescents w).ncard)` and cardinality `2 ^ n`.
* `CoxeterSystem.isAtom_quotientInversionFamily_compl_iff`: characterization of the atoms of
  `cs.quotientInversionFamily w (cs.rightDescents w)ᶜ` as
  `cs.leftInversions (cs.maxParabolicProj s w)` for `s ∈ cs.rightDescents w`.
* `CoxeterSystem.conj_simple_mem_leftInversions_maxParabolicProj_sdiff`,
  `CoxeterSystem.biUnion_leftInversions_maxParabolicProj_eq_iff`: separation of maximal-quotient
  left inversion sets by `w * cs.simple s * w⁻¹` and index-minimality of their union over
  `cs.rightDescents w`.

## Source correspondence

`main.tex`:

* Section 2 definition of `\mathcal{T}^K_w` (lines 288–291):
  `CoxeterSystem.quotientInversionFamily`,
  `CoxeterSystem.quotientInversionFamily_subset_reflections`,
  `CoxeterSystem.finite_quotientInversionFamily`.
* `\label{prop minimale}` (lines 293–315):
  `CoxeterSystem.conj_simple_mem_leftInversions_minimalCosetRep_union_iff`,
  `CoxeterSystem.leftInversions_minimalCosetRep_union_subset_iff`,
  `CoxeterSystem.leftInversions_minimalCosetRep_union_eq_iff`,
  `CoxeterSystem.quotientInversionOrderIsoSetRightDescents`,
  `CoxeterSystem.quotientInversionOrderIsoBool`,
  `CoxeterSystem.ncard_quotientInversionFamily`.
* Atom characterization and union minimality (lines 316–318):
  `CoxeterSystem.isAtom_quotientInversionFamily_compl_iff`,
  `CoxeterSystem.conj_simple_mem_leftInversions_maxParabolicProj_sdiff`,
  `CoxeterSystem.biUnion_leftInversions_maxParabolicProj_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace CoxeterSystem

/-! ### The family `\mathcal{T}^K_w` of parabolic quotient inversion sets -/

section QuotientInversionFamily

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For `w : W` and `K : Set B`, `cs.quotientInversionFamily w K` is the family
`{T_L(w^{K ∪ J}) : J ⊆ cs.rightDescents w}` of left reflection inversion sets of minimal coset
representatives modulo `K ∪ J` as `J` ranges over subsets of `cs.rightDescents w`. Coerced to a
subtype, it carries the canonical subset-inclusion `PartialOrder`. -/
def quotientInversionFamily (w : W) (K : Set B) : Set (Set W) :=
  {X : Set W |
    ∃ J ⊆ cs.rightDescents w, X = cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)}

/-- Definitional unfolding of `CoxeterSystem.quotientInversionFamily`. -/
theorem quotientInversionFamily_def (w : W) (K : Set B) :
    cs.quotientInversionFamily w K =
      {X : Set W |
        ∃ J ⊆ cs.rightDescents w, X = cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)} :=
  (rfl)

@[simp, grind =]
theorem mem_quotientInversionFamily {w : W} {K : Set B} {X : Set W} :
    X ∈ cs.quotientInversionFamily w K ↔
      ∃ J ⊆ cs.rightDescents w, X = cs.leftInversions (cs.minimalCosetRep (K ∪ J) w) :=
  Iff.rfl

/-- Whenever `J ⊆ cs.rightDescents w`, the left reflection inversion set
`cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)` belongs to `cs.quotientInversionFamily w K`. -/
theorem leftInversions_minimalCosetRep_union_mem_quotientInversionFamily (w : W) (K : Set B)
    {J : Set B} (hJ : J ⊆ cs.rightDescents w) :
    cs.leftInversions (cs.minimalCosetRep (K ∪ J) w) ∈ cs.quotientInversionFamily w K :=
  ⟨J, hJ, rfl⟩

/-- Taking `J = ∅` shows that `cs.leftInversions (cs.minimalCosetRep K w)` belongs to
`cs.quotientInversionFamily w K`. -/
theorem leftInversions_minimalCosetRep_mem_quotientInversionFamily (w : W) (K : Set B) :
    cs.leftInversions (cs.minimalCosetRep K w) ∈ cs.quotientInversionFamily w K :=
  ⟨∅, Set.empty_subset _, by rw [Set.union_empty]⟩

/-- The family `cs.quotientInversionFamily w K` is always nonempty. -/
theorem quotientInversionFamily_nonempty (w : W) (K : Set B) :
    (cs.quotientInversionFamily w K).Nonempty :=
  ⟨_, cs.leftInversions_minimalCosetRep_mem_quotientInversionFamily w K⟩

/-- Every set in `cs.quotientInversionFamily w K` consists entirely of reflections of `cs`. -/
theorem quotientInversionFamily_subset_reflections {w : W} {K : Set B} {X : Set W}
    (hX : X ∈ cs.quotientInversionFamily w K) :
    X ⊆ {t : W | cs.IsReflection t} := by
  obtain ⟨_, -, rfl⟩ := cs.mem_quotientInversionFamily.mp hX
  intro _ ht
  exact cs.isReflection_of_mem_leftInversions ht

/-- Representation of `cs.quotientInversionFamily w K` as the image of `𝒫 (cs.rightDescents w)`
under `J ↦ cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)`. -/
theorem quotientInversionFamily_eq_image_powerset (w : W) (K : Set B) :
    cs.quotientInversionFamily w K =
      (fun J ↦ cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)) '' 𝒫 (cs.rightDescents w) := by
  ext X
  rw [cs.mem_quotientInversionFamily, Set.mem_image]
  exact ⟨fun ⟨J, hJ, hX⟩ ↦ ⟨J, hJ, hX.symm⟩, fun ⟨J, hJ, hX⟩ ↦ ⟨J, hJ, hX.symm⟩⟩

/-- For every `w : W` and `K : Set B`, the family `cs.quotientInversionFamily w K` is finite. -/
theorem finite_quotientInversionFamily (w : W) (K : Set B) :
    (cs.quotientInversionFamily w K).Finite := by
  rw [cs.quotientInversionFamily_eq_image_powerset]
  exact (cs.finite_rightDescents w).powerset.image _

/-- Canonical least element of `cs.quotientInversionFamily w K`, attained at
`J = cs.rightDescents w`. -/
noncomputable instance instOrderBotQuotientInversionFamily (w : W) (K : Set B) :
    OrderBot (cs.quotientInversionFamily w K) where
  bot := ⟨cs.leftInversions (cs.minimalCosetRep (K ∪ cs.rightDescents w) w),
    cs.leftInversions_minimalCosetRep_union_mem_quotientInversionFamily w K Set.Subset.rfl⟩
  bot_le := by
    rintro ⟨_, ⟨J, hJ, rfl⟩⟩
    exact cs.rightWeakLE_iff_leftInversions_subset.mp
      (cs.minimalCosetRep_rightWeakLE_minimalCosetRep_of_subset
        (Set.union_subset_union_right K hJ) w)

/-- The underlying set of `⊥ : cs.quotientInversionFamily w K` is
`cs.leftInversions (cs.minimalCosetRep (K ∪ cs.rightDescents w) w)`. -/
theorem coe_bot_quotientInversionFamily (w : W) (K : Set B) :
    ((⊥ : cs.quotientInversionFamily w K) : Set W) =
      cs.leftInversions (cs.minimalCosetRep (K ∪ cs.rightDescents w) w) :=
  (rfl)

/-- For `K = (cs.rightDescents w)ᶜ`, the least element of `cs.quotientInversionFamily w K` is the
empty set `∅`. -/
@[simp]
theorem coe_bot_quotientInversionFamily_compl (w : W) :
    ((⊥ : cs.quotientInversionFamily w (cs.rightDescents w)ᶜ) : Set W) = ∅ := by
  rw [cs.coe_bot_quotientInversionFamily, Set.compl_union_self, cs.minimalCosetRep_univ,
    cs.leftInversions_one]

/-- Canonical greatest element of `cs.quotientInversionFamily w K`, attained at `J = ∅`. -/
noncomputable instance instOrderTopQuotientInversionFamily (w : W) (K : Set B) :
    OrderTop (cs.quotientInversionFamily w K) where
  top := ⟨cs.leftInversions (cs.minimalCosetRep K w),
    cs.leftInversions_minimalCosetRep_mem_quotientInversionFamily w K⟩
  le_top := by
    rintro ⟨_, ⟨J, -, rfl⟩⟩
    exact cs.rightWeakLE_iff_leftInversions_subset.mp
      (cs.minimalCosetRep_rightWeakLE_minimalCosetRep_of_subset
        (Set.subset_union_left (t := J)) w)

/-- The underlying set of `⊤ : cs.quotientInversionFamily w K` is
`cs.leftInversions (cs.minimalCosetRep K w)`. -/
theorem coe_top_quotientInversionFamily (w : W) (K : Set B) :
    ((⊤ : cs.quotientInversionFamily w K) : Set W) =
      cs.leftInversions (cs.minimalCosetRep K w) :=
  (rfl)

/-- For `K = (cs.rightDescents w)ᶜ`, the greatest element of `cs.quotientInversionFamily w K` is
`cs.leftInversions w`. -/
@[simp]
theorem coe_top_quotientInversionFamily_compl (w : W) :
    ((⊤ : cs.quotientInversionFamily w (cs.rightDescents w)ᶜ) : Set W) = cs.leftInversions w := by
  rw [cs.coe_top_quotientInversionFamily, cs.minimalCosetRep_compl_rightDescents]

end QuotientInversionFamily

/-! ### Antitone bijection and explicit Boolean order isomorphisms -/

section BooleanOrderIso

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- When `K ⊆ (cs.rightDescents w)ᶜ`, a conjugated simple reflection `w * cs.simple s * w⁻¹` for
`s ∈ cs.rightDescents w` lies in `cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)` if and only if
`s ∉ J`. -/
theorem conj_simple_mem_leftInversions_minimalCosetRep_union_iff {w : W} {K J : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) {s : B} (hs : s ∈ cs.rightDescents w) :
    w * cs.simple s * w⁻¹ ∈ cs.leftInversions (cs.minimalCosetRep (K ∪ J) w) ↔ s ∉ J := by
  rw [cs.conj_simple_mem_leftInversions_minimalCosetRep_iff_notMem (K ∪ J) hs, Set.mem_union,
    not_or, and_iff_right (fun hsK ↦ hK hsK hs)]

/-- Antitone inclusion criterion: when `K ⊆ (cs.rightDescents w)ᶜ` and `J ⊆ cs.rightDescents w`,
`cs.leftInversions (cs.minimalCosetRep (K ∪ I) w)` is contained in
`cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)` if and only if `J ⊆ I`. -/
theorem leftInversions_minimalCosetRep_union_subset_iff {w : W} {K I J : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (hJ : J ⊆ cs.rightDescents w) :
    cs.leftInversions (cs.minimalCosetRep (K ∪ I) w) ⊆
      cs.leftInversions (cs.minimalCosetRep (K ∪ J) w) ↔ J ⊆ I := by
  refine ⟨fun hsub s hsJ ↦ ?_, fun hJI ↦ ?_⟩
  · by_contra hsI
    have hs : s ∈ cs.rightDescents w := hJ hsJ
    have hmemI : w * cs.simple s * w⁻¹ ∈ cs.leftInversions (cs.minimalCosetRep (K ∪ I) w) :=
      (cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hs).mpr hsI
    exact (cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hs).mp (hsub hmemI) hsJ
  · exact cs.rightWeakLE_iff_leftInversions_subset.mp
      (cs.minimalCosetRep_rightWeakLE_minimalCosetRep_of_subset
        (Set.union_subset_union_right K hJI) w)

/-- Injectivity of `J ↦ cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)` on subsets of
`cs.rightDescents w` whenever `K ⊆ (cs.rightDescents w)ᶜ`. -/
theorem leftInversions_minimalCosetRep_union_eq_iff {w : W} {K I J : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (hI : I ⊆ cs.rightDescents w)
    (hJ : J ⊆ cs.rightDescents w) :
    cs.leftInversions (cs.minimalCosetRep (K ∪ I) w) =
      cs.leftInversions (cs.minimalCosetRep (K ∪ J) w) ↔ I = J := by
  rw [Set.Subset.antisymm_iff, cs.leftInversions_minimalCosetRep_union_subset_iff hK hJ,
    cs.leftInversions_minimalCosetRep_union_subset_iff hK hI, and_comm, ← Set.Subset.antisymm_iff]

/-- Canonical order isomorphism between `cs.quotientInversionFamily w K` and the power set
`Set (cs.rightDescents w)` (both ordered by inclusion) for `K ⊆ (cs.rightDescents w)ᶜ`. The forward
map sends `X` to `{s : cs.rightDescents w | w * cs.simple s.1 * w⁻¹ ∈ X.1}` without choice, and the
inverse map sends `S` to `T_L(w^{K ∪ (D_R(w) \ S)})`. -/
noncomputable def quotientInversionOrderIsoSetRightDescents (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) :
    cs.quotientInversionFamily w K ≃o Set (cs.rightDescents w) where
  toFun X := {s : cs.rightDescents w | w * cs.simple s.1 * w⁻¹ ∈ (X : Set W)}
  invFun S :=
    ⟨cs.leftInversions (cs.minimalCosetRep (K ∪ (cs.rightDescents w \ Subtype.val '' S)) w),
      cs.leftInversions_minimalCosetRep_union_mem_quotientInversionFamily w K Set.sdiff_subset⟩
  left_inv := by
    rintro ⟨X, ⟨J, hJ, rfl⟩⟩
    apply Subtype.ext
    suffices hdiff :
        cs.rightDescents w \
          Subtype.val '' {s : cs.rightDescents w |
            w * cs.simple s.1 * w⁻¹ ∈ cs.leftInversions (cs.minimalCosetRep (K ∪ J) w)} = J by
      dsimp only
      rw [hdiff]
    ext b
    simp only [Set.mem_sdiff, Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨hb, hnot⟩ ↦ ?_, fun hbJ ↦ ?_⟩
    · by_contra hbJ
      exact hnot ⟨b, hb,
        (cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hb).mpr hbJ, rfl⟩
    · refine ⟨hJ hbJ, ?_⟩
      rintro ⟨_, hb, hmem, rfl⟩
      exact (cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hb).mp hmem hbJ
  right_inv S := by
    ext ⟨s, hs⟩
    dsimp only
    rw [Set.mem_ofPred,
      cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hs, Set.mem_sdiff]
    refine ⟨fun h ↦ by_contra fun hsS ↦
      h ⟨hs, fun ⟨⟨_, _⟩, hyS, rfl⟩ ↦ hsS hyS⟩, ?_⟩
    rintro hsS ⟨_, hnot⟩
    exact hnot ⟨⟨s, hs⟩, hsS, rfl⟩
  map_rel_iff' {X Y} := by
    refine ⟨fun hle ↦ ?_, fun hle s hs ↦ hle hs⟩
    obtain ⟨I, -, hX⟩ := cs.mem_quotientInversionFamily.mp X.2
    obtain ⟨J, hJ, hY⟩ := cs.mem_quotientInversionFamily.mp Y.2
    change (X : Set W) ⊆ (Y : Set W)
    rw [hX, hY, cs.leftInversions_minimalCosetRep_union_subset_iff hK hJ]
    intro s hsJ
    by_contra hsI
    have hs : s ∈ cs.rightDescents w := hJ hsJ
    have hmemX : w * cs.simple s * w⁻¹ ∈ (X : Set W) := by
      rw [hX, cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hs]
      exact hsI
    have hmemY : w * cs.simple s * w⁻¹ ∈ (Y : Set W) := @hle ⟨s, hs⟩ hmemX
    rw [hY, cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hs] at hmemY
    exact hmemY hsJ

@[simp, grind =]
theorem quotientInversionOrderIsoSetRightDescents_apply (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (X : cs.quotientInversionFamily w K) :
    cs.quotientInversionOrderIsoSetRightDescents w hK X =
      {s : cs.rightDescents w | w * cs.simple s.1 * w⁻¹ ∈ (X : Set W)} :=
  (rfl)

@[simp, grind =]
theorem coe_quotientInversionOrderIsoSetRightDescents_symm_apply (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (S : Set (cs.rightDescents w)) :
    (((cs.quotientInversionOrderIsoSetRightDescents w hK).symm S :
        cs.quotientInversionFamily w K) : Set W) =
      cs.leftInversions (cs.minimalCosetRep (K ∪ (cs.rightDescents w \ Subtype.val '' S)) w) :=
  (rfl)

/-- Subtype-valued inverse evaluation of `CoxeterSystem.quotientInversionOrderIsoSetRightDescents`.
-/
theorem quotientInversionOrderIsoSetRightDescents_symm_apply (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (S : Set (cs.rightDescents w)) :
    (cs.quotientInversionOrderIsoSetRightDescents w hK).symm S =
      ⟨cs.leftInversions (cs.minimalCosetRep (K ∪ (cs.rightDescents w \ Subtype.val '' S)) w),
        cs.leftInversions_minimalCosetRep_union_mem_quotientInversionFamily w K
          Set.sdiff_subset⟩ :=
  (rfl)

/-- Evaluating `cs.quotientInversionOrderIsoSetRightDescents w hK` on `T_L(w^{K ∪ J})` recovers the
complement `{s : cs.rightDescents w | s.1 ∉ J}` of `J` inside `cs.rightDescents w`. -/
theorem quotientInversionOrderIsoSetRightDescents_mk (w : W) {K J : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (hJ : J ⊆ cs.rightDescents w) :
    cs.quotientInversionOrderIsoSetRightDescents w hK
      ⟨cs.leftInversions (cs.minimalCosetRep (K ∪ J) w),
        cs.leftInversions_minimalCosetRep_union_mem_quotientInversionFamily w K hJ⟩ =
      {s : cs.rightDescents w | s.1 ∉ J} := by
  ext ⟨s, hs⟩
  change w * cs.simple s * w⁻¹ ∈ cs.leftInversions (cs.minimalCosetRep (K ∪ J) w) ↔ s ∉ J
  exact cs.conj_simple_mem_leftInversions_minimalCosetRep_union_iff hK hs

/-- Canonical bijection between the finite simple right descent set `cs.rightDescents w` and
`Fin (cs.rightDescents w).ncard`. -/
noncomputable def equivFinRightDescents (w : W) :
    cs.rightDescents w ≃ Fin (cs.rightDescents w).ncard :=
  have : Finite (cs.rightDescents w) := (cs.finite_rightDescents w).to_subtype
  Finite.equivFinOfCardEq (Nat.card_coe_set_eq (cs.rightDescents w))

/-- Order isomorphism between `cs.quotientInversionFamily w K` (ordered by inclusion) and the
Boolean poset `Set (Fin (cs.rightDescents w).ncard)` (ordered by inclusion) for any `w : W` and
`K ⊆ (cs.rightDescents w)ᶜ`. -/
noncomputable def quotientInversionOrderIsoBool (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) :
    cs.quotientInversionFamily w K ≃o Set (Fin (cs.rightDescents w).ncard) :=
  (cs.quotientInversionOrderIsoSetRightDescents w hK).trans
    (cs.equivFinRightDescents w).toOrderIsoSet

/-- Definitional unfolding of `CoxeterSystem.quotientInversionOrderIsoBool`. -/
theorem quotientInversionOrderIsoBool_def (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) :
    cs.quotientInversionOrderIsoBool w hK =
      (cs.quotientInversionOrderIsoSetRightDescents w hK).trans
        (cs.equivFinRightDescents w).toOrderIsoSet :=
  (rfl)

@[simp]
theorem quotientInversionOrderIsoBool_apply (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (X : cs.quotientInversionFamily w K) :
    cs.quotientInversionOrderIsoBool w hK X =
      cs.equivFinRightDescents w ''
        {s : cs.rightDescents w | w * cs.simple s.1 * w⁻¹ ∈ (X : Set W)} :=
  (rfl)

@[simp]
theorem coe_quotientInversionOrderIsoBool_symm_apply (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (A : Set (Fin (cs.rightDescents w).ncard)) :
    (((cs.quotientInversionOrderIsoBool w hK).symm A :
        cs.quotientInversionFamily w K) : Set W) =
      cs.leftInversions (cs.minimalCosetRep
        (K ∪ (cs.rightDescents w \ Subtype.val '' ((cs.equivFinRightDescents w).symm '' A))) w) :=
  (rfl)

/-- Subtype-valued inverse evaluation of `CoxeterSystem.quotientInversionOrderIsoBool`. -/
theorem quotientInversionOrderIsoBool_symm_apply (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (A : Set (Fin (cs.rightDescents w).ncard)) :
    (cs.quotientInversionOrderIsoBool w hK).symm A =
      (cs.quotientInversionOrderIsoSetRightDescents w hK).symm
        ((cs.equivFinRightDescents w).symm '' A) :=
  (rfl)

/-- Cardinality formula for `cs.quotientInversionFamily w K`: when `K ⊆ (cs.rightDescents w)ᶜ`, the
number of distinct left inversion sets `T_L(w^{K ∪ J})` for `J ⊆ cs.rightDescents w` is
`2 ^ (cs.rightDescents w).ncard`. -/
theorem ncard_quotientInversionFamily (w : W) {K : Set B} (hK : K ⊆ (cs.rightDescents w)ᶜ) :
    (cs.quotientInversionFamily w K).ncard = 2 ^ (cs.rightDescents w).ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (cs.quotientInversionOrderIsoBool w hK).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

end BooleanOrderIso

/-! ### Atoms of `\mathcal{T}^{S \setminus D_R(w)}_w` and maximal-quotient union minimality -/

section AtomsAndMinimality

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For any `s ∈ cs.rightDescents w`, the union of `(cs.rightDescents w)ᶜ` with
`cs.rightDescents w \ {s}` equals the complement `{s}ᶜ`. -/
theorem compl_rightDescents_union_sdiff_singleton {w : W} {s : B}
    (hs : s ∈ cs.rightDescents w) :
    (cs.rightDescents w)ᶜ ∪ (cs.rightDescents w \ {s}) = {s}ᶜ := by
  ext b
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hb : b ∈ cs.rightDescents w
  · simp [hb]
  · refine ⟨fun _ hbs ↦ hb (hbs ▸ hs), fun _ ↦ Or.inl hb⟩

/-- For every `s ∈ cs.rightDescents w`, the maximal-quotient left inversion set
`cs.leftInversions (cs.maxParabolicProj s w)` belongs to
`cs.quotientInversionFamily w (cs.rightDescents w)ᶜ`. -/
theorem leftInversions_maxParabolicProj_mem_quotientInversionFamily_compl {w : W} {s : B}
    (hs : s ∈ cs.rightDescents w) :
    cs.leftInversions (cs.maxParabolicProj s w) ∈
      cs.quotientInversionFamily w (cs.rightDescents w)ᶜ := by
  rw [cs.maxParabolicProj_def, ← cs.compl_rightDescents_union_sdiff_singleton hs]
  exact cs.leftInversions_minimalCosetRep_union_mem_quotientInversionFamily w
    (cs.rightDescents w)ᶜ Set.sdiff_subset

/-- General atom characterization: for any `K ⊆ (cs.rightDescents w)ᶜ`, an element `x` of
`cs.quotientInversionFamily w K` is an atom if and only if its underlying set equals
`cs.leftInversions (cs.minimalCosetRep (K ∪ (cs.rightDescents w \ {s})) w)` for some
`s ∈ cs.rightDescents w`. -/
theorem isAtom_quotientInversionFamily_iff (w : W) {K : Set B}
    (hK : K ⊆ (cs.rightDescents w)ᶜ) (x : cs.quotientInversionFamily w K) :
    IsAtom x ↔
      ∃ s ∈ cs.rightDescents w,
        (x : Set W) =
          cs.leftInversions (cs.minimalCosetRep (K ∪ (cs.rightDescents w \ {s})) w) := by
  let e := cs.quotientInversionOrderIsoSetRightDescents w hK
  rw [← e.isAtom_iff x, Set.isAtom_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, hs⟩, hx⟩
    have hxsymm : x = e.symm {⟨s, hs⟩} := e.eq_symm_apply.mpr hx
    refine ⟨s, hs, ?_⟩
    rw [hxsymm, cs.coe_quotientInversionOrderIsoSetRightDescents_symm_apply, Set.image_singleton]
  · rintro ⟨s, hs, hx⟩
    refine ⟨⟨s, hs⟩, e.eq_symm_apply.mp (Subtype.ext ?_)⟩
    rw [hx, cs.coe_quotientInversionOrderIsoSetRightDescents_symm_apply, Set.image_singleton]

/-- Atom characterization for `cs.quotientInversionFamily w (cs.rightDescents w)ᶜ`: an element `x`
is an atom if and only if `(x : Set W) = cs.leftInversions (cs.maxParabolicProj s w)` for some
simple right descent `s ∈ cs.rightDescents w`. -/
theorem isAtom_quotientInversionFamily_compl_iff (w : W)
    (x : cs.quotientInversionFamily w (cs.rightDescents w)ᶜ) :
    IsAtom x ↔
      ∃ s ∈ cs.rightDescents w, (x : Set W) = cs.leftInversions (cs.maxParabolicProj s w) := by
  rw [cs.isAtom_quotientInversionFamily_iff w Set.Subset.rfl x]
  refine ⟨fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, ?_⟩⟩
  · rwa [cs.compl_rightDescents_union_sdiff_singleton hs, ← cs.maxParabolicProj_def] at hx
  · rwa [cs.compl_rightDescents_union_sdiff_singleton hs, ← cs.maxParabolicProj_def]

/-- Separation of maximal-quotient left inversion sets: for every simple right descent
`s ∈ cs.rightDescents w`, the reflection `w * cs.simple s * w⁻¹` belongs to
`cs.leftInversions (cs.maxParabolicProj s w)` and lies outside
`cs.leftInversions (cs.maxParabolicProj r w)` for all `r ∈ cs.rightDescents w \ {s}`. -/
theorem conj_simple_mem_leftInversions_maxParabolicProj_sdiff {w : W} {s : B}
    (hs : s ∈ cs.rightDescents w) :
    w * cs.simple s * w⁻¹ ∈
      cs.leftInversions (cs.maxParabolicProj s w) \
        ⋃ r ∈ cs.rightDescents w \ {s}, cs.leftInversions (cs.maxParabolicProj r w) := by
  refine ⟨(cs.conj_simple_mem_leftInversions_maxParabolicProj_iff s hs).mpr rfl, ?_⟩
  rw [Set.mem_iUnion₂]
  rintro ⟨r, hr, hmem⟩
  have hsr : s = r := (cs.conj_simple_mem_leftInversions_maxParabolicProj_iff r hs).mp hmem
  exact hr.2 hsr.symm

/-- Index-minimality of the maximal-quotient union over `cs.rightDescents w`: no proper subset
`J ⊆ cs.rightDescents w` realizes the full union
`⋃ r ∈ cs.rightDescents w, cs.leftInversions (cs.maxParabolicProj r w)`. -/
theorem biUnion_leftInversions_maxParabolicProj_eq_iff {w : W} {J : Set B}
    (hJ : J ⊆ cs.rightDescents w) :
    (⋃ r ∈ J, cs.leftInversions (cs.maxParabolicProj r w)) =
      (⋃ r ∈ cs.rightDescents w, cs.leftInversions (cs.maxParabolicProj r w)) ↔
      J = cs.rightDescents w := by
  refine ⟨fun heq ↦ Set.Subset.antisymm hJ fun s hs ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : w * cs.simple s * w⁻¹ ∈
      ⋃ r ∈ cs.rightDescents w, cs.leftInversions (cs.maxParabolicProj r w) :=
    Set.mem_biUnion hs ((cs.conj_simple_mem_leftInversions_maxParabolicProj_iff s hs).mpr rfl)
  rw [← heq, Set.mem_iUnion₂] at hmem
  obtain ⟨r, hrJ, hmr⟩ := hmem
  have hsr : s = r := (cs.conj_simple_mem_leftInversions_maxParabolicProj_iff r hs).mp hmr
  exact hsr ▸ hrJ

end AtomsAndMinimality

/-! ### Non-vacuity witness on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- Concrete non-vacuity witness on the non-abelian Coxeter group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`: the longest element `w = s₀ s₁ s₀` has `2` simple right descents, so
`cs.quotientInversionFamily w (cs.rightDescents w)ᶜ` is order-isomorphic to the 4-element diamond
Boolean lattice `Set (Fin 2)` of cardinality `4`, admits two distinct atoms corresponding to
`cs.maxParabolicProj 0 w` and `cs.maxParabolicProj 1 w`, and separates each maximal-quotient
inversion set over a nonempty complementary descent set. -/
theorem exists_booleanPoset_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ w : Equiv.Perm (Fin 3),
      ∃ a₀ a₁ : cs.quotientInversionFamily w (cs.rightDescents w)ᶜ,
        cs.simple 0 * cs.simple 1 ≠ cs.simple 1 * cs.simple 0 ∧
        (cs.rightDescents w).ncard = 2 ∧
        (cs.quotientInversionFamily w (cs.rightDescents w)ᶜ).ncard = 4 ∧
        IsAtom a₀ ∧
        IsAtom a₁ ∧
        a₀ ≠ a₁ ∧
        (cs.rightDescents w \ {0}).Nonempty ∧
        w * cs.simple 0 * w⁻¹ ∈
          cs.leftInversions (cs.maxParabolicProj 0 w) \
            ⋃ r ∈ cs.rightDescents w \ {0}, cs.leftInversions (cs.maxParabolicProj r w) := by
  let cs := TauCeti.permCoxeterSystem 3
  let s0 : Equiv.Perm (Fin 3) := cs.simple 0
  let s1 : Equiv.Perm (Fin 3) := cs.simple 1
  let w : Equiv.Perm (Fin 3) := s0 * s1 * s0
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hs01_ne_one : s0 * s1 ≠ 1 := fun h ↦
    h01 (cs.simple_injective ((mul_eq_one_iff_eq_inv.mp h).trans (cs.inv_simple 1)))
  have hpow3 : (s0 * s1) ^ 3 = 1 := by
    have hm : CoxeterMatrix.A 2 0 1 = 3 := TauCeti.coxeterMatrixA_eq_three (.inl rfl)
    simpa [s0, s1, hm] using cs.simple_mul_simple_pow 0 1
  have hpow2_ne_one : (s0 * s1) ^ 2 ≠ 1 := fun h2 ↦ hs01_ne_one <| by
    calc s0 * s1 = (s0 * s1) ^ 2 * (s0 * s1) := by rw [h2, one_mul]
      _ = (s0 * s1) ^ 3 := (pow_succ (s0 * s1) 2).symm
      _ = 1 := hpow3
  have hnoncomm : s0 * s1 ≠ s1 * s0 := fun hcomm ↦ hpow2_ne_one <| by
    calc (s0 * s1) ^ 2 = s0 * s1 * (s0 * s1) := pow_two _
      _ = s0 * s1 * (s1 * s0) := by rw [hcomm]
      _ = 1 := by simp [s0, s1, mul_assoc]
  have hbraid : w = s1 * s0 * s1 := by
    have hmul : w * (s1 * s0 * s1) = 1 := by
      simpa [w, pow_succ, pow_zero, one_mul, mul_assoc] using hpow3
    have hinv : (s1 * s0 * s1)⁻¹ = s1 * s0 * s1 := by
      simp [s0, s1, mul_assoc]
    exact (mul_eq_one_iff_eq_inv.mp hmul).trans hinv
  have hs01_len : cs.length (s0 * s1) = 2 := by
    have hle : cs.length (s0 * s1) ≤ 2 := by
      simpa [s0, s1, cs.wordProd_cons] using cs.length_wordProd_le [0, 1]
    have hmod : cs.length (s0 * s1) % 2 = 0 := by
      rw [cs.length_mul_mod_two]
      simp [s0, s1]
    have hne0 : cs.length (s0 * s1) ≠ 0 := mt cs.length_eq_zero_iff.mp hs01_ne_one
    omega
  have hs10_len : cs.length (s1 * s0) = 2 := by
    have hinv : (s0 * s1)⁻¹ = s1 * s0 := by simp [s0, s1]
    rw [← hinv, cs.length_inv, hs01_len]
  have hw_len : cs.length w = 3 := by
    have hle : cs.length w ≤ 3 := by
      simpa [w, s0, s1, cs.wordProd_cons, mul_assoc] using cs.length_wordProd_le [0, 1, 0]
    have hmod : cs.length w % 2 = 1 := by
      dsimp only [w]
      rw [cs.length_mul_mod_two, hs01_len]
      simp [s0]
    have hne1 : cs.length w ≠ 1 := fun h1 ↦ by
      obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp h1
      fin_cases i
      · refine hs01_ne_one ?_
        have := congrArg (fun x ↦ x * s0) hi
        simpa [w, s0, mul_assoc] using this
      · refine hpow2_ne_one ?_
        have := congrArg (fun x ↦ x * s1) hi
        simpa [w, s1, pow_two, mul_assoc] using this
    omega
  have h0 : (0 : Fin 2) ∈ cs.rightDescents w := by
    rw [cs.mem_rightDescents, cs.isRightDescent_iff, hw_len]
    have hcancel : w * cs.simple 0 = s0 * s1 := by simp [w, s0, mul_assoc]
    rw [hcancel, hs01_len]
  have h1 : (1 : Fin 2) ∈ cs.rightDescents w := by
    rw [cs.mem_rightDescents, cs.isRightDescent_iff, hw_len]
    have hcancel : w * cs.simple 1 = s1 * s0 := by
      rw [hbraid]
      simp [s1, mul_assoc]
    rw [hcancel, hs10_len]
  have huniv : cs.rightDescents w = Set.univ := by
    ext i
    simp only [Set.mem_univ, iff_true]
    fin_cases i
    · exact h0
    · exact h1
  have hncard_desc : (cs.rightDescents w).ncard = 2 := by
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hncard_fam : (cs.quotientInversionFamily w (cs.rightDescents w)ᶜ).ncard = 4 := by
    rw [cs.ncard_quotientInversionFamily w Set.Subset.rfl, hncard_desc]
    rfl
  let a₀ : cs.quotientInversionFamily w (cs.rightDescents w)ᶜ :=
    ⟨cs.leftInversions (cs.maxParabolicProj 0 w),
      cs.leftInversions_maxParabolicProj_mem_quotientInversionFamily_compl h0⟩
  let a₁ : cs.quotientInversionFamily w (cs.rightDescents w)ᶜ :=
    ⟨cs.leftInversions (cs.maxParabolicProj 1 w),
      cs.leftInversions_maxParabolicProj_mem_quotientInversionFamily_compl h1⟩
  have hatom0 : IsAtom a₀ :=
    (cs.isAtom_quotientInversionFamily_compl_iff w a₀).mpr ⟨0, h0, rfl⟩
  have hatom1 : IsAtom a₁ :=
    (cs.isAtom_quotientInversionFamily_compl_iff w a₁).mpr ⟨1, h1, rfl⟩
  have hne : a₀ ≠ a₁ := fun heq ↦ by
    have hset : cs.leftInversions (cs.maxParabolicProj 0 w) =
        cs.leftInversions (cs.maxParabolicProj 1 w) := congrArg Subtype.val heq
    have hm0 : w * cs.simple 0 * w⁻¹ ∈ cs.leftInversions (cs.maxParabolicProj 0 w) :=
      (cs.conj_simple_mem_leftInversions_maxParabolicProj_iff 0 h0).mpr rfl
    rw [hset, cs.conj_simple_mem_leftInversions_maxParabolicProj_iff 1 h0] at hm0
    exact h01 hm0
  have hdiff_ne : (cs.rightDescents w \ {0}).Nonempty :=
    ⟨1, h1, by decide⟩
  exact ⟨w, a₀, a₁, hnoncomm, hncard_desc, hncard_fam, hatom0, hatom1, hne, hdiff_ne,
    cs.conj_simple_mem_leftInversions_maxParabolicProj_sdiff h0⟩

end NonVacuity

end CoxeterSystem
