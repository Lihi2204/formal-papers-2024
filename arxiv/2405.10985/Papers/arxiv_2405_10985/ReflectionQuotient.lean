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

/-!
# Reflections, Parabolic Quotients, and Joins in the Right Weak Order

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, without any finiteness or decidability assumptions on `B` or `W`. Building on the
parabolic reflection-inversion decompositions in `Papers.arxiv_2405_10985.ParabolicBruhat`, this
module formalizes the main results of `main.tex` relating left
reflection inversion sets `cs.leftInversions` to projections onto parabolic quotients:

1. **Conjugated quotient inversions along right-weak intervals**: for `u, v : W` and `J : Set B`,
   conjugating `cs.leftInversions (cs.minimalCosetRep J (u⁻¹ * v))` by `u` removes the `v`-conjugate
   of `cs.parabolic J` from the `u`-conjugate of `cs.leftInversions (u⁻¹ * v)`, and lies inside
   `cs.leftInversions (cs.minimalCosetRep J v)` whenever `cs.RightWeakLE u v`.
2. **General parabolic-family reflection-inversion theorem**: if `cs.RightWeakLE u v` and
   `E : Set (Set B)` satisfies `(⋂ J ∈ E, J) = (cs.rightDescents (u⁻¹ * v))ᶜ` (or equivalently
   `⋂₀ E = (cs.rightDescents (u⁻¹ * v))ᶜ`), then `cs.leftInversions v` equals
   `cs.leftInversions u ∪ ⋃ J ∈ E, cs.leftInversions (cs.minimalCosetRep J v)`.
3. **Maximal-quotient formula and projection-set injectivity**: specializing `E` to `{s}ᶜ` for
   `s ∈ cs.rightDescents (u⁻¹ * v)` expresses `cs.leftInversions v` in terms of maximal parabolic
   projections `cs.maxParabolicProj s v`, and shows that every `w : W` is uniquely determined by
   `cs.maxParabolicProjSet w = {cs.maxParabolicProj s w | s ∈ cs.rightDescents w}`.
4. **Join in the right weak order**: in the bundled right weak poset `cs.RightWeak`, every element
   `w : W` is the least upper bound of `{cs.maxParabolicProj s w | s ∈ cs.rightDescents w}`.
5. **Reduced-expression formula and right-weak comparison criterion**: for any reduced word `ω`
   spelling `w`, `cs.leftInversions w` is the union of the left reflection inversions of the maximal
   parabolic projections of prefixes of `ω`; moreover, for `cs.RightWeakLE u v` and
   `cs.RightWeakLE u w`, agreement of `cs.maxParabolicProj s v` and `cs.maxParabolicProj s w` on
   `s ∈ cs.rightDescents (u⁻¹ * v)` implies `cs.RightWeakLE v w`.

## Main declarations

* `CoxeterSystem.conj_leftInversions_minimalCosetRep_inv_mul`,
  `CoxeterSystem.conj_leftInversions_minimalCosetRep_inv_mul_subset`: conjugated quotient
  left-inversion identity and inclusion along a right-weak interval.
* `CoxeterSystem.leftInversions_minimalCosetRep_biInter`,
  `CoxeterSystem.leftInversions_eq_union_biUnion_minimalCosetRep`,
  `CoxeterSystem.leftInversions_eq_union_sInter_minimalCosetRep`: intersection-to-union duality for
  quotient left inversions and the general parabolic-family left-inversion theorem.
* `CoxeterSystem.biInter_compl_singleton_rightDescents`,
  `CoxeterSystem.leftInversions_eq_union_biUnion_maxParabolicProj`,
  `CoxeterSystem.leftInversions_eq_biUnion_maxParabolicProj`: maximal-quotient left-inversion
  formulas along right-weak intervals and from the identity.
* `CoxeterSystem.maxParabolicProjSet`,
  `CoxeterSystem.leftInversions_eq_biUnion_maxParabolicProjSet`,
  `CoxeterSystem.maxParabolicProjSet_injective`: the set of maximal parabolic projections indexed by
  simple right descents and injectivity of `w ↦ cs.maxParabolicProjSet w`.
* `CoxeterSystem.forall_maxParabolicProj_rightWeakLE_iff`,
  `CoxeterSystem.isLUB_rightWeak_maxParabolicProj`,
  `CoxeterSystem.isLUB_rightWeak_setOf_maxParabolicProj`: join of maximal parabolic projections in
  `cs.RightWeak`.
* `CoxeterSystem.leftInversions_wordProd_eq_iUnion_fin_maxParabolicProj`,
  `CoxeterSystem.leftInversions_wordProd_eq_biUnion_take_maxParabolicProj`,
  `CoxeterSystem.leftInversions_eq_biUnion_take_maxParabolicProj`: prefix maximal-quotient formulas
  for left reflection inversions along reduced words.
* `CoxeterSystem.rightWeakLE_iff_forall_maxParabolicProj_rightWeakLE_of_rightWeakLE`,
  `CoxeterSystem.rightWeakLE_of_maxParabolicProj_eq`: relative right-weak comparison criteria via
  maximal parabolic projections.

## Source correspondence

`main.tex`:

* `\label{eq5}` (lines 226–230):
  `CoxeterSystem.conj_leftInversions_minimalCosetRep_inv_mul`,
  `CoxeterSystem.conj_leftInversions_minimalCosetRep_inv_mul_subset`.
* `\label{teorema riflessioni}` (lines 201–204):
  `CoxeterSystem.leftInversions_minimalCosetRep_biInter`,
  `CoxeterSystem.leftInversions_eq_union_biUnion_minimalCosetRep`,
  `CoxeterSystem.leftInversions_eq_union_sInter_minimalCosetRep`.
* `\label{corollario teorema riflessioni}` (lines 125, 242–246):
  `CoxeterSystem.biInter_compl_singleton_rightDescents`,
  `CoxeterSystem.leftInversions_eq_union_biUnion_maxParabolicProj`,
  `CoxeterSystem.leftInversions_eq_biUnion_maxParabolicProj`.
* Uniqueness from maximal-quotient projections (line 261):
  `CoxeterSystem.maxParabolicProjSet`,
  `CoxeterSystem.leftInversions_eq_biUnion_maxParabolicProjSet`,
  `CoxeterSystem.maxParabolicProjSet_injective`.
* `\label{cor join}` (lines 129–133, 264–269):
  `CoxeterSystem.forall_maxParabolicProj_rightWeakLE_iff`,
  `CoxeterSystem.isLUB_rightWeak_maxParabolicProj`,
  `CoxeterSystem.isLUB_rightWeak_setOf_maxParabolicProj`.
* Unlabelled reduced-expression corollary (lines 272–277):
  `CoxeterSystem.leftInversions_wordProd_eq_iUnion_fin_maxParabolicProj`,
  `CoxeterSystem.leftInversions_wordProd_eq_biUnion_take_maxParabolicProj`,
  `CoxeterSystem.leftInversions_eq_biUnion_take_maxParabolicProj`.
* `\label{corollario riflessioni}` (lines 281–286):
  `CoxeterSystem.rightWeakLE_iff_forall_maxParabolicProj_rightWeakLE_of_rightWeakLE`,
  `CoxeterSystem.rightWeakLE_of_maxParabolicProj_eq`.

## Formalization Notes

None.
-/

public section

namespace CoxeterSystem

/-! ### Conjugated quotient inversions along right-weak intervals -/

section ConjInterval

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma conj_injective (w : W) : Function.Injective (fun x : W ↦ w * x * w⁻¹) := by
  intro x y h
  simpa [mul_assoc] using congrArg (fun z ↦ w⁻¹ * z * w) h

private lemma mem_conj_image_iff (w : W) (S : Set W) (t : W) :
    t ∈ (fun x ↦ w * x * w⁻¹) '' S ↔ w⁻¹ * t * w ∈ S := by
  refine ⟨?_, fun h ↦ ⟨w⁻¹ * t * w, h, by group⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa [mul_assoc] using hx

/-- For any `u, v : W` and `J : Set B`, conjugating the left reflection inversions of
`cs.minimalCosetRep J (u⁻¹ * v)` by `u` removes the `v`-conjugate of `cs.parabolic J` from the
`u`-conjugate of `cs.leftInversions (u⁻¹ * v)`. -/
theorem conj_leftInversions_minimalCosetRep_inv_mul (u v : W) (J : Set B) :
    (fun t ↦ u * t * u⁻¹) '' cs.leftInversions (cs.minimalCosetRep J (u⁻¹ * v)) =
      ((fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * v)) \
        ((fun x ↦ v * x * v⁻¹) '' (cs.parabolic J : Set W)) := by
  rw [cs.leftInversions_minimalCosetRep J (u⁻¹ * v), Set.image_sdiff (conj_injective u)]
  congr 1
  rw [← Set.image_comp]
  congr 1
  ext x
  simp only [Function.comp_apply]
  group

/-- When `u` precedes `v` in the right weak order, the `u`-conjugate of the left reflection
inversions of `cs.minimalCosetRep J (u⁻¹ * v)` is contained in
`cs.leftInversions (cs.minimalCosetRep J v)`. -/
theorem conj_leftInversions_minimalCosetRep_inv_mul_subset {u v : W}
    (huv : cs.RightWeakLE u v) (J : Set B) :
    (fun t ↦ u * t * u⁻¹) '' cs.leftInversions (cs.minimalCosetRep J (u⁻¹ * v)) ⊆
      cs.leftInversions (cs.minimalCosetRep J v) := by
  rw [cs.conj_leftInversions_minimalCosetRep_inv_mul u v J, cs.leftInversions_minimalCosetRep J v]
  intro t ht
  refine ⟨?_, ht.2⟩
  rw [cs.leftInversions_eq_union_of_rightWeakLE huv]
  exact Or.inr ht.1

end ConjInterval

/-! ### Reflection inversions from families of parabolic quotients -/

section GeneralQuotientFormula

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For any family `E : Set (Set B)` of generator subsets and any `w : W`, the left reflection
inversions of the minimal coset representative modulo `⋂ J ∈ E, J` equal the union over `J ∈ E` of
the left reflection inversions of `cs.minimalCosetRep J w`. -/
theorem leftInversions_minimalCosetRep_biInter (E : Set (Set B)) (w : W) :
    cs.leftInversions (cs.minimalCosetRep (⋂ J ∈ E, J) w) =
      ⋃ J ∈ E, cs.leftInversions (cs.minimalCosetRep J w) := by
  ext t
  simp only [cs.leftInversions_minimalCosetRep, Set.mem_sdiff, Set.mem_iUnion,
    mem_conj_image_iff, SetLike.mem_coe, cs.mem_parabolic_iff_support_subset,
    Set.subset_iInter₂_iff]
  constructor
  · rintro ⟨ht, hnot⟩
    push Not at hnot
    obtain ⟨J, hJE, hJ⟩ := hnot
    exact ⟨J, hJE, ht, hJ⟩
  · rintro ⟨J, hJE, ht, hJ⟩
    exact ⟨ht, fun hall ↦ hJ (hall J hJE)⟩

/-- `sInter` formulation of `CoxeterSystem.leftInversions_minimalCosetRep_biInter`. -/
theorem leftInversions_minimalCosetRep_sInter (E : Set (Set B)) (w : W) :
    cs.leftInversions (cs.minimalCosetRep (⋂₀ E) w) =
      ⋃ J ∈ E, cs.leftInversions (cs.minimalCosetRep J w) := by
  rw [Set.sInter_eq_biInter, cs.leftInversions_minimalCosetRep_biInter]

/-- Whenever `u` precedes `v` in the right weak order and `E : Set (Set B)` is a family of subsets
whose intersection `(⋂ J ∈ E, J)` equals `(cs.rightDescents (u⁻¹ * v))ᶜ`, the left reflection
inversions of `v` equal the union of `cs.leftInversions u` with the left reflection inversions of
`cs.minimalCosetRep J v` over `J ∈ E`. -/
theorem leftInversions_eq_union_biUnion_minimalCosetRep {u v : W} (huv : cs.RightWeakLE u v)
    {E : Set (Set B)} (hE : (⋂ J ∈ E, J) = (cs.rightDescents (u⁻¹ * v))ᶜ) :
    cs.leftInversions v =
      cs.leftInversions u ∪ ⋃ J ∈ E, cs.leftInversions (cs.minimalCosetRep J v) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [cs.leftInversions_eq_union_of_rightWeakLE huv]
    refine Set.union_subset_union_right _ ?_
    have hw : cs.leftInversions (u⁻¹ * v) =
        ⋃ J ∈ E, cs.leftInversions (cs.minimalCosetRep J (u⁻¹ * v)) := by
      rw [← cs.leftInversions_minimalCosetRep_biInter, hE,
        cs.minimalCosetRep_compl_rightDescents]
    rw [hw, Set.image_iUnion₂]
    exact Set.iUnion₂_mono fun J _ ↦ cs.conj_leftInversions_minimalCosetRep_inv_mul_subset huv J
  · refine Set.union_subset (cs.rightWeakLE_iff_leftInversions_subset.mp huv) ?_
    exact Set.iUnion₂_subset fun J _ ↦
      cs.rightWeakLE_iff_leftInversions_subset.mp (cs.minimalCosetRep_rightWeakLE J v)

/-- `sInter` formulation of `CoxeterSystem.leftInversions_eq_union_biUnion_minimalCosetRep`: when
`u` precedes `v` in the right weak order and `⋂₀ E = (cs.rightDescents (u⁻¹ * v))ᶜ`, the left
reflection inversions of `v` decompose as `cs.leftInversions u` union the left reflection inversions
of `cs.minimalCosetRep J v` for `J ∈ E`. -/
theorem leftInversions_eq_union_sInter_minimalCosetRep {u v : W} (huv : cs.RightWeakLE u v)
    {E : Set (Set B)} (hE : ⋂₀ E = (cs.rightDescents (u⁻¹ * v))ᶜ) :
    cs.leftInversions v =
      cs.leftInversions u ∪ ⋃ J ∈ E, cs.leftInversions (cs.minimalCosetRep J v) :=
  cs.leftInversions_eq_union_biUnion_minimalCosetRep huv (Set.sInter_eq_biInter ▸ hE)

end GeneralQuotientFormula

/-! ### Maximal-quotient formula indexed by simple right descents -/

section MaximalQuotientFormula

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For every `w : W`, intersecting the complements `{s}ᶜ` over all simple right descents
`s ∈ cs.rightDescents w` yields `(cs.rightDescents w)ᶜ`. -/
theorem biInter_compl_singleton_rightDescents (w : W) :
    (⋂ s ∈ cs.rightDescents w, ({s}ᶜ : Set B)) = (cs.rightDescents w)ᶜ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun H hx ↦ H x hx rfl, fun hx s hs hxs ↦ hx (hxs ▸ hs)⟩

/-- Maximal-quotient left-inversion formula along a right-weak interval: whenever `u` precedes `v`
in the right weak order, `cs.leftInversions v` is the union of `cs.leftInversions u` and the left
reflection inversions of the maximal parabolic projections `cs.maxParabolicProj s v` indexed by
`s ∈ cs.rightDescents (u⁻¹ * v)`. -/
theorem leftInversions_eq_union_biUnion_maxParabolicProj {u v : W} (huv : cs.RightWeakLE u v) :
    cs.leftInversions v =
      cs.leftInversions u ∪
        ⋃ s ∈ cs.rightDescents (u⁻¹ * v), cs.leftInversions (cs.maxParabolicProj s v) := by
  have hE : (⋂ J ∈ (fun s : B ↦ ({s}ᶜ : Set B)) '' cs.rightDescents (u⁻¹ * v), J) =
      (cs.rightDescents (u⁻¹ * v))ᶜ := by
    rw [Set.biInter_image, cs.biInter_compl_singleton_rightDescents]
  have h := cs.leftInversions_eq_union_biUnion_minimalCosetRep huv hE
  rw [Set.biUnion_image] at h
  simpa only [← cs.maxParabolicProj_def] using h

/-- Maximal-quotient left-inversion formula for a single element: for every `w : W`,
`cs.leftInversions w` equals the union of `cs.leftInversions (cs.maxParabolicProj s w)` over all
simple right descents `s ∈ cs.rightDescents w`. -/
theorem leftInversions_eq_biUnion_maxParabolicProj (w : W) :
    cs.leftInversions w =
      ⋃ s ∈ cs.rightDescents w, cs.leftInversions (cs.maxParabolicProj s w) := by
  simpa only [cs.leftInversions_one, Set.empty_union, inv_one, one_mul] using
    cs.leftInversions_eq_union_biUnion_maxParabolicProj (cs.one_rightWeakLE w)

end MaximalQuotientFormula

/-! ### Set of maximal parabolic projections and injectivity -/

section MaxParabolicProjSet

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set `{cs.maxParabolicProj s w | s ∈ cs.rightDescents w}` of maximal parabolic projections of
`w` indexed by its simple right descents. -/
noncomputable def maxParabolicProjSet (w : W) : Set W :=
  (fun s ↦ cs.maxParabolicProj s w) '' cs.rightDescents w

/-- Definitional unfolding of `CoxeterSystem.maxParabolicProjSet`. -/
theorem maxParabolicProjSet_def (w : W) :
    cs.maxParabolicProjSet w = (fun s ↦ cs.maxParabolicProj s w) '' cs.rightDescents w := (rfl)

@[simp, grind =]
theorem mem_maxParabolicProjSet {w x : W} :
    x ∈ cs.maxParabolicProjSet w ↔
      ∃ s ∈ cs.rightDescents w, cs.maxParabolicProj s w = x := Iff.rfl

/-- Every element has finitely many maximal parabolic projections along its simple right
descents. -/
theorem finite_maxParabolicProjSet (w : W) : (cs.maxParabolicProjSet w).Finite :=
  (cs.finite_rightDescents w).image _

/-- The identity element `1` has empty maximal parabolic projection set. -/
@[simp]
theorem maxParabolicProjSet_one : cs.maxParabolicProjSet 1 = ∅ := by
  rw [cs.maxParabolicProjSet_def, cs.rightDescents_one, Set.image_empty]

/-- An element has empty maximal parabolic projection set if and only if it equals `1`. -/
theorem maxParabolicProjSet_eq_empty_iff {w : W} :
    cs.maxParabolicProjSet w = ∅ ↔ w = 1 := by
  rw [cs.maxParabolicProjSet_def, Set.image_eq_empty, cs.rightDescents_eq_empty_iff]

/-- An element has nonempty maximal parabolic projection set if and only if it is distinct from
`1`. -/
theorem maxParabolicProjSet_nonempty_iff {w : W} :
    (cs.maxParabolicProjSet w).Nonempty ↔ w ≠ 1 := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, cs.maxParabolicProjSet_eq_empty_iff]

/-- The left reflection inversions of `w` equal the union of `cs.leftInversions x` over
`x ∈ cs.maxParabolicProjSet w`. -/
theorem leftInversions_eq_biUnion_maxParabolicProjSet (w : W) :
    cs.leftInversions w = ⋃ x ∈ cs.maxParabolicProjSet w, cs.leftInversions x := by
  rw [cs.maxParabolicProjSet_def, Set.biUnion_image,
    ← cs.leftInversions_eq_biUnion_maxParabolicProj]

/-- Every element `w : W` is uniquely determined by the set `cs.maxParabolicProjSet w` of its
maximal parabolic projections indexed by simple right descents. -/
theorem maxParabolicProjSet_injective : Function.Injective cs.maxParabolicProjSet := by
  intro u v h
  apply cs.leftInversions_injective
  rw [cs.leftInversions_eq_biUnion_maxParabolicProjSet u,
    cs.leftInversions_eq_biUnion_maxParabolicProjSet v, h]

@[simp, grind =]
theorem maxParabolicProjSet_inj {u v : W} :
    cs.maxParabolicProjSet u = cs.maxParabolicProjSet v ↔ u = v :=
  cs.maxParabolicProjSet_injective.eq_iff

end MaxParabolicProjSet

/-! ### Join of maximal parabolic projections in the right weak order -/

section RightWeakJoin

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Least-upper-bound universal property of `w` over its maximal parabolic projections in the right
weak order: every `cs.maxParabolicProj s w` for `s ∈ cs.rightDescents w` precedes `z` in the right
weak order if and only if `w` precedes `z` in the right weak order. -/
theorem forall_maxParabolicProj_rightWeakLE_iff (w z : W) :
    (∀ s ∈ cs.rightDescents w, cs.RightWeakLE (cs.maxParabolicProj s w) z) ↔
      cs.RightWeakLE w z := by
  refine ⟨fun h ↦ ?_, fun hwz s _ ↦ (cs.maxParabolicProj_rightWeakLE s w).trans hwz⟩
  rw [cs.rightWeakLE_iff_leftInversions_subset, cs.leftInversions_eq_biUnion_maxParabolicProj w]
  exact Set.iUnion₂_subset fun s hs ↦ cs.rightWeakLE_iff_leftInversions_subset.mp (h s hs)

/-- Set-formulation of `CoxeterSystem.forall_maxParabolicProj_rightWeakLE_iff` over
`cs.maxParabolicProjSet w`. -/
theorem forall_mem_maxParabolicProjSet_rightWeakLE_iff (w z : W) :
    (∀ x ∈ cs.maxParabolicProjSet w, cs.RightWeakLE x z) ↔ cs.RightWeakLE w z := by
  rw [cs.maxParabolicProjSet_def, Set.forall_mem_image,
    cs.forall_maxParabolicProj_rightWeakLE_iff]

/-- In the bundled right weak poset `cs.RightWeak`, every element `w : W` is the least upper bound
(join) of the image of `cs.maxParabolicProjSet w`. -/
theorem isLUB_rightWeak_maxParabolicProj (w : W) :
    IsLUB ((RightWeak.equiv (cs := cs)).symm '' cs.maxParabolicProjSet w)
      ((RightWeak.equiv (cs := cs)).symm w) := by
  rw [isLUB_iff_le_iff]
  intro z
  rw [mem_upperBounds, RightWeak.le_iff, RightWeak.equiv_symm_apply, RightWeak.elem_ofElem,
    ← cs.forall_mem_maxParabolicProjSet_rightWeakLE_iff]
  constructor
  · rintro hz _ ⟨x, hx, rfl⟩
    rw [RightWeak.le_iff, RightWeak.equiv_symm_apply, RightWeak.elem_ofElem]
    exact hz x hx
  · intro hz x hx
    have hle := hz _ (Set.mem_image_of_mem _ hx)
    rwa [RightWeak.le_iff, RightWeak.equiv_symm_apply, RightWeak.elem_ofElem] at hle

/-- Indexed-set formulation of `CoxeterSystem.isLUB_rightWeak_maxParabolicProj`: in `cs.RightWeak`,
every element `w` is the least upper bound of `{cs.maxParabolicProj s w | s ∈ cs.rightDescents w}`.
-/
theorem isLUB_rightWeak_setOf_maxParabolicProj (w : W) :
    IsLUB {(RightWeak.equiv (cs := cs)).symm (cs.maxParabolicProj s w) |
        s ∈ cs.rightDescents w}
      ((RightWeak.equiv (cs := cs)).symm w) := by
  have hset :
      {(RightWeak.equiv (cs := cs)).symm (cs.maxParabolicProj s w) | s ∈ cs.rightDescents w} =
        (RightWeak.equiv (cs := cs)).symm '' cs.maxParabolicProjSet w := by
    rw [cs.maxParabolicProjSet_def, Set.image_image]
    rfl
  rw [hset]
  exact cs.isLUB_rightWeak_maxParabolicProj w

end RightWeakJoin

/-! ### Reduced-expression formula for left reflection inversions -/

section ReducedWordFormula

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Prefix `Fin`-indexed reduced-word formula for left reflection inversions: for any reduced word
`ω : List B`, `cs.leftInversions (cs.wordProd ω)` is the union over `j : Fin ω.length` of
`cs.leftInversions (cs.maxParabolicProj ω[j] (cs.wordProd (ω.take (j.1 + 1))))`. -/
theorem leftInversions_wordProd_eq_iUnion_fin_maxParabolicProj {ω : List B}
    (hω : cs.IsReduced ω) :
    cs.leftInversions (cs.wordProd ω) =
      ⋃ j : Fin ω.length,
        cs.leftInversions (cs.maxParabolicProj ω[j] (cs.wordProd (ω.take (j.1 + 1)))) := by
  induction ω using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton ω' s ih =>
    have hω' : cs.IsReduced ω' := by
      simpa [List.take_left] using hω.take ω'.length
    have huv : cs.RightWeakLE (cs.wordProd ω') (cs.wordProd (ω' ++ [s])) :=
      cs.rightWeakLE_iff_exists_isReduced_append.mpr ⟨ω', [s], hω, rfl, rfl⟩
    have hinv_mul : (cs.wordProd ω')⁻¹ * cs.wordProd (ω' ++ [s]) = cs.simple s := by
      rw [cs.wordProd_append, cs.wordProd_singleton, inv_mul_cancel_left]
    rw [cs.leftInversions_eq_union_biUnion_maxParabolicProj huv, hinv_mul,
      cs.rightDescents_simple, Set.biUnion_singleton, ih hω']
    ext t
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨j, hj⟩ | hs)
      · refine ⟨⟨j.1, by simp⟩, ?_⟩
        have hget : (ω' ++ [s])[j.1]'(by simp) = ω'[j] :=
          List.getElem_append_left j.2
        have htake : (ω' ++ [s]).take (j.1 + 1) = ω'.take (j.1 + 1) :=
          List.take_append_of_le_length (by omega)
        simpa only [Fin.getElem_fin, hget, htake] using hj
      · refine ⟨⟨ω'.length, by simp⟩, ?_⟩
        have hget : (ω' ++ [s])[ω'.length]'(by simp) = s := by
          simp
        have htake : (ω' ++ [s]).take (ω'.length + 1) = ω' ++ [s] := by
          simp
        simpa only [Fin.getElem_fin, hget, htake] using hs
    · rintro ⟨j, hj⟩
      by_cases hlt : j.1 < ω'.length
      · left
        refine ⟨⟨j.1, hlt⟩, ?_⟩
        have hget : (ω' ++ [s])[j] = ω'[j.1]'hlt :=
          List.getElem_append_left hlt
        have htake : (ω' ++ [s]).take (j.1 + 1) = ω'.take (j.1 + 1) :=
          List.take_append_of_le_length (by omega)
        simpa only [Fin.getElem_fin, hget, htake] using hj
      · right
        have heq : j.1 = ω'.length := by
          have := j.2
          simp at this
          omega
        have hget : (ω' ++ [s])[j] = s := by
          simp [Fin.getElem_fin, heq]
        have htake : (ω' ++ [s]).take (j.1 + 1) = ω' ++ [s] := by
          simp [heq]
        simpa only [hget, htake] using hj

/-- Reduced-word formula for left reflection inversions indexed from the right
(`0 ≤ i < ω.length`): for any reduced word `ω : List B`, `cs.leftInversions (cs.wordProd ω)` equals
the union over `i < ω.length` of the left reflection inversions of the maximal parabolic projection
of the `(ω.length - i)`-letter prefix modulo `{ω[ω.length - 1 - i]}ᶜ`. -/
theorem leftInversions_wordProd_eq_biUnion_take_maxParabolicProj {ω : List B}
    (hω : cs.IsReduced ω) :
    cs.leftInversions (cs.wordProd ω) =
      ⋃ (i : ℕ) (hi : i < ω.length),
        cs.leftInversions
          (cs.maxParabolicProj (ω[ω.length - 1 - i]'(by omega))
            (cs.wordProd (ω.take (ω.length - i)))) := by
  rw [cs.leftInversions_wordProd_eq_iUnion_fin_maxParabolicProj hω]
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨ω.length - 1 - j.1, by omega, ?_⟩
    have hidx : ω.length - 1 - (ω.length - 1 - j.1) = j.1 := by omega
    have hlen : ω.length - (ω.length - 1 - j.1) = j.1 + 1 := by omega
    simpa only [Fin.getElem_fin, hidx, hlen] using hj
  · rintro ⟨i, hi, ht⟩
    refine ⟨⟨ω.length - 1 - i, by omega⟩, ?_⟩
    have hlen : ω.length - 1 - i + 1 = ω.length - i := by omega
    simpa only [Fin.getElem_fin, hlen] using ht

/-- Element-level reduced-expression formula: if `ω : List B` is a reduced word spelling `w : W`,
then `cs.leftInversions w` equals the union over `0 ≤ i < ω.length` of
`cs.leftInversions (cs.maxParabolicProj ω[ω.length - 1 - i] (cs.wordProd (ω.take (ω.length - i))))`.
-/
theorem leftInversions_eq_biUnion_take_maxParabolicProj {w : W} {ω : List B}
    (hω : cs.IsReduced ω) (hw : cs.wordProd ω = w) :
    cs.leftInversions w =
      ⋃ (i : ℕ) (hi : i < ω.length),
        cs.leftInversions
          (cs.maxParabolicProj (ω[ω.length - 1 - i]'(by omega))
            (cs.wordProd (ω.take (ω.length - i)))) := by
  rw [← hw]
  exact cs.leftInversions_wordProd_eq_biUnion_take_maxParabolicProj hω

end ReducedWordFormula

/-! ### Right-weak comparison criterion via maximal parabolic projections -/

section RightWeakCriterion

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Relative right-weak comparison characterization above a common lower bound `u`: when `u`
precedes both `v` and `w` in the right weak order, `v` precedes `w` in the right weak order if and
only if `cs.maxParabolicProj s v` precedes `w` in the right weak order for every
`s ∈ cs.rightDescents (u⁻¹ * v)`. -/
theorem rightWeakLE_iff_forall_maxParabolicProj_rightWeakLE_of_rightWeakLE {u v w : W}
    (huv : cs.RightWeakLE u v) (huw : cs.RightWeakLE u w) :
    cs.RightWeakLE v w ↔
      ∀ s ∈ cs.rightDescents (u⁻¹ * v), cs.RightWeakLE (cs.maxParabolicProj s v) w := by
  refine ⟨fun hvw s _ ↦ (cs.maxParabolicProj_rightWeakLE s v).trans hvw, fun h ↦ ?_⟩
  rw [cs.rightWeakLE_iff_leftInversions_subset,
    cs.leftInversions_eq_union_biUnion_maxParabolicProj huv]
  refine Set.union_subset (cs.rightWeakLE_iff_leftInversions_subset.mp huw) ?_
  exact Set.iUnion₂_subset fun s hs ↦ cs.rightWeakLE_iff_leftInversions_subset.mp (h s hs)

/-- Right-weak comparison criterion via maximal parabolic projections: if `u` precedes both `v` and
`w` in the right weak order and `cs.maxParabolicProj s v = cs.maxParabolicProj s w` for all
`s ∈ cs.rightDescents (u⁻¹ * v)`, then `v` precedes `w` in the right weak order. -/
theorem rightWeakLE_of_maxParabolicProj_eq {u v w : W}
    (huv : cs.RightWeakLE u v) (huw : cs.RightWeakLE u w)
    (hP : ∀ s ∈ cs.rightDescents (u⁻¹ * v),
      cs.maxParabolicProj s v = cs.maxParabolicProj s w) :
    cs.RightWeakLE v w := by
  refine (cs.rightWeakLE_iff_forall_maxParabolicProj_rightWeakLE_of_rightWeakLE huv huw).mpr
    fun s hs ↦ ?_
  rw [hP s hs]
  exact cs.maxParabolicProj_rightWeakLE s w

end RightWeakCriterion

/-! ### Non-vacuity witness on `Equiv.Perm (Fin 4)` -/

section NonVacuity

/-- Joint non-vacuity witness on the non-abelian Coxeter group `Equiv.Perm (Fin 4)` equipped with
`TauCeti.permCoxeterSystem 4` (type `A₃` on `Fin 3`): for `u = s₁` and `v = s₁ s₀ s₂` spelled by the
reduced word `ω = [1, 0, 2]` of length `3`, `1 ≠ u <_R v`, `cs.rightDescents (u⁻¹ * v) = {0, 2}`
consists of two distinct simple reflections, the two-set family `E = {{0}ᶜ, {2}ᶜ}` satisfies
`(⋂ J ∈ E, J) = (cs.rightDescents (u⁻¹ * v))ᶜ`, and `v` is the join in `cs.RightWeak` of the strict
lower projections `cs.maxParabolicProjSet v` (`v ∉ cs.maxParabolicProjSet v`). -/
theorem exists_reflectionQuotient_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 4
    ∃ (u v : Equiv.Perm (Fin 4)) (ω : List (Fin 3)) (E : Set (Set (Fin 3))),
      Nontrivial (Equiv.Perm (Fin 4)) ∧
      ¬ Commute (cs.simple 0) (cs.simple 1) ∧
      cs.IsReduced ω ∧
      cs.wordProd ω = v ∧
      ω.length = 3 ∧
      u ≠ 1 ∧
      u ≠ v ∧
      cs.RightWeakLE u v ∧
      cs.rightDescents (u⁻¹ * v) = {0, 2} ∧
      (⋂ J ∈ E, J) = (cs.rightDescents (u⁻¹ * v))ᶜ ∧
      v ∉ cs.maxParabolicProjSet v ∧
      IsLUB ((RightWeak.equiv (cs := cs)).symm '' cs.maxParabolicProjSet v)
        ((RightWeak.equiv (cs := cs)).symm v) := by
  let cs := TauCeti.permCoxeterSystem 4
  let i0 : Fin 3 := 0
  let i1 : Fin 3 := 1
  let i2 : Fin 3 := 2
  let s0 : Equiv.Perm (Fin 4) := cs.simple i0
  let s1 : Equiv.Perm (Fin 4) := cs.simple i1
  let s2 : Equiv.Perm (Fin 4) := cs.simple i2
  let w : Equiv.Perm (Fin 4) := s0 * s2
  let v : Equiv.Perm (Fin 4) := s1 * w
  have hdisj02 : Disjoint ({i0} : Set (Fin 3)) {i2} := by simp [i0, i2]
  have hadj02 : ∀ i ∈ ({i0} : Set (Fin 3)), ∀ j ∈ ({i2} : Set (Fin 3)),
      ¬ (CoxeterMatrix.A 3).graph.Adj i j := by
    rintro i rfl j rfl
    rw [CoxeterMatrix.graph_adj, not_and]
    intro _
    exact not_not.mpr (TauCeti.coxeterMatrixA_eq_two (Or.inl (by decide)))
  have hs0_mem : s0 ∈ cs.parabolic {i0} := cs.simple_mem_parabolic (Set.mem_singleton i0)
  have hs2_mem : s2 ∈ cs.parabolic {i2} := cs.simple_mem_parabolic (Set.mem_singleton i2)
  have hcomm02 : Commute s0 s2 := cs.commute_of_mem_parabolic hadj02 hs0_mem hs2_mem
  have hw_len : cs.length w = 2 := by
    rw [cs.length_mul_of_mem_parabolic_disjoint hdisj02 hs0_mem hs2_mem,
      cs.length_simple, cs.length_simple]
  have hw_supp : cs.support w = {i0, i2} := by
    rw [cs.support_mul_of_mem_parabolic_disjoint hdisj02 hs0_mem hs2_mem,
      cs.support_simple, cs.support_simple, Set.singleton_union]
  have hnot_ld1 : ¬ cs.IsLeftDescent w i1 := fun hld ↦ by
    have hmem : i1 ∈ cs.support w := cs.mem_support_of_isLeftDescent hld
    rw [hw_supp] at hmem
    simp [i0, i1, i2] at hmem
  have hred02 : cs.IsReduced [i0, i2] := by
    rw [IsReduced, cs.wordProd_cons, cs.wordProd_singleton, hw_len]
    rfl
  have hred : cs.IsReduced [i1, i0, i2] :=
    cs.isReduced_cons_of_not_isLeftDescent hnot_ld1 hred02
      (by rw [cs.wordProd_cons, cs.wordProd_singleton])
  have hprod : cs.wordProd [i1, i0, i2] = v := by
    rw [cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton]
  have huv : cs.RightWeakLE s1 v :=
    cs.rightWeakLE_iff_exists_isReduced_append.mpr
      ⟨[i1], [i0, i2], hred, cs.wordProd_singleton i1, hprod⟩
  have hu_ne_one : s1 ≠ 1 := cs.simple_ne_one i1
  have hu_ne_v : s1 ≠ v := fun heq ↦ by
    have hlen := congrArg cs.length heq
    have hv_len : cs.length v = 3 := by rw [← hprod, hred.eq]; rfl
    rw [cs.length_simple, hv_len] at hlen
    omega
  have hinv_uv : s1⁻¹ * v = w := inv_mul_cancel_left s1 w
  have hr2_w : i2 ∈ cs.rightDescents w := by
    rw [cs.mem_rightDescents, cs.isRightDescent_iff]
    change cs.length (s0 * s2 * s2) + 1 = cs.length w
    rw [cs.simple_mul_simple_cancel_right, cs.length_simple, hw_len]
  have hr0_w : i0 ∈ cs.rightDescents w := by
    rw [cs.mem_rightDescents, cs.isRightDescent_iff]
    have hmul : w * s0 = s2 := by
      change s0 * s2 * s0 = s2
      rw [hcomm02.eq, cs.simple_mul_simple_cancel_right]
    rw [hmul, cs.length_simple, hw_len]
  have hr_eq : cs.rightDescents w = {i0, i2} := by
    refine Set.Subset.antisymm ?_ (Set.insert_subset hr0_w (Set.singleton_subset_iff.mpr hr2_w))
    rw [← hw_supp]
    exact cs.rightDescents_subset_support w
  have hr2_v : i2 ∈ cs.rightDescents v := by
    rw [cs.mem_rightDescents, cs.isRightDescent_iff]
    have hmul : v * cs.simple i2 = cs.simple i1 * cs.simple i0 := by
      change s1 * (s0 * s2) * s2 = s1 * s0
      rw [mul_assoc s1, cs.simple_mul_simple_cancel_right]
    have hv_len : cs.length v = 3 := by rw [← hprod, hred.eq]; rfl
    have hle : cs.length (cs.simple i1 * cs.simple i0) ≤ 2 := by
      simpa [cs.wordProd_cons] using cs.length_wordProd_le [i1, i0]
    rcases cs.length_mul_simple v i2 with h | h
    · rw [hmul, hv_len] at h
      omega
    · exact h
  have hr0_v : i0 ∈ cs.rightDescents v := by
    rw [cs.mem_rightDescents, cs.isRightDescent_iff]
    have hmul : v * cs.simple i0 = cs.simple i1 * cs.simple i2 := by
      change s1 * (s0 * s2) * s0 = s1 * s2
      rw [hcomm02.eq, mul_assoc s1, cs.simple_mul_simple_cancel_right]
    have hv_len : cs.length v = 3 := by rw [← hprod, hred.eq]; rfl
    have hle : cs.length (cs.simple i1 * cs.simple i2) ≤ 2 := by
      simpa [cs.wordProd_cons] using cs.length_wordProd_le [i1, i2]
    rcases cs.length_mul_simple v i0 with h | h
    · rw [hmul, hv_len] at h
      omega
    · exact h
  have hv_notMem : v ∉ cs.maxParabolicProjSet v := by
    rw [cs.mem_maxParabolicProjSet]
    rintro ⟨r, -, hrv⟩
    have hsub := cs.rightDescents_maxParabolicProj_subset r v
    rw [hrv] at hsub
    have h0r : i0 = r := Set.mem_singleton_iff.mp (hsub hr0_v)
    have h2r : i2 = r := Set.mem_singleton_iff.mp (hsub hr2_v)
    have h02 : i0 ≠ i2 := by decide
    exact h02 (h0r.trans h2r.symm)
  have hnot_comm01 : ¬ Commute s0 s1 := fun hcomm ↦ by
    have hsq : (s0 * s1) ^ 2 = 1 := by
      rw [sq, mul_assoc, ← mul_assoc s1, ← hcomm.eq, mul_assoc,
        cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
    have hm : CoxeterMatrix.A 3 i0 i1 = 3 :=
      TauCeti.coxeterMatrixA_eq_three (Or.inl (by decide))
    have hcub : (s0 * s1) ^ 3 = 1 := hm ▸ cs.simple_mul_simple_pow i0 i1
    have hmul1 : s0 * s1 = 1 := by
      calc s0 * s1 = 1 * (s0 * s1) := (one_mul _).symm
        _ = (s0 * s1) ^ 2 * (s0 * s1) := by rw [hsq]
        _ = (s0 * s1) ^ 3 := (pow_succ (s0 * s1) 2).symm
        _ = 1 := hcub
    have hs_eq : cs.simple i0 = cs.simple i1 :=
      (mul_eq_one_iff_eq_inv.mp hmul1).trans (cs.inv_simple i1)
    have hsupp_eq := congrArg cs.support hs_eq
    rw [cs.support_simple, cs.support_simple, Set.singleton_eq_singleton_iff] at hsupp_eq
    have h01 : i0 ≠ i1 := by decide
    exact h01 hsupp_eq
  let E : Set (Set (Fin 3)) := {{i0}ᶜ, {i2}ᶜ}
  have hE : (⋂ J ∈ E, J) = (cs.rightDescents (s1⁻¹ * v))ᶜ := by
    rw [hinv_uv, hr_eq]
    ext x
    simp [E, i0, i2]
  exact ⟨s1, v, [i1, i0, i2], E, inferInstance, hnot_comm01, hred, hprod, rfl,
    hu_ne_one, hu_ne_v, huv, hinv_uv.symm ▸ hr_eq, hE, hv_notMem,
    cs.isLUB_rightWeak_maxParabolicProj v⟩

end NonVacuity

end CoxeterSystem
