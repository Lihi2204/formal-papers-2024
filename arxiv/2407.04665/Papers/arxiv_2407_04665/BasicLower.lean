module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Lower spaces of
   multiplicative lattices", arXiv:2407.04665v1, https://arxiv.org/abs/2407.04665v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04665.Defs

/-!
# Closed-Set Topologies, Radical Identities, and Hull Calculus on Lower Spaces

This module formalizes Section 2 (Theorem 0.2, Proposition 0.4, Proposition 0.5) of Amartya
Goswami, *Lower spaces of multiplicative lattices* (`arXiv:2407.04665v1`), including faithful
repairs
and counterexamples on genuine lattices where the source statements omit necessary hypotheses:

- **Theorem 0.2 (`MulLattice.LowerSpace.hull_inf_eq_union_iff`)**: the subbasic hulls
  satisfy `hull S (x ⊓ y) = hull S x ∪ hull S y` for all `x, y : L` if and only if every `s ∈ S`
  satisfies `x ⊓ y ≤ s → x ≤ s ∨ y ≤ s` (and `{hull S x | x : L}` forms a closed-set topology
  having `v` as a hull-union map when `⊤ ∉ S`). A counterexample on `Set (Fin 2)` with
  `S = {∅, {0}}` shows that `{hull S x | x : L}` being closed under binary unions without the
  `v(x ⊓ y) = v(x) ∪ v(y)` requirement does not force `x ⊓ y ≤ s → x ≤ s ∨ y ≤ s`.
- **Proposition 0.4 (`MulLattice.LowerSpace.hull_eq_hull_elemRadical_tfae`)**:
  `(∀ x : L, hull S x = hull S (elemRadical x)) ↔ (∀ x ∈ S, hull S x = hull S (elemRadical x))
  ↔ S ⊆ radSet L`, together with a counterexample on `Set (Fin 2)` with `S = primeSet (Set (Fin 2))`
  disproving the stronger claim `S = radSet L`.
- **Proposition 0.5**: all five identities for `hullInf S x = sInf {s ∈ S | x ≤ s}`
  (`le_hullInf`, `eq_hullInf_of_mem`, `hull_hullInf_eq`, `hull_subset_hull_iff_hullInf_le`,
  and the repaired order-reversal equivalence under `radSet L = univ` and `primeSet L ⊆ S`, with a
  counterexample on `Set (Fin 1)` with `S = ∅` showing `primeSet L ⊆ S` cannot be omitted).

## Main declarations

- `MulLattice.LowerSpace.hull_inf_eq_union_iff`,
  `MulLattice.LowerSpace.not_hkt_union_closed_only`
- `MulLattice.LowerSpace.hull_eq_hull_elemRadical_tfae`,
  `MulLattice.LowerSpace.not_hrrad_eq_radSet`
- `MulLattice.LowerSpace.hullInf`, `MulLattice.LowerSpace.le_hullInf`,
  `MulLattice.LowerSpace.eq_hullInf_of_mem`, `MulLattice.LowerSpace.hull_hullInf_eq`,
  `MulLattice.LowerSpace.hull_subset_hull_iff_hullInf_le`,
  `MulLattice.LowerSpace.hull_subset_hull_iff_le_of_rad_univ`,
  `MulLattice.LowerSpace.not_hrx_part5_of_empty`

## Source correspondence

- `arXiv:2407.04665v1`, Section 2:
  - Theorem 0.2: `hull_inf_eq_union_iff`, `not_hkt_union_closed_only`
  - Proposition 0.4: `hull_eq_hull_elemRadical_tfae`, `not_hrrad_eq_radSet`
  - Proposition 0.5: `hullInf`, `le_hullInf`, `eq_hullInf_of_mem`, `hull_hullInf_eq`,
    `hull_subset_hull_iff_hullInf_le`, `hull_subset_hull_iff_le_of_rad_univ`,
    `not_hrx_part5_of_empty`
-/

public section

namespace Papers.arxiv_2407_04665

open Set Topology TopologicalSpace

namespace MulLattice

namespace LowerSpace

section ClosedTopology

variable {L : Type*} [CompleteLattice L]

/-- Every element of `S` satisfies `x ⊓ y ≤ s → x ≤ s ∨ y ≤ s` if and only if
`hull S (x ⊓ y) = hull S x ∪ hull S y` for all `x, y : L`. -/
theorem hull_inf_eq_union_iff (S : Set L) :
    (∀ x y : L, hull S (x ⊓ y) = hull S x ∪ hull S y) ↔
      ∀ s ∈ S, ∀ x y : L, x ⊓ y ≤ s → x ≤ s ∨ y ≤ s := by
  constructor
  · intro h s hs x y hxy
    have hmem : (⟨WithLower.toLower s, hs⟩ : LowerSpace L S) ∈ hull S (x ⊓ y) := hxy
    rw [h x y] at hmem
    exact hmem
  · intro h x y
    ext ⟨s, hs⟩
    simp only [mem_hull_iff, mem_union]
    exact ⟨fun hxy ↦ h (WithLower.ofLower s) hs x y hxy,
      fun hxy ↦ hxy.elim (inf_le_left.trans) (inf_le_right.trans)⟩

/-- If `⊤ ∉ S` and every element of `S` satisfies `x ⊓ y ≤ s → x ≤ s ∨ y ≤ s`, then
`{hull S x | x : L}` contains `∅` and `univ`, and is closed under binary unions and arbitrary
intersections. -/
theorem closedSetTopology_of_stronglyIrred {S : Set L} (htop : ⊤ ∉ S)
    (hirr : ∀ s ∈ S, ∀ x y : L, x ⊓ y ≤ s → x ≤ s ∨ y ≤ s) :
    hull S ⊤ = ∅ ∧
    hull S ⊥ = univ ∧
    (∀ x y : L, ∃ z : L, hull S x ∪ hull S y = hull S z) ∧
    (∀ {ι : Type*} (f : ι → L), ∃ z : L, (⋂ i, hull S (f i)) = hull S z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨s, hs⟩
    simp only [mem_hull_iff, mem_empty_iff_false, iff_false]
    exact fun hle ↦ htop ((top_unique hle) ▸ hs)
  · ext ⟨s, _⟩
    simp only [mem_hull_iff, bot_le, mem_univ]
  · intro x y
    exact ⟨x ⊓ y, ((hull_inf_eq_union_iff S).mpr hirr x y).symm⟩
  · intro ι f
    refine ⟨⨆ i, f i, ?_⟩
    ext ⟨s, _⟩
    simp only [mem_iInter, mem_hull_iff, iSup_le_iff]

/-- Counterexample to Theorem 0.2 as stated: on the multiplicative lattice `Set (Fin 2)`,
the class `S := {∅, {0}}` has `{hull S x | x : Set (Fin 2)}` forming a closed-set topology
(containing `∅`, `univ`, and closed under binary unions and arbitrary intersections), yet `∅ ∈ S`
fails `{0} ⊓ {1} ≤ ∅ → {0} ≤ ∅ ∨ {1} ≤ ∅`. -/
theorem not_hkt_union_closed_only :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      (hull S ⊤ = ∅ ∧ hull S ⊥ = univ ∧
        (∀ x y : L, ∃ z : L, hull S x ∪ hull S y = hull S z) ∧
        (∀ {ι : Type} (f : ι → L), ∃ z : L, (⋂ i, hull S (f i)) = hull S z)) ∧
      ¬ (∀ s ∈ S, ∀ x y : L, x ⊓ y ≤ s → x ≤ s ∨ y ≤ s) := by
  let _ : CommMonoid (Set (Fin 2)) := setCommMonoid (Fin 2)
  have hquant : IsQuantale (Set (Fin 2)) := isQuantale_set (Fin 2)
  have hint : MultiplicativeLattice.IsIntegral (Set (Fin 2)) := isIntegral_set (Fin 2)
  let S : Set (Set (Fin 2)) := {(∅ : Set (Fin 2)), ({(0 : Fin 2)} : Set (Fin 2))}
  refine ⟨Set (Fin 2), inferInstance, setCommMonoid (Fin 2), hquant, hint, S, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext ⟨z, hz⟩
    simp only [mem_hull_iff, mem_empty_iff_false, iff_false]
    rcases hz with h | h <;> rw [h]
    · exact fun hle ↦ by have := hle (mem_univ 0); simp at this
    · exact fun hle ↦ by have := hle (mem_univ 1); simp at this
  · ext ⟨z, _⟩
    simp only [mem_hull_iff, bot_le, mem_univ]
  · intro x y
    by_cases hx : x = ∅
    · refine ⟨∅, ?_⟩
      ext ⟨z, hz⟩
      simp only [mem_union, mem_hull_iff]
      rcases hz with h | h <;> rw [h, hx] <;> simp
    · by_cases hy : y = ∅
      · refine ⟨∅, ?_⟩
        ext ⟨z, hz⟩
        simp only [mem_union, mem_hull_iff]
        rcases hz with h | h <;> rw [h, hy] <;> simp
      · by_cases hx0 : x ≤ ({0} : Set (Fin 2))
        · refine ⟨{0}, ?_⟩
          ext ⟨z, hz⟩
          simp only [mem_union, mem_hull_iff]
          rcases hz with h | h <;> rw [h]
          · simp [hx, hy]
          · simp [hx0]
        · by_cases hy0 : y ≤ ({0} : Set (Fin 2))
          · refine ⟨{0}, ?_⟩
            ext ⟨z, hz⟩
            simp only [mem_union, mem_hull_iff]
            rcases hz with h | h <;> rw [h]
            · simp [hx, hy]
            · simp [hy0]
          · refine ⟨univ, ?_⟩
            ext ⟨z, hz⟩
            simp only [mem_union, mem_hull_iff]
            rcases hz with h | h <;> rw [h]
            · simp [hx, hy]
            · simp only [hx0, hy0, or_self, false_iff]
              intro hu
              have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hu (mem_univ 1)
              simp at this
  · intro ι f
    refine ⟨⨆ i, f i, ?_⟩
    ext ⟨s, _⟩
    simp only [mem_iInter, mem_hull_iff, iSup_le_iff]
  · intro h
    have hbot : (∅ : Set (Fin 2)) ∈ S := Or.inl rfl
    have hinf : ({0} : Set (Fin 2)) ⊓ ({1} : Set (Fin 2)) ≤ ∅ := by
      intro a ha; rcases ha with ⟨h0, h1⟩; simp_all
    rcases h ∅ hbot {0} {1} hinf with h1 | h2
    · exact absurd (h1 (mem_singleton 0)) (by simp)
    · exact absurd (h2 (mem_singleton 1)) (by simp)

end ClosedTopology

section RadicalAndHullInf

variable {L : Type*} [CompleteLattice L] [CommMonoid L]

/-- Proposition 0.4 (repaired): for any complete lattice `L` with a commutative monoid
operation and class `S : Set L`, the conditions `∀ x : L, hull S x = hull S (elemRadical x)`,
`∀ x ∈ S, hull S x = hull S (elemRadical x)`, and `S ⊆ radSet L` are equivalent. -/
theorem hull_eq_hull_elemRadical_tfae (S : Set L) :
    List.TFAE [
      ∀ x : L, hull S x = hull S (elemRadical x),
      ∀ x ∈ S, hull S x = hull S (elemRadical x),
      S ⊆ radSet L
    ] := by
  tfae_have 1 → 2 := fun h x _ ↦ h x
  tfae_have 2 → 3 := fun h x hx ↦ by
    have hmem : (⟨WithLower.toLower x, hx⟩ : LowerSpace L S) ∈ hull S (elemRadical x) := by
      rw [← h x hx]
      exact le_rfl
    exact le_antisymm hmem (le_elemRadical x)
  tfae_have 3 → 1 := fun h x ↦ by
    ext ⟨s, hs⟩
    simp only [mem_hull_iff]
    refine ⟨fun hxs ↦ ?_, fun hrx ↦ (le_elemRadical x).trans hrx⟩
    have hrad : elemRadical (WithLower.ofLower s) = WithLower.ofLower s := h hs
    exact (elemRadical_mono hxs).trans_eq hrad
  tfae_finish

/-- Counterexample to `S = radSet L` in Proposition 0.4: on `Set (Fin 2)`,
`S = primeSet (Set (Fin 2))` satisfies `hull S x = hull S (elemRadical x)` for all `x`, yet
`∅ ∈ radSet (Set (Fin 2)) \ primeSet (Set (Fin 2))`. -/
theorem not_hrrad_eq_radSet :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      Nontrivial L ∧ S.Nonempty ∧
        (∀ x : L, hull S x = hull S (elemRadical x)) ∧ S ≠ radSet L := by
  let _ : CommMonoid (Set (Fin 2)) := setCommMonoid (Fin 2)
  have hquant : IsQuantale (Set (Fin 2)) := isQuantale_set (Fin 2)
  have hint : MultiplicativeLattice.IsIntegral (Set (Fin 2)) := isIntegral_set (Fin 2)
  let S := @primeSet (Set (Fin 2)) _ (setCommMonoid (Fin 2))
  have hp0 : ({0} : Set (Fin 2)) ∈ S := by
    refine ⟨fun h ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hm : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h.symm ▸ (mem_univ 1)
      simp at hm
    · by_cases hx1 : (1 : Fin 2) ∈ x <;> by_cases hy1 : (1 : Fin 2) ∈ y
      · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hxy ⟨hx1, hy1⟩
        simp at this
      · right; intro a ha; fin_cases a <;> simp_all
      · left; intro a ha; fin_cases a <;> simp_all
      · left; intro a ha; fin_cases a <;> simp_all
  have hnt : Nontrivial (Set (Fin 2)) :=
    ⟨⟨∅, univ, fun h ↦ by
      have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h.symm ▸ mem_univ 0
      simp at this⟩⟩
  refine ⟨Set (Fin 2), inferInstance, setCommMonoid (Fin 2), hquant, hint, S,
    hnt, ⟨{0}, hp0⟩, ?_, ?_⟩
  · exact ((hull_eq_hull_elemRadical_tfae S).out 3 1).mp primeSet_subset_radSet
  · intro heq
    have hbot_rad : (∅ : Set (Fin 2)) ∈ @radSet (Set (Fin 2)) _ (setCommMonoid (Fin 2)) := by
      rw [mem_radSet_iff]
      have hp1 : ({1} : Set (Fin 2)) ∈ S := by
        refine ⟨fun h ↦ ?_, fun x y hxy ↦ ?_⟩
        · have hm : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h.symm ▸ (mem_univ 0)
          simp at hm
        · by_cases hx0 : (0 : Fin 2) ∈ x <;> by_cases hy0 : (0 : Fin 2) ∈ y
          · have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hxy ⟨hx0, hy0⟩
            simp at this
          · right; intro a ha; fin_cases a <;> simp_all
          · left; intro a ha; fin_cases a <;> simp_all
          · left; intro a ha; fin_cases a <;> simp_all
      apply le_antisymm _ bot_le
      intro a ha
      rw [elemRadical_def] at ha
      have ha0 : a ∈ ({0} : Set (Fin 2)) :=
        (sInf_le (s := {p : Set (Fin 2) | p ∈ S ∧ (∅ : Set (Fin 2)) ≤ p}) ⟨hp0, empty_subset _⟩) ha
      have ha1 : a ∈ ({1} : Set (Fin 2)) :=
        (sInf_le (s := {p : Set (Fin 2) | p ∈ S ∧ (∅ : Set (Fin 2)) ≤ p}) ⟨hp1, empty_subset _⟩) ha
      simp_all
    rw [← heq, mem_primeSet_iff] at hbot_rad
    have hmul01 : ({0} : Set (Fin 2)) * ({1} : Set (Fin 2)) ≤ (∅ : Set (Fin 2)) := by
      intro a ha; rcases ha with ⟨h0, h1⟩; simp_all
    rcases hbot_rad.2 {0} {1} hmul01 with h1 | h2
    · exact absurd (h1 (mem_singleton 0)) (by simp)
    · exact absurd (h2 (mem_singleton 1)) (by simp)

omit [CommMonoid L] in
/-- The infimum `\bigwedge v(x)` of a subbasic closed hull `hull S x` in `L`. -/
noncomputable def hullInf (S : Set L) (x : L) : L :=
  sInf {s : L | s ∈ S ∧ x ≤ s}

omit [CommMonoid L] in
theorem hullInf_def (S : Set L) (x : L) :
    hullInf S x = sInf {s : L | s ∈ S ∧ x ≤ s} := by
  unfold hullInf
  rfl

omit [CommMonoid L] in
/-- Proposition 0.5(1): `x ≤ hullInf S x` for every `x : L`. -/
theorem le_hullInf (S : Set L) (x : L) : x ≤ hullInf S x :=
  le_sInf fun _ h ↦ h.2

omit [CommMonoid L] in
/-- Proposition 0.5(2): `x = hullInf S x` whenever `x ∈ S`. -/
theorem eq_hullInf_of_mem {S : Set L} {x : L} (hx : x ∈ S) : x = hullInf S x :=
  le_antisymm (le_hullInf S x) (sInf_le ⟨hx, le_rfl⟩)

omit [CommMonoid L] in
/-- Proposition 0.5(3): `hull S x = hull S (hullInf S x)` for all `x : L`. -/
theorem hull_hullInf_eq (S : Set L) (x : L) : hull S x = hull S (hullInf S x) := by
  ext ⟨s, hs⟩
  simp only [mem_hull_iff]
  exact ⟨fun hxs ↦ sInf_le ⟨hs, hxs⟩, fun hhs ↦ (le_hullInf S x).trans hhs⟩

omit [CommMonoid L] in
/-- Proposition 0.5(4): `hull S x ⊆ hull S y ↔ hullInf S y ≤ hullInf S x` for all
`x, y : L`. -/
theorem hull_subset_hull_iff_hullInf_le (S : Set L) (x y : L) :
    hull S x ⊆ hull S y ↔ hullInf S y ≤ hullInf S x := by
  constructor
  · intro hsub
    refine le_sInf ?_
    rintro z ⟨hzS, hxz⟩
    have hyz : (⟨WithLower.toLower z, hzS⟩ : LowerSpace L S) ∈ hull S y :=
      hsub hxz
    exact sInf_le ⟨hzS, hyz⟩
  · intro hle z hxz
    have h1 : hullInf S x ≤ WithLower.ofLower z.1 := sInf_le ⟨z.2, hxz⟩
    exact (le_hullInf S y).trans (hle.trans h1)

/-- Proposition 0.5(5) (repaired): if `L = Rad(L)` and `S` meet-generates `L` (in
particular if `S = univ` or `primeSet L ⊆ S`), then `hull S x ⊆ hull S y ↔ y ≤ x`. -/
theorem hull_subset_hull_iff_le_of_rad_univ {S : Set L}
    (hrad : radSet L = univ) (hgen : primeSet L ⊆ S) (x y : L) :
    hull S x ⊆ hull S y ↔ y ≤ x := by
  have hx_eq : hullInf S x = x := by
    refine le_antisymm ?_ (le_hullInf S x)
    have hrx : elemRadical x = x := by
      have : x ∈ radSet L := hrad ▸ mem_univ x
      exact this
    calc hullInf S x ≤ elemRadical x := by
          rw [elemRadical_def]
          exact sInf_le_sInf fun p ⟨hp, hxp⟩ ↦ ⟨hgen hp, hxp⟩
      _ = x := hrx
  have hy_eq : hullInf S y = y := by
    refine le_antisymm ?_ (le_hullInf S y)
    have hry : elemRadical y = y := by
      have : y ∈ radSet L := hrad ▸ mem_univ y
      exact this
    calc hullInf S y ≤ elemRadical y := by
          rw [elemRadical_def]
          exact sInf_le_sInf fun p ⟨hp, hyp⟩ ↦ ⟨hgen hp, hyp⟩
      _ = y := hry
  rw [hull_subset_hull_iff_hullInf_le, hx_eq, hy_eq]

/-- Counterexample showing Proposition 0.5(5) requires `S` to meet-generate `L`:
on `Set (Fin 1)` with `S = ∅`, `radSet (Set (Fin 1)) = univ` yet `hull ∅ ⊥ ⊆ hull ∅ ⊤` holds
while `¬ (⊤ ≤ ⊥)`. -/
theorem not_hrx_part5_of_empty :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      radSet L = univ ∧ ∃ x y : L, hull S x ⊆ hull S y ∧ ¬ (y ≤ x) := by
  let _ : CommMonoid (Set (Fin 1)) := setCommMonoid (Fin 1)
  have hquant : IsQuantale (Set (Fin 1)) := isQuantale_set (Fin 1)
  have hint : MultiplicativeLattice.IsIntegral (Set (Fin 1)) := isIntegral_set (Fin 1)
  refine ⟨Set (Fin 1), inferInstance, setCommMonoid (Fin 1), hquant, hint, ∅, ?_, ⊥, ⊤, ?_, ?_⟩
  · ext r
    simp only [mem_radSet_iff, mem_univ, iff_true]
    by_cases hr0 : (0 : Fin 1) ∈ r
    · have hrt : r = ⊤ := eq_top_iff.mpr fun a _ ↦ by fin_cases a; exact hr0
      rw [hrt]
      exact top_unique (le_elemRadical ⊤)
    · have hre : r = ⊥ := eq_bot_iff.mpr fun a ha ↦ by fin_cases a; exact absurd ha hr0
      rw [hre]
      have hp : (⊥ : Set (Fin 1)) ∈ @primeSet (Set (Fin 1)) _ (setCommMonoid (Fin 1)) := by
        refine ⟨fun h ↦ ?_, fun x y hxy ↦ ?_⟩
        · have hm : (0 : Fin 1) ∈ (⊥ : Set (Fin 1)) := h.symm ▸ mem_univ 0
          simp at hm
        by_cases hx : (0 : Fin 1) ∈ x <;> by_cases hy : (0 : Fin 1) ∈ y
        · have : (0 : Fin 1) ∈ (⊥ : Set (Fin 1)) := hxy ⟨hx, hy⟩
          simp at this
        · right; intro a ha; fin_cases a; exact absurd ha hy
        · left; intro a ha; fin_cases a; exact absurd ha hx
        · left; intro a ha; fin_cases a; exact absurd ha hx
      rw [elemRadical_def]
      exact le_antisymm (sInf_le ⟨hp, le_rfl⟩) bot_le
  · intro ⟨_, hx⟩ _
    exact False.elim hx
  · intro hle
    have : (0 : Fin 1) ∈ (⊥ : Set (Fin 1)) := hle (mem_univ 0)
    simp at this

end RadicalAndHullInf

end LowerSpace

end MulLattice

end Papers.arxiv_2407_04665
