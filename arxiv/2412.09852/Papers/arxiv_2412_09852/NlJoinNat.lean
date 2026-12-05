module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Keehan, Arkadii Slinko, "A
   composition of Condorcet domains", arXiv:2412.09852, https://arxiv.org/abs/2412.09852v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09852.NlJoinProperties

import Mathlib.Tactic.FinCases

/-!
# Never-Last Composition on `[n]`, Computable `PermTuple` Bridges, and `n = 4` Lifting

This module specializes `nlJoin` and `Theorem 1` to the concrete alternative sets
`Alt (n - 1) = {1, ..., n - 1}`, `Finset.Icc 2 n = {2, ..., n}`, and `Alt n = {1, ..., n}`,
provides `@[expose]` boolean equality helpers and `PermTuple` reflection wrappers for fast
cross-module `decide` evaluation, and establishes the lifting bridges from `domainAlt3` /
`domainTail4` to `domainAlt4` via `nlJoinNat`.

## Main declarations

- `altEraseTopEquiv`, `altEraseOneEquiv`, `nlJoinNat`, `joinInteriorNat`,
  `nlJoinNat_isCondorcet`, `nlJoinNat_isAmple`, `nlJoinNat_isMaximal`, `nlJoinNat_isCopious`
- `beqTuple3`, `beqTuple4`, `isMaximal3Bool'`, `isMaximal4Bool'`, `hasMaximalWidth4Bool'`,
  `eqFourNever4Bool'`, `hasExactEdgesBool'`, `sameSet4Bool`, `eqOneNever3Bool`,
  `isRightObstruction3Bool`
- `mkAlt3`, `domainAlt3`, `tail4Equiv`, `domainTail4`, `extendBottom3To4Top`,
  `extendBottom3To4One`, `nlJoinNat4_eq_domainAlt4`

## Source correspondence

Specializes `NLjoins.tex` (`L102–L115`, `L152–L166`) directly to `{1, ..., n}` (`Alt n`),
and bridges `Section 2` (`L171–L689`) finite examples to `nlJoinNat`.

## Formalization Notes

See `NlJoin.lean`, `NlJoinProperties.lean`, `SmallDomains.lean`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section NatEquivs

/-- Canonical equivalence `{1, ..., n - 1} ≃ {1, ..., n} \ {n}` for `2 ≤ n`. -/
@[expose] def altEraseTopEquiv {n : ℕ} (hn : 2 ≤ n) :
    Alt (n - 1) ≃ {x : Alt n // x ≠ alt n n (by omega) le_rfl} where
  toFun x := ⟨⟨x.1, by
    have hx := Finset.mem_Icc.mp x.2
    exact Finset.mem_Icc.mpr ⟨hx.1, by omega⟩⟩, by
    have hx := Finset.mem_Icc.mp x.2
    intro h; have hval : x.1 = n := congrArg Subtype.val h; omega⟩
  invFun y := ⟨y.1.1, by
    have hy := Finset.mem_Icc.mp y.1.2
    have hne : y.1.1 ≠ n := fun h ↦ y.2 (Subtype.ext h)
    exact Finset.mem_Icc.mpr ⟨hy.1, by omega⟩⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Canonical equivalence `{2, ..., n} ≃ {1, ..., n} \ {1}` for `2 ≤ n`. -/
@[expose] def altEraseOneEquiv {n : ℕ} (hn : 2 ≤ n) :
    Finset.Icc 2 n ≃ {x : Alt n // x ≠ alt n 1 le_rfl (by omega)} where
  toFun x := ⟨⟨x.1, by
    have hx := Finset.mem_Icc.mp x.2
    exact Finset.mem_Icc.mpr ⟨by omega, hx.2⟩⟩, by
    have hx := Finset.mem_Icc.mp x.2
    intro h; have hval : x.1 = 1 := congrArg Subtype.val h; omega⟩
  invFun y := ⟨y.1.1, by
    have hy := Finset.mem_Icc.mp y.1.2
    have hne : y.1.1 ≠ 1 := fun h ↦ y.2 (Subtype.ext h)
    exact Finset.mem_Icc.mpr ⟨by omega, hy.2⟩⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Canonical equivalence `({1, ..., n - 1} \ {1}) ≃ {2, ..., n - 1}` for `2 ≤ n`. -/
@[expose] def altInteriorSubTopEquiv {n : ℕ} (hn : 2 ≤ n) :
    {x : Alt (n - 1) // x ≠ alt (n - 1) 1 le_rfl (by omega)} ≃ Finset.Icc 2 (n - 1) where
  toFun x := ⟨x.1.1, by
    have hx := Finset.mem_Icc.mp x.1.2
    have hne : x.1.1 ≠ 1 := fun h ↦ x.2 (Subtype.ext h)
    exact Finset.mem_Icc.mpr ⟨by omega, hx.2⟩⟩
  invFun y := ⟨⟨y.1, by
    have hy := Finset.mem_Icc.mp y.2
    exact Finset.mem_Icc.mpr ⟨by omega, hy.2⟩⟩, by
    have hy := Finset.mem_Icc.mp y.2
    intro h; have hval : y.1 = 1 := congrArg Subtype.val h; omega⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := rfl

/-- Canonical equivalence `({2, ..., n} \ {n}) ≃ {2, ..., n - 1}` for `2 ≤ n`. -/
@[expose] def altInteriorSubOneEquiv {n : ℕ} (hn : 2 ≤ n) :
    {x : Finset.Icc 2 n // x ≠ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩} ≃ Finset.Icc 2 (n - 1) where
  toFun x := ⟨x.1.1, by
    have hx := Finset.mem_Icc.mp x.1.2
    have hne : x.1.1 ≠ n := fun h ↦ x.2 (Subtype.ext h)
    exact Finset.mem_Icc.mpr ⟨hx.1, by omega⟩⟩
  invFun y := ⟨⟨y.1, by
    have hy := Finset.mem_Icc.mp y.2
    exact Finset.mem_Icc.mpr ⟨hy.1, by omega⟩⟩, by
    have hy := Finset.mem_Icc.mp y.2
    intro h; have hval : y.1 = n := congrArg Subtype.val h; omega⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := rfl

/-- Canonical equivalence `{2, ..., n - 1} ≃ {1, ..., n} \ {1, n}` for `2 ≤ n`. -/
@[expose] def altInteriorEquiv {n : ℕ} (hn : 2 ≤ n) :
    Finset.Icc 2 (n - 1) ≃
      {x : Alt n // x ≠ alt n 1 le_rfl (by omega) ∧ x ≠ alt n n (by omega) le_rfl} where
  toFun x := ⟨⟨x.1, by
    have hx := Finset.mem_Icc.mp x.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ⟨by
    have hx := Finset.mem_Icc.mp x.2
    intro h; have hval : x.1 = 1 := congrArg Subtype.val h; omega, by
    have hx := Finset.mem_Icc.mp x.2
    intro h; have hval : x.1 = n := congrArg Subtype.val h; omega⟩⟩
  invFun y := ⟨y.1.1, by
    have hy := Finset.mem_Icc.mp y.1.2
    have hne1 : y.1.1 ≠ 1 := fun h ↦ y.2.1 (Subtype.ext h)
    have hnen : y.1.1 ≠ n := fun h ↦ y.2.2 (Subtype.ext h)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

end NatEquivs

section NlJoinNat

/-- Never-last composition `D₁ ◇ D₂` for domains `D₁` on `{1, ..., n - 1}` and `D₂` on
`{2, ..., n}` (`2 ≤ n`). -/
def nlJoinNat {n : ℕ} (hn : 2 ≤ n)
    (D₁ : Set (LinearOrdering (Alt (n - 1))))
    (D₂ : Set (LinearOrdering (Finset.Icc 2 n))) :
    Set (LinearOrdering (Alt n)) :=
  nlJoin (alt n 1 le_rfl (by omega)) (alt n n (by omega) le_rfl)
    (LinearOrdering.map (altEraseTopEquiv hn) '' D₁)
    (LinearOrdering.map (altEraseOneEquiv hn) '' D₂)

/-- Definitional unfolding of `nlJoinNat`. -/
theorem nlJoinNat_def {n : ℕ} (hn : 2 ≤ n)
    (D₁ : Set (LinearOrdering (Alt (n - 1))))
    (D₂ : Set (LinearOrdering (Finset.Icc 2 n))) :
    nlJoinNat hn D₁ D₂ =
      nlJoin (alt n 1 le_rfl (by omega)) (alt n n (by omega) le_rfl)
        (LinearOrdering.map (altEraseTopEquiv hn) '' D₁)
        (LinearOrdering.map (altEraseOneEquiv hn) '' D₂) := by
  unfold nlJoinNat; rfl

/-- Interior restriction union `(D₁)_{-1} ∪ (D₂)_{-n}` on `{2, ..., n - 1}`. -/
def joinInteriorNat {n : ℕ} (hn : 2 ≤ n)
    (D₁ : Set (LinearOrdering (Alt (n - 1))))
    (D₂ : Set (LinearOrdering (Finset.Icc 2 n))) :
    Set (LinearOrdering (Finset.Icc 2 (n - 1))) :=
  LinearOrdering.map (altInteriorSubTopEquiv hn) ''
      eraseAlt (alt (n - 1) 1 le_rfl (by omega)) D₁ ∪
    LinearOrdering.map (altInteriorSubOneEquiv hn) ''
      eraseAlt (⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ : Finset.Icc 2 n) D₂

private theorem joinInteriorNat_map_eq_joinInterior {n : ℕ} (hn : 2 ≤ n)
    (D₁ : Set (LinearOrdering (Alt (n - 1))))
    (D₂ : Set (LinearOrdering (Finset.Icc 2 n))) :
    LinearOrdering.map (altInteriorEquiv hn) '' joinInteriorNat hn D₁ D₂ =
      joinInterior (alt n 1 le_rfl (by omega)) (alt n n (by omega) le_rfl)
        (LinearOrdering.map (altEraseTopEquiv hn) '' D₁)
        (LinearOrdering.map (altEraseOneEquiv hn) '' D₂) := by
  rw [joinInterior_eq_restrictSet]
  ext w
  rw [Set.mem_image, mem_restrictSet]
  simp only [joinInteriorNat, Set.mem_union, Set.mem_image, mem_eraseAlt, mem_nlJoin_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w₀, (⟨u₀, ⟨u, hu, rfl⟩, rfl⟩ | ⟨v₀, ⟨v, hv, rfl⟩, rfl⟩), rfl⟩
    · refine ⟨LinearOrdering.extendBottom _ (u.map (altEraseTopEquiv hn)),
          Or.inl ⟨u.map (altEraseTopEquiv hn), ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
      ext x y
      simp only [LinearOrdering.restrict_lt, LinearOrdering.map_lt,
        LinearOrdering.extendBottom_lt_of_ne _ x.2.2 y.2.2,
        LinearOrdering.erase_lt]
      rfl
    · refine ⟨LinearOrdering.extendBottom _ (v.map (altEraseOneEquiv hn)),
          Or.inr ⟨v.map (altEraseOneEquiv hn), ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
      ext x y
      simp only [LinearOrdering.restrict_lt, LinearOrdering.map_lt,
        LinearOrdering.extendBottom_lt_of_ne _ x.2.1 y.2.1,
        LinearOrdering.erase_lt]
      rfl
  · rintro ⟨w₀, (⟨u', ⟨u, hu, rfl⟩, rfl⟩ | ⟨v', ⟨v, hv, rfl⟩, rfl⟩), rfl⟩
    · refine ⟨(u.erase (alt (n - 1) 1 le_rfl (by omega))).map (altInteriorSubTopEquiv hn),
          Or.inl ⟨u.erase _, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
      ext x y
      rw [LinearOrdering.map_lt, LinearOrdering.map_lt, LinearOrdering.erase_lt]
      refine ((LinearOrdering.restrict_lt
        {x | x ≠ alt n 1 le_rfl (by omega) ∧ x ≠ alt n n (by omega) le_rfl}
        (LinearOrdering.extendBottom (alt n n (by omega) le_rfl)
          (LinearOrdering.map (altEraseTopEquiv hn) u)) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩).trans ?_).symm
      rw [LinearOrdering.extendBottom_lt_of_ne _ x.2.2 y.2.2, LinearOrdering.map_lt]
      rfl
    · refine ⟨(v.erase ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩).map (altInteriorSubOneEquiv hn),
          Or.inr ⟨v.erase _, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
      ext x y
      rw [LinearOrdering.map_lt, LinearOrdering.map_lt, LinearOrdering.erase_lt]
      refine ((LinearOrdering.restrict_lt
        {x | x ≠ alt n 1 le_rfl (by omega) ∧ x ≠ alt n n (by omega) le_rfl}
        (LinearOrdering.extendBottom (alt n 1 le_rfl (by omega))
          (LinearOrdering.map (altEraseOneEquiv hn) v)) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩).trans ?_).symm
      rw [LinearOrdering.extendBottom_lt_of_ne _ x.2.1 y.2.1, LinearOrdering.map_lt]
      rfl

private theorem alt_one_ne_n {n : ℕ} (hn : 2 ≤ n) :
    alt n 1 le_rfl (by omega) ≠ alt n n (by omega) le_rfl := by
  intro h; have hval : (1 : ℕ) = n := congrArg Subtype.val h; omega

/-- **Theorem 1 (Condorcetness on `[n]`, repaired)**: If `joinInteriorNat hn D₁ D₂` is Condorcet,
`1` is neither a right obstruction nor never-third on `{1, i, j}` in `D₁`, and `n` is neither a
right obstruction nor never-third on `{i, j, n}` in `D₂`, then `nlJoinNat hn D₁ D₂` is
Condorcet. -/
theorem nlJoinNat_isCondorcet {n : ℕ} (hn : 2 ≤ n)
    {D₁ : Set (LinearOrdering (Alt (n - 1)))}
    {D₂ : Set (LinearOrdering (Finset.Icc 2 n))}
    (hE : IsCondorcet (joinInteriorNat hn D₁ D₂))
    (hno₁ : ∀ i j : Alt (n - 1), i ≠ j →
      i ≠ alt (n - 1) 1 le_rfl (by omega) → j ≠ alt (n - 1) 1 le_rfl (by omega) →
      ¬IsRightObstruction D₁ (alt (n - 1) 1 le_rfl (by omega)) i j)
    (hno₂ : ∀ i j : Finset.Icc 2 n, i ≠ j →
      i ≠ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ →
      j ≠ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ →
      ¬IsRightObstruction D₂ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ i j)
    (hnn₁ : ∀ i j : Alt (n - 1), i ≠ j →
      i ≠ alt (n - 1) 1 le_rfl (by omega) → j ≠ alt (n - 1) 1 le_rfl (by omega) →
      ¬SatisfiesNever D₁ (alt (n - 1) 1 le_rfl (by omega))
        (alt (n - 1) 1 le_rfl (by omega)) i j .third)
    (hnn₂ : ∀ i j : Finset.Icc 2 n, i ≠ j →
      i ≠ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ →
      j ≠ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ →
      ¬SatisfiesNever D₂ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ i j .third) :
    IsCondorcet (nlJoinNat hn D₁ D₂) := by
  rw [nlJoinNat_def]
  have hE' : IsCondorcet (joinInterior (alt n 1 le_rfl (by omega)) (alt n n (by omega) le_rfl)
      (LinearOrdering.map (altEraseTopEquiv hn) '' D₁)
      (LinearOrdering.map (altEraseOneEquiv hn) '' D₂)) := by
    rw [← joinInteriorNat_map_eq_joinInterior, isCondorcet_image_map_iff]
    exact hE
  have heq₁ : altEraseTopEquiv hn (alt (n - 1) 1 le_rfl (by omega)) =
      ⟨alt n 1 le_rfl (by omega), alt_one_ne_n hn⟩ := Subtype.ext (Subtype.ext rfl)
  have heqₙ : altEraseOneEquiv hn ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ =
      ⟨alt n n (by omega) le_rfl, (alt_one_ne_n hn).symm⟩ := Subtype.ext (Subtype.ext rfl)
  refine nlJoin_isCondorcet (alt_one_ne_n hn) hE' ?_ ?_ ?_ ?_
  · intro i j hij hi1 hj1 hobs
    rw [← (altEraseTopEquiv hn).apply_symm_apply i,
        ← (altEraseTopEquiv hn).apply_symm_apply j, ← heq₁,
        isRightObstruction_image_map_apply_iff] at hobs
    refine hno₁ _ _ ((altEraseTopEquiv hn).symm.injective.ne hij) ?_ ?_ hobs
    · intro h; apply hi1
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heq₁] using congrArg (altEraseTopEquiv hn) h)
    · intro h; apply hj1
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heq₁] using congrArg (altEraseTopEquiv hn) h)
  · intro i j hij hin hjn hobs
    rw [← (altEraseOneEquiv hn).apply_symm_apply i,
        ← (altEraseOneEquiv hn).apply_symm_apply j, ← heqₙ,
        isRightObstruction_image_map_apply_iff] at hobs
    refine hno₂ _ _ ((altEraseOneEquiv hn).symm.injective.ne hij) ?_ ?_ hobs
    · intro h; apply hin
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heqₙ] using congrArg (altEraseOneEquiv hn) h)
    · intro h; apply hjn
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heqₙ] using congrArg (altEraseOneEquiv hn) h)
  · intro i j hij hi1 hj1 hsat
    rw [← (altEraseTopEquiv hn).apply_symm_apply i,
        ← (altEraseTopEquiv hn).apply_symm_apply j, ← heq₁,
        satisfiesNever_image_map_apply_iff] at hsat
    refine hnn₁ _ _ ((altEraseTopEquiv hn).symm.injective.ne hij) ?_ ?_ hsat
    · intro h; apply hi1
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heq₁] using congrArg (altEraseTopEquiv hn) h)
    · intro h; apply hj1
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heq₁] using congrArg (altEraseTopEquiv hn) h)
  · intro i j hij hin hjn hsat
    rw [← (altEraseOneEquiv hn).apply_symm_apply i,
        ← (altEraseOneEquiv hn).apply_symm_apply j, ← heqₙ,
        satisfiesNever_image_map_apply_iff] at hsat
    refine hnn₂ _ _ ((altEraseOneEquiv hn).symm.injective.ne hij) ?_ ?_ hsat
    · intro h; apply hin
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heqₙ] using congrArg (altEraseOneEquiv hn) h)
    · intro h; apply hjn
      exact congrArg Subtype.val (by
        simpa only [Equiv.apply_symm_apply, heqₙ] using congrArg (altEraseOneEquiv hn) h)

/-- Cardinality lower bound `3 ≤ ENat.card (Alt n)` for `3 ≤ n`. -/
theorem three_le_enat_card_alt {n : ℕ} (hn : 3 ≤ n) : 3 ≤ ENat.card (Alt n) := by
  rw [ENat.card_congr (altEquivFin n), ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact Nat.cast_le.mpr hn

/-- Cardinality lower bound `4 ≤ ENat.card (Alt n)` for `4 ≤ n`. -/
theorem four_le_enat_card_alt {n : ℕ} (hn : 4 ≤ n) : 4 ≤ ENat.card (Alt n) := by
  rw [ENat.card_congr (altEquivFin n), ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact Nat.cast_le.mpr hn

/-- **Theorem 1 (Ampleness on `[n]` for `3 ≤ n`)**. -/
theorem nlJoinNat_isAmple {n : ℕ} (hn : 3 ≤ n)
    {D₁ : Set (LinearOrdering (Alt (n - 1)))}
    {D₂ : Set (LinearOrdering (Finset.Icc 2 n))}
    (hA₁ : IsAmple D₁) (hA₂ : IsAmple D₂) :
    IsAmple (nlJoinNat (by omega) D₁ D₂) := by
  rw [nlJoinNat_def]
  exact nlJoin_isAmple_of_card (three_le_enat_card_alt hn) (alt_one_ne_n (by omega))
    ((isAmple_image_map_iff _ _).mpr hA₁) ((isAmple_image_map_iff _ _).mpr hA₂)

/-- **Theorem 1 (Maximality on `[n]`, repaired)**. -/
theorem nlJoinNat_isMaximal {n : ℕ} (hn : 2 ≤ n)
    {D₁ : Set (LinearOrdering (Alt (n - 1)))}
    {D₂ : Set (LinearOrdering (Finset.Icc 2 n))}
    (hD₁ : IsMaximal D₁) (hD₂ : IsMaximal D₂) (hA₁ : IsAmple D₁) (hA₂ : IsAmple D₂)
    (hcond : IsCondorcet (nlJoinNat hn D₁ D₂)) :
    IsMaximal (nlJoinNat hn D₁ D₂) := by
  rw [nlJoinNat_def] at hcond ⊢
  exact nlJoin_isMaximal_of_isCondorcet (alt_one_ne_n hn) hcond
    ((isMaximal_image_map_iff _ _).mpr hD₁) ((isMaximal_image_map_iff _ _).mpr hD₂)
    ((isAmple_image_map_iff _ _).mpr hA₁) ((isAmple_image_map_iff _ _).mpr hA₂)

/-- **Theorem 1 (Copiousness on `[n]` for `4 ≤ n`, repaired)**. -/
theorem nlJoinNat_isCopious {n : ℕ} (hn : 4 ≤ n)
    {D₁ : Set (LinearOrdering (Alt (n - 1)))}
    {D₂ : Set (LinearOrdering (Finset.Icc 2 n))}
    (hcop₁ : IsCopious D₁) (hcop₂ : IsCopious D₂)
    (hcond : IsCondorcet (nlJoinNat (by omega) D₁ D₂)) :
    IsCopious (nlJoinNat (by omega) D₁ D₂) := by
  rw [nlJoinNat_def] at hcond ⊢
  exact nlJoin_isCopious_of_isCondorcet (four_le_enat_card_alt hn) (alt_one_ne_n (by omega))
    hcond ((isCopious_image_map_iff _ _).mpr hcop₁) ((isCopious_image_map_iff _ _).mpr hcop₂)

end NlJoinNat

section ComputableTupleBridge

/-- Exposed boolean equality on `PermTuple3` for fast `decide` across modules. -/
@[expose] def beqTuple3 (t₁ t₂ : PermTuple3) : Bool :=
  t₁.a == t₂.a && t₁.b == t₂.b && t₁.c == t₂.c

theorem beqTuple3_eq_true_iff (t₁ t₂ : PermTuple3) :
    beqTuple3 t₁ t₂ = true ↔ t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁, _⟩
  rcases t₂ with ⟨a₂, b₂, c₂, _⟩
  simp [beqTuple3, and_assoc]

theorem beqTuple3_eq_beq (t₁ t₂ : PermTuple3) : beqTuple3 t₁ t₂ = (t₁ == t₂) :=
  Bool.eq_iff_iff.mpr (by simp [beqTuple3_eq_true_iff])

/-- Exposed boolean equality on `PermTuple4` for fast `decide` across modules. -/
@[expose] def beqTuple4 (t₁ t₂ : PermTuple4) : Bool :=
  t₁.a == t₂.a && t₁.b == t₂.b && t₁.c == t₂.c && t₁.d == t₂.d

theorem beqTuple4_eq_true_iff (t₁ t₂ : PermTuple4) :
    beqTuple4 t₁ t₂ = true ↔ t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁, d₁, _⟩
  rcases t₂ with ⟨a₂, b₂, c₂, d₂, _⟩
  simp [beqTuple4, and_assoc]

theorem beqTuple4_eq_beq (t₁ t₂ : PermTuple4) : beqTuple4 t₁ t₂ = (t₁ == t₂) :=
  Bool.eq_iff_iff.mpr (by simp [beqTuple4_eq_true_iff])

private theorem mem_domain3_exists (L : List PermTuple3) {w : LinearOrdering (Fin 3)} :
    w ∈ domain3 L ↔ ∃ t ∈ L, mkOrder3 t = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨t, ht, htw⟩ ↦ htw ▸ (mem_domain3_iff L t).mpr ht⟩
  obtain ⟨t, rfl⟩ := exists_mkOrder3 w
  exact ⟨t, (mem_domain3_iff L t).mp hw, rfl⟩

/-- Exposed computable maximality check for `domain3 L`. -/
@[expose] def isMaximal3Bool' (L : List PermTuple3) : Bool :=
  isCondorcet3Bool L &&
    allPermTuples3.all fun t ↦ L.any (beqTuple3 · t) || !isCondorcet3Bool (t :: L)

theorem isMaximal3Bool'_eq (L : List PermTuple3) : isMaximal3Bool' L = isMaximal3Bool L := by
  have h : (fun t ↦ L.any (beqTuple3 · t) || !isCondorcet3Bool (t :: L)) =
      (fun t ↦ L.any (· == t) || !isCondorcet3Bool (t :: L)) := by
    funext t; simp only [beqTuple3_eq_beq]
  exact congrArg (fun f ↦ isCondorcet3Bool L && allPermTuples3.all f) h

theorem isMaximal_domain3_iff' (L : List PermTuple3) :
    isMaximal3Bool' L = true ↔ IsMaximal (domain3 L) := by
  rw [isMaximal3Bool'_eq, isMaximal3Bool_iff]

/-- Exposed computable list-set equality for `List PermTuple3`. -/
@[expose] def sameSet3Bool (L₁ L₂ : List PermTuple3) : Bool :=
  L₁.all (fun t ↦ L₂.any (beqTuple3 · t)) && L₂.all (fun t ↦ L₁.any (beqTuple3 · t))

theorem domain3_eq_of_sameSet3Bool {L₁ L₂ : List PermTuple3} (h : sameSet3Bool L₁ L₂ = true) :
    domain3 L₁ = domain3 L₂ := by
  simp only [sameSet3Bool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beqTuple3_eq_true_iff] at h
  ext w
  simp only [mem_domain3_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t', ht', rfl⟩ := h.1 t ht
    exact ⟨t', ht', rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t', ht', rfl⟩ := h.2 t ht
    exact ⟨t', ht', rfl⟩

/-- `sameSet3Bool L₁ L₂ = true` iff `domain3 L₁ = domain3 L₂`. -/
theorem sameSet3Bool_iff (L₁ L₂ : List PermTuple3) :
    sameSet3Bool L₁ L₂ = true ↔ domain3 L₁ = domain3 L₂ := by
  refine ⟨domain3_eq_of_sameSet3Bool, fun heq ↦ ?_⟩
  simp only [sameSet3Bool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beqTuple3_eq_true_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmem : mkOrder3 t ∈ domain3 L₂ := heq ▸ (mem_domain3_iff L₁ t).mpr ht
    exact ⟨t, (mem_domain3_iff L₂ t).mp hmem, rfl⟩
  · have hmem : mkOrder3 t ∈ domain3 L₁ := heq.symm ▸ (mem_domain3_iff L₂ t).mpr ht
    exact ⟨t, (mem_domain3_iff L₁ t).mp hmem, rfl⟩

/-- Exposed computable maximality check for `domain4 L`. -/
@[expose] def isMaximal4Bool' (L : List PermTuple4) : Bool :=
  isCondorcet4Bool L &&
    allPermTuples4.all fun t ↦ L.any (beqTuple4 · t) || !isCondorcet4Bool (t :: L)

theorem isMaximal4Bool'_eq (L : List PermTuple4) : isMaximal4Bool' L = isMaximal4Bool L := by
  have h : (fun t ↦ L.any (beqTuple4 · t) || !isCondorcet4Bool (t :: L)) =
      (fun t ↦ L.any (· == t) || !isCondorcet4Bool (t :: L)) := by
    funext t; simp only [beqTuple4_eq_beq]
  exact congrArg (fun f ↦ isCondorcet4Bool L && allPermTuples4.all f) h

theorem isMaximal_domainAlt4_iff' (L : List PermTuple4) :
    isMaximal4Bool' L = true ↔ IsMaximal (domainAlt4 L) := by
  rw [isMaximal4Bool'_eq, isMaximal_domainAlt4_iff]

/-- Exposed computable maximal-width check for `domain4 L`. -/
@[expose] def hasMaximalWidth4Bool' (L : List PermTuple4) : Bool :=
  L.any fun t ↦ L.any (beqTuple4 · t.rev)

theorem hasMaximalWidth4Bool'_eq (L : List PermTuple4) :
    hasMaximalWidth4Bool' L = hasMaximalWidth4Bool L := by
  have h : (fun t : PermTuple4 ↦ L.any (beqTuple4 · t.rev)) = (fun t ↦ L.any (· == t.rev)) := by
    funext t; simp only [beqTuple4_eq_beq]
  exact congrArg (List.any L) h

theorem hasMaximalWidth_domainAlt4_iff' (L : List PermTuple4) :
    hasMaximalWidth4Bool' L = true ↔ HasMaximalWidth (domainAlt4 L) := by
  rw [hasMaximalWidth4Bool'_eq, hasMaximalWidth_domainAlt4_iff]

/-- Exposed computable 4-never-condition characterization for `domain4 L`. -/
@[expose] def eqFourNever4Bool' (L : List PermTuple4) (c₁ c₂ c₃ c₄ : NeverSpec4) : Bool :=
  allPermTuples4.all fun t ↦
    L.any (beqTuple4 · t) ==
      (!atRank4Bool t c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2.1 c₁.2.2.2.2 &&
       !atRank4Bool t c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2.1 c₂.2.2.2.2 &&
       !atRank4Bool t c₃.1 c₃.2.1 c₃.2.2.1 c₃.2.2.2.1 c₃.2.2.2.2 &&
       !atRank4Bool t c₄.1 c₄.2.1 c₄.2.2.1 c₄.2.2.2.1 c₄.2.2.2.2)

theorem eqFourNever4Bool'_eq (L : List PermTuple4) (c₁ c₂ c₃ c₄ : NeverSpec4) :
    eqFourNever4Bool' L c₁ c₂ c₃ c₄ = eqFourNever4Bool L c₁ c₂ c₃ c₄ := by
  have h : (fun t ↦ L.any (beqTuple4 · t) ==
        (!atRank4Bool t c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2.1 c₁.2.2.2.2 &&
         !atRank4Bool t c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2.1 c₂.2.2.2.2 &&
         !atRank4Bool t c₃.1 c₃.2.1 c₃.2.2.1 c₃.2.2.2.1 c₃.2.2.2.2 &&
         !atRank4Bool t c₄.1 c₄.2.1 c₄.2.2.1 c₄.2.2.2.1 c₄.2.2.2.2)) =
      (fun t ↦ L.any (· == t) ==
        (!atRank4Bool t c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2.1 c₁.2.2.2.2 &&
         !atRank4Bool t c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2.1 c₂.2.2.2.2 &&
         !atRank4Bool t c₃.1 c₃.2.1 c₃.2.2.1 c₃.2.2.2.1 c₃.2.2.2.2 &&
         !atRank4Bool t c₄.1 c₄.2.1 c₄.2.2.1 c₄.2.2.2.1 c₄.2.2.2.2)) := by
    funext t; simp only [beqTuple4_eq_beq]
  exact congrArg (List.all allPermTuples4) h

theorem domainAlt4_eq_inter_four_never_of_bool' (L : List PermTuple4)
    (c₁ c₂ c₃ c₄ : NeverSpec4) (h : eqFourNever4Bool' L c₁ c₂ c₃ c₄ = true) :
    domainAlt4 L =
      neverDomainAlt4 c₁ ∩ neverDomainAlt4 c₂ ∩ neverDomainAlt4 c₃ ∩ neverDomainAlt4 c₄ :=
  domainAlt4_eq_inter_four_never_of_bool L c₁ c₂ c₃ c₄ ((eqFourNever4Bool'_eq ..).symm.trans h)

/-- Exposed computable edge predicate for `domain4 L`. -/
@[expose] def edge4Bool' (L : List PermTuple4) (tu tv : PermTuple4) : Bool :=
  !beqTuple4 tu tv &&
    L.all fun tw ↦ beqTuple4 tw tu || beqTuple4 tw tv || !between4Bool tu tw tv

theorem edge4Bool'_eq (L : List PermTuple4) (tu tv : PermTuple4) :
    edge4Bool' L tu tv = edge4Bool L tu tv := by
  have h1 : (!beqTuple4 tu tv) = (tu != tv) := by simp only [beqTuple4_eq_beq, bne]
  have h2 : (L.all fun tw ↦ beqTuple4 tw tu || beqTuple4 tw tv || !between4Bool tu tw tv) =
      (L.all fun tw ↦ tw == tu || tw == tv || !between4Bool tu tw tv) := by
    congr 1; funext tw; simp only [beqTuple4_eq_beq]
  exact congrArg₂ (· && ·) h1 h2

/-- Exposed computable exact-edge check for `domain4 L`. -/
@[expose] def hasExactEdgesBool' (L : List PermTuple4)
    (edges : List (PermTuple4 × PermTuple4)) : Bool :=
  L.all fun u ↦ L.all fun v ↦
    edge4Bool' L u v ==
      (edges.any (fun p ↦ beqTuple4 p.1 u && beqTuple4 p.2 v) ||
       edges.any (fun p ↦ beqTuple4 p.1 v && beqTuple4 p.2 u))

theorem hasExactEdgesBool'_eq (L : List PermTuple4)
    (edges : List (PermTuple4 × PermTuple4)) :
    hasExactEdgesBool' L edges = hasExactEdgesBool L edges := by
  have hp : ∀ u v : PermTuple4,
      (edges.any fun p ↦ beqTuple4 p.1 u && beqTuple4 p.2 v) = edges.any (· == (u, v)) := by
    intro u v
    congr 1; funext p
    apply Bool.eq_iff_iff.mpr
    simp [beqTuple4_eq_true_iff, Prod.ext_iff]
  have hf : (fun u ↦ L.all fun v ↦
      edge4Bool' L u v ==
        (edges.any (fun p ↦ beqTuple4 p.1 u && beqTuple4 p.2 v) ||
         edges.any (fun p ↦ beqTuple4 p.1 v && beqTuple4 p.2 u))) =
      (fun u ↦ L.all fun v ↦
        edge4Bool L u v == (edges.any (· == (u, v)) || edges.any (· == (v, u)))) := by
    funext u; congr 1; funext v; rw [edge4Bool'_eq, hp, hp]
  exact congrArg (List.all L) hf

theorem coveringGraph_domainAlt4_exact_edges_of_bool' (L : List PermTuple4)
    (edges : List (PermTuple4 × PermTuple4)) (h : hasExactEdgesBool' L edges = true)
    (u v : domainAlt4 L) :
    (coveringGraph (domainAlt4 L)).Adj u v ↔
      ∃ p ∈ edges, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) :=
  coveringGraph_domainAlt4_exact_edges_of_bool L edges ((hasExactEdgesBool'_eq ..).symm.trans h) u v

/-- Exposed computable list-set equality for `List PermTuple4`. -/
@[expose] def sameSet4Bool (L₁ L₂ : List PermTuple4) : Bool :=
  L₁.all (fun t ↦ L₂.any (beqTuple4 · t)) && L₂.all (fun t ↦ L₁.any (beqTuple4 · t))

theorem domainAlt4_eq_of_sameSet4Bool {L₁ L₂ : List PermTuple4} (h : sameSet4Bool L₁ L₂ = true) :
    domainAlt4 L₁ = domainAlt4 L₂ := by
  simp only [sameSet4Bool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beqTuple4_eq_true_iff] at h
  ext w
  simp only [mem_domainAlt4_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t', ht', rfl⟩ := h.1 t ht
    exact ⟨t', ht', rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t', ht', rfl⟩ := h.2 t ht
    exact ⟨t', ht', rfl⟩

/-- `sameSet4Bool L₁ L₂ = true` iff `domainAlt4 L₁ = domainAlt4 L₂`. -/
theorem sameSet4Bool_iff (L₁ L₂ : List PermTuple4) :
    sameSet4Bool L₁ L₂ = true ↔ domainAlt4 L₁ = domainAlt4 L₂ := by
  refine ⟨domainAlt4_eq_of_sameSet4Bool, fun heq ↦ ?_⟩
  simp only [sameSet4Bool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beqTuple4_eq_true_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmem : mkAlt4 t ∈ domainAlt4 L₂ := heq ▸ (mem_domainAlt4_iff L₁ t).mpr ht
    exact ⟨t, (mem_domainAlt4_iff L₂ t).mp hmem, rfl⟩
  · have hmem : mkAlt4 t ∈ domainAlt4 L₁ := heq.symm ▸ (mem_domainAlt4_iff L₂ t).mpr ht
    exact ⟨t, (mem_domainAlt4_iff L₁ t).mp hmem, rfl⟩

/-- Exposed boolean equality on `RankPos`. -/
@[expose] def beqRankPos : RankPos → RankPos → Bool
  | .first, .first => true
  | .second, .second => true
  | .third, .third => true
  | _, _ => false

theorem beqRankPos_eq_true_iff (k₁ k₂ : RankPos) : beqRankPos k₁ k₂ = true ↔ k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> simp [beqRankPos]

/-- Exposed computable check that `domain3 L = neverTripleDomain x a b c k`. -/
@[expose] def eqOneNever3Bool (L : List PermTuple3) (x a b c : Fin 3) (k : RankPos) : Bool :=
  allPermTuples3.all fun t ↦ L.any (beqTuple3 · t) == !atRank3Bool t x a b c k

/-- Exposed computable check for `IsRightObstruction (domain3 L) a b c` when `domain3 L` is
Condorcet. -/
@[expose] def isRightObstruction3Bool (L : List PermTuple3) (a b c : Fin 3) : Bool :=
  a != b && a != c && b != c &&
    (satisfiesNever3Bool L c a b c .first || satisfiesNever3Bool L b a b c .second) &&
    [a, b, c].all fun x ↦ [RankPos.first, .second, .third].all fun k ↦
      !satisfiesNever3Bool L x a b c k ||
        ((x == c && beqRankPos k .first) || (x == b && beqRankPos k .second))

theorem isRightObstruction3Bool_iff {L : List PermTuple3} (hC : isCondorcet3Bool L = true)
    (a b c : Fin 3) :
    isRightObstruction3Bool L a b c = true ↔ IsRightObstruction (domain3 L) a b c := by
  by_cases hne : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [isRightObstruction_iff ((isCondorcet3Bool_iff L).mp hC) hne.1 hne.2.1 hne.2.2]
    simp only [isRightObstruction3Bool, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true,
      List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true',
      Bool.eq_false_iff, beq_iff_eq, beqRankPos_eq_true_iff, satisfiesNever3Bool_iff]
    refine ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, fun x hx k hsat ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨⟨⟨hne.1, hne.2.1⟩, hne.2.2⟩, h1⟩, fun x hx k _ ↦ ?_⟩⟩
    · have hx' : x = a ∨ x = b ∨ x = c := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
      have hk : k = .first ∨ k = .second ∨ k = .third := by cases k <;> simp
      exact (h2 x hx' k hk).resolve_left
        (not_not.mpr ((satisfiesNever3Bool_iff L x a b c k).mpr hsat))
    · by_cases hsat : SatisfiesNever (domain3 L) x a b c k
      · exact Or.inr (h2 x (by rcases hx with rfl | rfl | rfl <;> simp) k hsat)
      · exact Or.inl (mt (satisfiesNever3Bool_iff L x a b c k).mp hsat)
  · simp only [isRightObstruction3Bool, isRightObstruction_def, Bool.and_eq_true, bne_iff_ne]
    refine ⟨fun h ↦ absurd ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩ hne,
      fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hne⟩

end ComputableTupleBridge

section ConcreteJoin3To4

/-- Construct a `LinearOrdering (Alt 3)` from `t : PermTuple3`. -/
def mkAlt3 (t : PermTuple3) : LinearOrdering (Alt 3) :=
  (mkOrder3 t).map (altEquivFin 3).symm

/-- Characterization of `lt` for `mkAlt3 t`. -/
@[simp]
theorem mkAlt3_lt_iff (t : PermTuple3) (x y : Alt 3) :
    (mkAlt3 t).lt x y ↔ pos3 t (altEquivFin 3 x) < pos3 t (altEquivFin 3 y) := by
  simp [mkAlt3]

/-- `mkAlt3` is injective. -/
theorem mkAlt3_injective : Function.Injective mkAlt3 :=
  (LinearOrdering.map_injective _).comp mkOrder3_injective

/-- Injectivity equivalence for `mkAlt3`. -/
@[simp]
theorem mkAlt3_inj {t₁ t₂ : PermTuple3} : mkAlt3 t₁ = mkAlt3 t₂ ↔ t₁ = t₂ :=
  mkAlt3_injective.eq_iff

/-- Domain on `Alt 3` generated by a list of `PermTuple3`. -/
def domainAlt3 (L : List PermTuple3) : Set (LinearOrdering (Alt 3)) :=
  LinearOrdering.map (altEquivFin 3).symm '' domain3 L

/-- Membership characterization for `domainAlt3`. -/
@[simp]
theorem mem_domainAlt3_iff (L : List PermTuple3) (t : PermTuple3) :
    mkAlt3 t ∈ domainAlt3 L ↔ t ∈ L := by
  refine ⟨?_, fun ht ↦ ⟨mkOrder3 t, (mem_domain3_iff L t).mpr ht, rfl⟩⟩
  rintro ⟨w, hw, heq⟩
  have hweq : w = mkOrder3 t := LinearOrdering.map_injective _ heq
  rw [hweq, mem_domain3_iff] at hw
  exact hw

/-- Elimination rule for `domainAlt3 L`. -/
theorem mem_domainAlt3_exists (L : List PermTuple3) {w : LinearOrdering (Alt 3)} :
    w ∈ domainAlt3 L ↔ ∃ t ∈ L, mkAlt3 t = w := by
  refine ⟨?_, fun ⟨t, ht, htw⟩ ↦ htw ▸ (mem_domainAlt3_iff L t).mpr ht⟩
  rintro ⟨u, hu, rfl⟩
  obtain ⟨t, rfl⟩ := exists_mkOrder3 u
  rw [mem_domain3_iff] at hu
  exact ⟨t, hu, rfl⟩

/-- `sameSet3Bool L₁ L₂ = true` iff `domainAlt3 L₁ = domainAlt3 L₂`. -/
theorem sameSet3Bool_domainAlt3_iff (L₁ L₂ : List PermTuple3) :
    sameSet3Bool L₁ L₂ = true ↔ domainAlt3 L₁ = domainAlt3 L₂ := by
  rw [sameSet3Bool_iff]
  refine ⟨fun h ↦ by rw [domainAlt3, domainAlt3, h], fun h ↦ ?_⟩
  ext w
  have heq : LinearOrdering.map (altEquivFin 3).symm '' domain3 L₁ =
      LinearOrdering.map (altEquivFin 3).symm '' domain3 L₂ := h
  constructor <;> intro hw
  · have hmem : w.map (altEquivFin 3).symm ∈
        LinearOrdering.map (altEquivFin 3).symm '' domain3 L₂ :=
      heq ▸ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, huw⟩ := hmem
    exact (LinearOrdering.map_injective _ huw) ▸ hu
  · have hmem : w.map (altEquivFin 3).symm ∈
        LinearOrdering.map (altEquivFin 3).symm '' domain3 L₁ :=
      heq.symm ▸ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, huw⟩ := hmem
    exact (LinearOrdering.map_injective _ huw) ▸ hu

/-- Canonical equivalence `Fin 3 ≃ {2, 3, 4}`. -/
@[expose] def tail4Equiv : Fin 3 ≃ Finset.Icc 2 4 where
  toFun i := ⟨i.1 + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun y := ⟨y.1 - 2, by have hy := Finset.mem_Icc.mp y.2; omega⟩
  left_inv i := by ext; simp
  right_inv y := by ext; dsimp; have hy := Finset.mem_Icc.mp y.2; omega

/-- Construct a `LinearOrdering (Finset.Icc 2 4)` from `t : PermTuple3`. -/
def mkTail4 (t : PermTuple3) : LinearOrdering (Finset.Icc 2 4) :=
  (mkOrder3 t).map tail4Equiv

/-- Characterization of `lt` for `mkTail4 t`. -/
@[simp]
theorem mkTail4_lt_iff (t : PermTuple3) (x y : Finset.Icc 2 4) :
    (mkTail4 t).lt x y ↔ pos3 t (tail4Equiv.symm x) < pos3 t (tail4Equiv.symm y) := by
  simp [mkTail4]

/-- `mkTail4` is injective. -/
theorem mkTail4_injective : Function.Injective mkTail4 :=
  (LinearOrdering.map_injective _).comp mkOrder3_injective

/-- Injectivity equivalence for `mkTail4`. -/
@[simp]
theorem mkTail4_inj {t₁ t₂ : PermTuple3} : mkTail4 t₁ = mkTail4 t₂ ↔ t₁ = t₂ :=
  mkTail4_injective.eq_iff

/-- Domain on `{2, 3, 4}` generated by a list of `PermTuple3`. -/
def domainTail4 (L : List PermTuple3) : Set (LinearOrdering (Finset.Icc 2 4)) :=
  LinearOrdering.map tail4Equiv '' domain3 L

/-- Membership characterization for `domainTail4`. -/
@[simp]
theorem mem_domainTail4_iff (L : List PermTuple3) (t : PermTuple3) :
    mkTail4 t ∈ domainTail4 L ↔ t ∈ L := by
  refine ⟨?_, fun ht ↦ ⟨mkOrder3 t, (mem_domain3_iff L t).mpr ht, rfl⟩⟩
  rintro ⟨w, hw, heq⟩
  have hweq : w = mkOrder3 t := LinearOrdering.map_injective _ heq
  rw [hweq, mem_domain3_iff] at hw
  exact hw

/-- Elimination rule for `domainTail4 L`. -/
theorem mem_domainTail4_exists (L : List PermTuple3) {w : LinearOrdering (Finset.Icc 2 4)} :
    w ∈ domainTail4 L ↔ ∃ t ∈ L, mkTail4 t = w := by
  refine ⟨?_, fun ⟨t, ht, htw⟩ ↦ htw ▸ (mem_domainTail4_iff L t).mpr ht⟩
  rintro ⟨u, hu, rfl⟩
  obtain ⟨t, rfl⟩ := exists_mkOrder3 u
  rw [mem_domain3_iff] at hu
  exact ⟨t, hu, rfl⟩

/-- `IsRightObstruction` on `domainAlt3 L` via `isRightObstruction3Bool`. -/
theorem isRightObstruction_domainAlt3_iff {L : List PermTuple3} (hC : isCondorcet3Bool L = true)
    (a b c : Fin 3) :
    IsRightObstruction (domainAlt3 L) ((altEquivFin 3).symm a) ((altEquivFin 3).symm b)
      ((altEquivFin 3).symm c) ↔ isRightObstruction3Bool L a b c = true := by
  rw [domainAlt3, isRightObstruction_image_map_apply_iff, isRightObstruction3Bool_iff hC]

/-- Image of `neverTripleDomain` under `LinearOrdering.map e`. -/
theorem image_map_neverTripleDomain {α β : Type*} (e : α ≃ β) (x a b c : α) (k : RankPos) :
    LinearOrdering.map e '' neverTripleDomain x a b c k =
      neverTripleDomain (e x) (e a) (e b) (e c) k := by
  ext w
  simp only [Set.mem_image, mem_neverTripleDomain]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩ hat
    rw [atTripleRank_map_apply_iff] at hat
    exact hu hat
  · intro hat
    refine ⟨w.map e.symm, ?_, by rw [LinearOrdering.map_trans]; simp⟩
    intro hat'
    apply hat
    have hmap : w = (w.map e.symm).map e := by rw [LinearOrdering.map_trans]; simp
    rw [hmap, atTripleRank_map_apply_iff]
    exact hat'

/-- If `eqOneNever3Bool L x a b c k = true`, then `domain3 L = neverTripleDomain x a b c k`. -/
theorem domain3_eq_neverTripleDomain_of_bool (L : List PermTuple3) (x a b c : Fin 3)
    (k : RankPos) (h : eqOneNever3Bool L x a b c k = true) :
    domain3 L = neverTripleDomain x a b c k := by
  ext w
  obtain ⟨t, rfl⟩ := exists_mkOrder3 w
  simp only [eqOneNever3Bool, List.all_eq_true, beq_iff_eq] at h
  have ht := h t (mem_allPermTuples3 t)
  simp only [mem_domain3_iff, mem_neverTripleDomain, ← atRank3Bool_iff]
  have hL : t ∈ L ↔ L.any (beqTuple3 · t) = true := by
    simp [List.any_eq_true, beqTuple3_eq_true_iff]
  rw [hL, ht]
  simp

/-- Transport of `domain3_eq_neverTripleDomain_of_bool` to `domainAlt3 L`. -/
theorem domainAlt3_eq_neverTripleDomain_of_bool (L : List PermTuple3) (x a b c : Fin 3)
    (k : RankPos) (h : eqOneNever3Bool L x a b c k = true) :
    domainAlt3 L = neverTripleDomain ((altEquivFin 3).symm x) ((altEquivFin 3).symm a)
      ((altEquivFin 3).symm b) ((altEquivFin 3).symm c) k := by
  rw [domainAlt3, domain3_eq_neverTripleDomain_of_bool L x a b c k h, image_map_neverTripleDomain]

/-- Transport of `domain3_eq_neverTripleDomain_of_bool` to `domainTail4 L`. -/
theorem domainTail4_eq_neverTripleDomain_of_bool (L : List PermTuple3) (x a b c : Fin 3)
    (k : RankPos) (h : eqOneNever3Bool L x a b c k = true) :
    domainTail4 L = neverTripleDomain (tail4Equiv x) (tail4Equiv a)
      (tail4Equiv b) (tail4Equiv c) k := by
  rw [domainTail4, domain3_eq_neverTripleDomain_of_bool L x a b c k h, image_map_neverTripleDomain]

/-- `domainAlt3 L` is Condorcet iff `isCondorcet3Bool L = true`. -/
theorem isCondorcet_domainAlt3_iff (L : List PermTuple3) :
    IsCondorcet (domainAlt3 L) ↔ isCondorcet3Bool L = true := by
  rw [domainAlt3, isCondorcet_image_map_iff, isCondorcet3Bool_iff]

/-- `domainAlt3 L` is maximal iff `isMaximal3Bool' L = true`. -/
theorem isMaximal_domainAlt3_iff' (L : List PermTuple3) :
    IsMaximal (domainAlt3 L) ↔ isMaximal3Bool' L = true := by
  rw [domainAlt3, isMaximal_image_map_iff, isMaximal_domain3_iff']

/-- `SatisfiesNever` on `domainAlt3 L` via `satisfiesNever3Bool`. -/
theorem satisfiesNever_domainAlt3_iff (L : List PermTuple3) (x a b c : Fin 3) (k : RankPos) :
    SatisfiesNever (domainAlt3 L) ((altEquivFin 3).symm x) ((altEquivFin 3).symm a)
      ((altEquivFin 3).symm b) ((altEquivFin 3).symm c) k ↔
      satisfiesNever3Bool L x a b c k = true := by
  rw [domainAlt3, satisfiesNever_image_map_apply_iff, satisfiesNever3Bool_iff]

/-- `SatisfiesNever` on `domainTail4 L` via `satisfiesNever3Bool`. -/
theorem satisfiesNever_domainTail4_iff (L : List PermTuple3) (x a b c : Fin 3) (k : RankPos) :
    SatisfiesNever (domainTail4 L) (tail4Equiv x) (tail4Equiv a)
      (tail4Equiv b) (tail4Equiv c) k ↔
      satisfiesNever3Bool L x a b c k = true := by
  rw [domainTail4, satisfiesNever_image_map_apply_iff, satisfiesNever3Bool_iff]

/-- `IsRightObstruction` on `domainTail4 L` via `isRightObstruction3Bool`. -/
theorem isRightObstruction_domainTail4_iff {L : List PermTuple3} (hC : isCondorcet3Bool L = true)
    (a b c : Fin 3) :
    IsRightObstruction (domainTail4 L) (tail4Equiv a) (tail4Equiv b) (tail4Equiv c) ↔
      isRightObstruction3Bool L a b c = true := by
  rw [domainTail4, isRightObstruction_image_map_apply_iff, isRightObstruction3Bool_iff hC]

/-- Append bottom alternative `4` (`3 : Fin 4`) to a `PermTuple3` on `{1, 2, 3}`. -/
@[expose] def extendBottom3To4Top (t : PermTuple3) : PermTuple4 where
  a := t.a.castSucc
  b := t.b.castSucc
  c := t.c.castSucc
  d := 3
  distinct := by
    rcases t with ⟨a, b, c, ht⟩
    have hall : ∀ a b c : Fin 3, distinct3 a b c = true →
        distinct4 a.castSucc b.castSucc c.castSucc 3 = true := by decide
    exact hall a b c ht

/-- Append bottom alternative `1` (`0 : Fin 4`) to a `PermTuple3` on `{2, 3, 4}`. -/
@[expose] def extendBottom3To4One (t : PermTuple3) : PermTuple4 where
  a := ⟨t.a.1 + 1, by omega⟩
  b := ⟨t.b.1 + 1, by omega⟩
  c := ⟨t.c.1 + 1, by omega⟩
  d := 0
  distinct := by
    rcases t with ⟨a, b, c, ht⟩
    have hall : ∀ a b c : Fin 3, distinct3 a b c = true →
        distinct4 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩ 0 = true := by
      decide
    exact hall a b c ht

private theorem pos4_extendBottom3To4Top_cast (t : PermTuple3) (i : Fin 3) :
    pos4 (extendBottom3To4Top t) i.castSucc = (pos3 t i).castSucc := by
  rcases t with ⟨a, b, c, ht⟩
  have hall : ∀ a b c i : Fin 3, distinct3 a b c = true →
      (if i.castSucc = a.castSucc then (0 : Fin 4)
       else if i.castSucc = b.castSucc then 1
       else if i.castSucc = c.castSucc then 2 else 3) =
      (if i = a then (0 : Fin 3) else if i = b then 1 else 2).castSucc := by decide
  exact hall a b c i ht

private theorem pos4_extendBottom3To4Top_three (t : PermTuple3) :
    pos4 (extendBottom3To4Top t) 3 = 3 := by
  rcases t with ⟨a, b, c, ht⟩
  have hall : ∀ a b c : Fin 3, distinct3 a b c = true →
      (if (3 : Fin 4) = a.castSucc then (0 : Fin 4)
       else if (3 : Fin 4) = b.castSucc then 1
       else if (3 : Fin 4) = c.castSucc then 2 else 3) = 3 := by decide
  exact hall a b c ht

private theorem pos4_extendBottom3To4One_succ (t : PermTuple3) (i : Fin 3) :
    pos4 (extendBottom3To4One t) ⟨i.1 + 1, by omega⟩ = (pos3 t i).castSucc := by
  rcases t with ⟨a, b, c, ht⟩
  have hall : ∀ a b c i : Fin 3, distinct3 a b c = true →
      (if (⟨i.1 + 1, by omega⟩ : Fin 4) = ⟨a.1 + 1, by omega⟩ then (0 : Fin 4)
       else if (⟨i.1 + 1, by omega⟩ : Fin 4) = ⟨b.1 + 1, by omega⟩ then 1
       else if (⟨i.1 + 1, by omega⟩ : Fin 4) = ⟨c.1 + 1, by omega⟩ then 2 else 3) =
      (if i = a then (0 : Fin 3) else if i = b then 1 else 2).castSucc := by decide
  exact hall a b c i ht

private theorem pos4_extendBottom3To4One_zero (t : PermTuple3) :
    pos4 (extendBottom3To4One t) 0 = 3 := by
  rcases t with ⟨a, b, c, ht⟩
  have hall : ∀ a b c : Fin 3, distinct3 a b c = true →
      (if (0 : Fin 4) = ⟨a.1 + 1, by omega⟩ then (0 : Fin 4)
       else if (0 : Fin 4) = ⟨b.1 + 1, by omega⟩ then 1
       else if (0 : Fin 4) = ⟨c.1 + 1, by omega⟩ then 2 else 3) = 3 := by decide
  exact hall a b c ht

private theorem altEquivFin_altEraseTop (x : Alt 4) (hx : x ≠ alt 4 4) :
    altEquivFin 4 x =
      (altEquivFin 3 ((altEraseTopEquiv (by decide : 2 ≤ 4)).symm ⟨x, hx⟩)).castSucc := by
  apply Fin.ext
  simp only [Fin.val_castSucc, altEquivFin_apply_val, altEraseTopEquiv]
  rfl

private theorem altEquivFin_altEraseOne (x : Alt 4) (hx : x ≠ alt 4 1) :
    altEquivFin 4 x =
      ⟨(tail4Equiv.symm ((altEraseOneEquiv (by decide : 2 ≤ 4)).symm ⟨x, hx⟩)).1 + 1,
        by omega⟩ := by
  have hxI := Finset.mem_Icc.mp x.2
  have hne1 : x.1 ≠ 1 := fun h ↦ hx (Subtype.ext h)
  apply Fin.ext
  simp only [altEquivFin_apply_val]
  change x.1 - 1 = (x.1 - 2) + 1
  omega

private theorem extendBottom_altEraseTop_mkAlt3 (t : PermTuple3) :
    LinearOrdering.extendBottom (alt 4 4)
      ((mkAlt3 t).map (altEraseTopEquiv (by decide : 2 ≤ 4))) =
      mkAlt4 (extendBottom3To4Top t) := by
  ext x y
  by_cases hx : x = alt 4 4
  · rw [hx, mkAlt4_lt_iff]
    have h4 : altEquivFin 4 (alt 4 4) = 3 := rfl
    rw [h4, pos4_extendBottom3To4Top_three]
    refine iff_of_false (LinearOrdering.not_extendBottom_lt_self _ _ _) ?_
    exact not_lt.mpr (Fin.le_last _)
  · by_cases hy : y = alt 4 4
    · rw [hy, mkAlt4_lt_iff]
      have h4 : altEquivFin 4 (alt 4 4) = 3 := rfl
      rw [h4, pos4_extendBottom3To4Top_three]
      rw [altEquivFin_altEraseTop x hx, pos4_extendBottom3To4Top_cast]
      refine iff_of_true (LinearOrdering.extendBottom_lt_self _ hx) ?_
      exact (pos3 t _).isLt
    · rw [LinearOrdering.extendBottom_lt_of_ne _ hx hy, LinearOrdering.map_lt,
        mkAlt3, LinearOrdering.map_lt, mkOrder3_lt_iff, mkAlt4_lt_iff]
      rw [altEquivFin_altEraseTop x hx, altEquivFin_altEraseTop y hy,
        pos4_extendBottom3To4Top_cast, pos4_extendBottom3To4Top_cast]
      exact Fin.castSucc_lt_castSucc_iff.symm

private theorem extendBottom_altEraseOne_mkTail4 (t : PermTuple3) :
    LinearOrdering.extendBottom (alt 4 1)
      ((mkTail4 t).map (altEraseOneEquiv (by decide : 2 ≤ 4))) =
      mkAlt4 (extendBottom3To4One t) := by
  ext x y
  by_cases hx : x = alt 4 1
  · rw [hx, mkAlt4_lt_iff]
    have h1 : altEquivFin 4 (alt 4 1) = 0 := rfl
    rw [h1, pos4_extendBottom3To4One_zero]
    refine iff_of_false (LinearOrdering.not_extendBottom_lt_self _ _ _) ?_
    exact not_lt.mpr (Fin.le_last _)
  · by_cases hy : y = alt 4 1
    · rw [hy, mkAlt4_lt_iff]
      have h1 : altEquivFin 4 (alt 4 1) = 0 := rfl
      rw [h1, pos4_extendBottom3To4One_zero]
      rw [altEquivFin_altEraseOne x hx, pos4_extendBottom3To4One_succ]
      refine iff_of_true (LinearOrdering.extendBottom_lt_self _ hx) ?_
      exact (pos3 t _).isLt
    · rw [LinearOrdering.extendBottom_lt_of_ne _ hx hy, LinearOrdering.map_lt,
        mkTail4, LinearOrdering.map_lt, mkOrder3_lt_iff, mkAlt4_lt_iff]
      rw [altEquivFin_altEraseOne x hx, altEquivFin_altEraseOne y hy,
        pos4_extendBottom3To4One_succ, pos4_extendBottom3To4One_succ]
      exact Fin.castSucc_lt_castSucc_iff.symm

/-- Exact computable formula for `nlJoinNat` at `n = 4` on `domainAlt3 L₁` and `domainTail4 L₂`. -/
theorem nlJoinNat4_eq_domainAlt4 (L₁ L₂ : List PermTuple3) :
    nlJoinNat (by decide : 2 ≤ 4) (domainAlt3 L₁) (domainTail4 L₂) =
      domainAlt4 (L₁.map extendBottom3To4Top ++ L₂.map extendBottom3To4One) := by
  ext w
  rw [nlJoinNat_def, mem_nlJoin_iff, mem_domainAlt4_exists]
  simp only [Set.mem_image, domainAlt3, domainTail4, mem_domain3_exists,
    List.mem_append, List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro (⟨u, ⟨u₀, ⟨u₁, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩ |
        ⟨v, ⟨v₀, ⟨v₁, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
    · refine ⟨extendBottom3To4Top t, Or.inl ⟨t, ht, rfl⟩, ?_⟩
      exact (extendBottom_altEraseTop_mkAlt3 t).symm
    · refine ⟨extendBottom3To4One t, Or.inr ⟨t, ht, rfl⟩, ?_⟩
      exact (extendBottom_altEraseOne_mkTail4 t).symm
  · rintro ⟨t4, (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩
    · left
      refine ⟨(mkAlt3 t).map (altEraseTopEquiv (by decide : 2 ≤ 4)),
        ⟨mkAlt3 t, ⟨mkOrder3 t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩,
        extendBottom_altEraseTop_mkAlt3 t⟩
    · right
      refine ⟨(mkTail4 t).map (altEraseOneEquiv (by decide : 2 ≤ 4)),
        ⟨mkTail4 t, ⟨mkOrder3 t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩,
        extendBottom_altEraseOne_mkTail4 t⟩

end ConcreteJoin3To4

end Papers.arxiv_2412_09852

end

