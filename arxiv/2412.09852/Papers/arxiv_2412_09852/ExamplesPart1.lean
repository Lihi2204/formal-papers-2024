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

public import Papers.arxiv_2412_09852.SmallDomains

/-!
# Four-Alternative Domains from Never-Last Joins: Examples 1–4 and Figures 1–4

This module formalizes the first four four-alternative maximal Condorcet domains from Section 2
(`D_{4,4}`, `D_{4,5}`, `D_{4,6}`, `D_{4,7}`), their never-condition characterizations, their
`nlJoinNat` decompositions, their covering graphs (`Figures 1–4`), and the errata for `D_{4,7}`.

## Main declarations

- Example 1 (`D_{4,4}`, Single-peaked): `listD4_4`, `D4_4`, `D4_4_isMaximal`, `D4_4_isCopious`,
  `D4_4_isAmple`, `D4_4_hasMaximalWidth`, `D4_4_eq_blackSinglePeaked`, `D4_4_isBlackSinglePeaked`,
  `D4_4_unique_blackSinglePeaked`, `D4_4_eq_fourNever`, `D4_4_eq_nlJoin`, `D4_4_thm1_hypotheses`,
  `D4_4_via_thm1`, `edgesFig1`, `coveringGraph_D4_4_adj_iff`
- Example 2 (`D_{4,5}`, The Crab): `listD4_5`, `D4_5`, `D4_5_isMaximal`, `D4_5_isArrowSP`,
  `D4_5_isCopious`, `D4_5_not_hasMaximalWidth`, `D4_5_not_isBlackSinglePeaked`,
  `D4_5_eq_fourNever`, `D4_5_eq_nlJoin`, `edgesFig2`, `coveringGraph_D4_5_adj_iff`
- Example 3 (`D_{4,6}`, The Sun): `listD4_6`, `D4_6`, `D4_6_isMaximal`, `D4_6_isCopious`,
  `D4_6_not_hasMaximalWidth`, `D4_6_not_isBlackSinglePeaked`, `D4_6_eq_fourNever`,
  `D4_6_eq_nlJoin`, `edgesFig3`, `coveringGraph_D4_6_adj_iff`
- Example 4 (`D_{4,7}`, Half Crab half Sun): `listD4_7`, `D4_7`, `D4_7_isMaximal`,
  `D4_7_isCopious`, `D4_7_not_hasMaximalWidth`, `D4_7_not_isBlackSinglePeaked`,
  `D4_7_eq_fourNever`, `D4_7_not_literal_L342_1`..`4`, `D4_7_literal_L342_fails`,
  `D4_7_eq_nlJoin`, `D4_7_ne_literal_L375`, `D4_7_literal_L375_not_isCondorcet`, `edgesFig4`,
  `coveringGraph_D4_7_adj_iff`

## Source correspondence

Corresponds to Section 2 (`L175–L377`) of `NLjoins.tex`
(`arXiv:2412.09852v1`): Example 1 (`\label{ex:4-SP}`, `L175–L222`),
Example 2 (`\label{ex:4-strange}`, `L224–L274`), Example 3
(`\label{fig:4-ladder}`, `L276–L325`), and Example 4 (`\label{fig:b-ladder}`, `L327–L377`).

## Formalization Notes

Documents and refutes two discrepancies in Example 4 (`D_{4,7}`):
1. All four literal never-conditions printed at `L342` (`3N_{1,2,3}1`, `1N_{1,2,4}3`,
   `1N_{1,3,4}3`, `2N_{2,3,4}3`) fail on `D_{4,7}`; the true complete set is
   `{1N_{1,2,3}1, 2N_{1,2,4}3, 3N_{1,3,4}3, 3N_{2,3,4}3}`.
2. The literal `nl`-join at `L375` (`D_{3,1}(2,1,3) ◇ D_{3,1}(2,3,4)`) neither equals `D_{4,7}`
   (missing `3421`, including `4231`) nor is Condorcet; the true factor on `{2, 3, 4}` is
   `D_{3,3}(2,3,4)`.
(Also note prose symbol typos `D_{4,1}` at `L218` for `D_{4,4}` and `D_{4,2}` at `L240, L244` for
`D_{4,5}`.)
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section FactorHelpers

private theorem alt3_cov (y : Alt 3) :
    y = alt 3 1 ∨ y = alt 3 2 ∨ y = alt 3 3 := by
  rcases y with ⟨k, hk⟩
  rw [Finset.mem_Icc] at hk
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem icc24_cov (y : Finset.Icc 2 4) :
    y = ⟨2, by decide⟩ ∨ y = ⟨3, by decide⟩ ∨ y = ⟨4, by decide⟩ := by
  rcases y with ⟨k, hk⟩
  rw [Finset.mem_Icc] at hk
  have h : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem isCondorcet_joinInteriorNat_4 (D₁ : Set (LinearOrdering (Alt 3)))
    (D₂ : Set (LinearOrdering (Finset.Icc 2 4))) :
    IsCondorcet (joinInteriorNat (by decide : 2 ≤ 4) D₁ D₂) := by
  rw [isCondorcet_iff_forall_hasNeverCondition]
  intro a b c hab hac hbc
  have ha := Finset.mem_Icc.mp a.2
  have hb := Finset.mem_Icc.mp b.2
  have hc := Finset.mem_Icc.mp c.2
  have h1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have h2 : a.1 ≠ c.1 := fun h ↦ hac (Subtype.ext h)
  have h3 : b.1 ≠ c.1 := fun h ↦ hbc (Subtype.ext h)
  omega

private theorem not_isRightObstruction_domainAlt3_one {L : List PermTuple3}
    (hC : isCondorcet3Bool L = true)
    (hno : ∀ i j : Fin 3, i ≠ j → i ≠ 0 → j ≠ 0 →
      isRightObstruction3Bool L 0 i j = false) :
    ∀ i j : Alt 3, i ≠ j → i ≠ alt 3 1 → j ≠ alt 3 1 →
      ¬IsRightObstruction (domainAlt3 L) (alt 3 1) i j := by
  intro i j hij hi1 hj1 hobs
  have h0 : alt 3 1 = (altEquivFin 3).symm 0 := by decide
  rw [h0, ← (altEquivFin 3).symm_apply_apply i, ← (altEquivFin 3).symm_apply_apply j,
    isRightObstruction_domainAlt3_iff hC] at hobs
  have hi0 : altEquivFin 3 i ≠ 0 :=
    fun h ↦ hi1 (by rw [h0, ← h, (altEquivFin 3).symm_apply_apply])
  have hj0 : altEquivFin 3 j ≠ 0 :=
    fun h ↦ hj1 (by rw [h0, ← h, (altEquivFin 3).symm_apply_apply])
  have hij' : altEquivFin 3 i ≠ altEquivFin 3 j := (altEquivFin 3).injective.ne hij
  rw [hno _ _ hij' hi0 hj0] at hobs
  exact Bool.false_ne_true hobs

private theorem not_isRightObstruction_domainTail4_four {L : List PermTuple3}
    (hC : isCondorcet3Bool L = true)
    (hno : ∀ i j : Fin 3, i ≠ j → i ≠ 2 → j ≠ 2 →
      isRightObstruction3Bool L 2 i j = false) :
    ∀ i j : Finset.Icc 2 4, i ≠ j → i ≠ ⟨4, by decide⟩ → j ≠ ⟨4, by decide⟩ →
      ¬IsRightObstruction (domainTail4 L) ⟨4, by decide⟩ i j := by
  intro i j hij hi4 hj4 hobs
  have h4 : (⟨4, by decide⟩ : Finset.Icc 2 4) = tail4Equiv 2 := rfl
  rw [h4, ← tail4Equiv.apply_symm_apply i, ← tail4Equiv.apply_symm_apply j,
    isRightObstruction_domainTail4_iff hC] at hobs
  have hi2 : tail4Equiv.symm i ≠ 2 :=
    fun h ↦ hi4 (by rw [h4, ← h, tail4Equiv.apply_symm_apply])
  have hj2 : tail4Equiv.symm j ≠ 2 :=
    fun h ↦ hj4 (by rw [h4, ← h, tail4Equiv.apply_symm_apply])
  have hij' : tail4Equiv.symm i ≠ tail4Equiv.symm j := tail4Equiv.symm.injective.ne hij
  rw [hno _ _ hij' hi2 hj2] at hobs
  exact Bool.false_ne_true hobs

private theorem not_satisfiesNever_domainAlt3_one_third {L : List PermTuple3}
    (hnn : ∀ i j : Fin 3, i ≠ j → i ≠ 0 → j ≠ 0 →
      satisfiesNever3Bool L 0 0 i j .third = false) :
    ∀ i j : Alt 3, i ≠ j → i ≠ alt 3 1 → j ≠ alt 3 1 →
      ¬SatisfiesNever (domainAlt3 L) (alt 3 1) (alt 3 1) i j .third := by
  intro i j hij hi1 hj1 hsat
  have h0 : alt 3 1 = (altEquivFin 3).symm 0 := by decide
  rw [h0, ← (altEquivFin 3).symm_apply_apply i, ← (altEquivFin 3).symm_apply_apply j,
    satisfiesNever_domainAlt3_iff] at hsat
  have hi0 : altEquivFin 3 i ≠ 0 :=
    fun h ↦ hi1 (by rw [h0, ← h, (altEquivFin 3).symm_apply_apply])
  have hj0 : altEquivFin 3 j ≠ 0 :=
    fun h ↦ hj1 (by rw [h0, ← h, (altEquivFin 3).symm_apply_apply])
  have hij' : altEquivFin 3 i ≠ altEquivFin 3 j := (altEquivFin 3).injective.ne hij
  rw [hnn _ _ hij' hi0 hj0] at hsat
  exact Bool.false_ne_true hsat

private theorem not_satisfiesNever_domainTail4_four_third {L : List PermTuple3}
    (hnn : ∀ i j : Fin 3, i ≠ j → i ≠ 2 → j ≠ 2 →
      satisfiesNever3Bool L 2 2 i j .third = false) :
    ∀ i j : Finset.Icc 2 4, i ≠ j → i ≠ ⟨4, by decide⟩ → j ≠ ⟨4, by decide⟩ →
      ¬SatisfiesNever (domainTail4 L) ⟨4, by decide⟩ ⟨4, by decide⟩ i j .third := by
  intro i j hij hi4 hj4 hsat
  have h4 : (⟨4, by decide⟩ : Finset.Icc 2 4) = tail4Equiv 2 := rfl
  rw [h4, ← tail4Equiv.apply_symm_apply i, ← tail4Equiv.apply_symm_apply j,
    satisfiesNever_domainTail4_iff] at hsat
  have hi2 : tail4Equiv.symm i ≠ 2 :=
    fun h ↦ hi4 (by rw [h4, ← h, tail4Equiv.apply_symm_apply])
  have hj2 : tail4Equiv.symm j ≠ 2 :=
    fun h ↦ hj4 (by rw [h4, ← h, tail4Equiv.apply_symm_apply])
  have hij' : tail4Equiv.symm i ≠ tail4Equiv.symm j := tail4Equiv.symm.injective.ne hij
  rw [hnn _ _ hij' hi2 hj2] at hsat
  exact Bool.false_ne_true hsat

private theorem not_mem_of_any_beqTuple4_eq_false {L : List PermTuple4} {t : PermTuple4}
    (h : L.any (beqTuple4 · t) = false) : t ∉ L := by
  intro ht
  have htrue : L.any (beqTuple4 · t) = true :=
    List.any_eq_true.mpr ⟨t, ht, (beqTuple4_eq_true_iff t t).mpr rfl⟩
  exact Bool.false_ne_true (h.symm.trans htrue)

private theorem domainTail4_list33_eq_triple33 :
    domainTail4 list33 =
      triple33 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩ := by
  rw [triple33_def]
  exact domainTail4_eq_neverTripleDomain_of_bool list33 1 0 1 2 .third (by decide)

private def list33_324 : List PermTuple3 :=
  [⟨0, 1, 2, by decide⟩, ⟨1, 0, 2, by decide⟩, ⟨0, 2, 1, by decide⟩, ⟨2, 0, 1, by decide⟩]

private theorem domainTail4_324_eq_triple33 :
    domainTail4 list33_324 =
      triple33 (⟨3, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨4, by decide⟩ := by
  rw [triple33_def]
  exact domainTail4_eq_neverTripleDomain_of_bool list33_324 0 1 0 2 .third (by decide)

private def list31_213 : List PermTuple3 :=
  [⟨2, 0, 1, by decide⟩, ⟨2, 1, 0, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨1, 0, 2, by decide⟩]

private theorem domainAlt3_213_eq_triple31 :
    domainAlt3 list31_213 = triple31 (alt 3 2) (alt 3 1) (alt 3 3) := by
  rw [triple31_def]
  exact domainAlt3_eq_neverTripleDomain_of_bool list31_213 0 1 0 2 .first (by decide)

private def list31_243 : List PermTuple3 :=
  [⟨1, 2, 0, by decide⟩, ⟨1, 0, 2, by decide⟩, ⟨0, 1, 2, by decide⟩, ⟨0, 2, 1, by decide⟩]

private theorem domainTail4_243_eq_triple31 :
    domainTail4 list31_243 =
      triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨4, by decide⟩ ⟨3, by decide⟩ := by
  rw [triple31_def]
  exact domainTail4_eq_neverTripleDomain_of_bool list31_243 2 0 2 1 .first (by decide)

private theorem domainTail4_list31_eq_triple31 :
    domainTail4 list31 =
      triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩ := by
  rw [triple31_def]
  exact domainTail4_eq_neverTripleDomain_of_bool list31 1 0 1 2 .first (by decide)

end FactorHelpers

section Example1SinglePeaked

/-- List of 8 permutation tuples on `Fin 4` defining the single-peaked domain `D_{4,4}`:
`[1234, 2134, 2314, 3214, 2341, 3241, 3421, 4321]`. -/
@[expose] def listD4_4 : List PermTuple4 :=
  [⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩,
   ⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩,
   ⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩,
   ⟨2, 3, 1, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩]

/-- The single-peaked four-alternative maximal Condorcet domain `D_{4,4}`. -/
def D4_4 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_4

/-- Definitional characterization of `D4_4`. -/
theorem D4_4_def : D4_4 = domainAlt4 listD4_4 := by
  unfold D4_4; rfl

/-- Membership characterization for `D4_4`. -/
@[simp]
theorem mem_D4_4_iff (t : PermTuple4) : mkAlt4 t ∈ D4_4 ↔ t ∈ listD4_4 :=
  mem_domainAlt4_iff listD4_4 t

/-- `D_{4,4}` is a maximal Condorcet domain. -/
theorem D4_4_isMaximal : IsMaximal D4_4 := by
  rw [D4_4_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,4}` is copious. -/
theorem D4_4_isCopious : IsCopious D4_4 := by
  rw [D4_4_def, isCopious_domainAlt4_iff]
  decide

/-- `D_{4,4}` is ample. -/
theorem D4_4_isAmple : IsAmple D4_4 := by
  rw [D4_4_def, isAmple_domainAlt4_iff]
  decide

/-- `D_{4,4}` has maximal width. -/
theorem D4_4_hasMaximalWidth : HasMaximalWidth D4_4 := by
  rw [D4_4_def, ← hasMaximalWidth_domainAlt4_iff']
  decide

/-- `D_{4,4}` is defined by the four never-conditions `2N_{1,2,3}3`, `2N_{1,2,4}3`,
`3N_{1,3,4}3`, and `3N_{2,3,4}3`. -/
theorem D4_4_eq_fourNever :
    D4_4 =
      neverDomainAlt4 (1, 0, 1, 2, .third) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
      neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (2, 1, 2, 3, .third) := by
  rw [D4_4_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_4
    (1, 0, 1, 2, .third) (1, 0, 1, 3, .third)
    (2, 0, 2, 3, .third) (2, 1, 2, 3, .third) (by decide)

/-- `D_{4,4}` equals the Black single-peaked domain on `{1, 2, 3, 4}` with respect to the
natural linear spectrum `1 ◁ 2 ◁ 3 ◁ 4`. -/
theorem D4_4_eq_blackSinglePeaked :
    D4_4 = blackSinglePeaked (LinearOrdering.ofEquiv (altEquivFin 4).symm) := by
  refine eq_blackSinglePeaked_of_isMaximal_of_subset D4_4_isMaximal fun w hw ↦ ?_
  rw [D4_4_def, mem_domainAlt4_exists] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  rw [mem_blackSinglePeaked]
  intro a b c hab hbc hat
  rw [LinearOrdering.ofEquiv_lt, Equiv.symm_symm] at hab hbc
  have hsp : ∀ t ∈ listD4_4, ∀ i j k : Fin 4, i < j → j < k →
      atRank4Bool t j i j k .third = false := by decide
  rw [← (altEquivFin 4).symm_apply_apply a, ← (altEquivFin 4).symm_apply_apply b,
    ← (altEquivFin 4).symm_apply_apply c, atTripleRank_mkAlt4_iff] at hat
  exact Bool.false_ne_true ((hsp t ht _ _ _ hab hbc).symm.trans hat)

/-- `D_{4,4}` is a Black single-peaked domain. -/
theorem D4_4_isBlackSinglePeaked : IsBlackSinglePeaked D4_4 :=
  (isBlackSinglePeaked_def D4_4).mpr ⟨_, D4_4_eq_blackSinglePeaked.le⟩

/-- `D_{4,4}` is the unique maximal Condorcet domain contained in the Black single-peaked domain
for `1 ◁ 2 ◁ 3 ◁ 4`. -/
theorem D4_4_unique_blackSinglePeaked :
    ∀ D' : Set (LinearOrdering (Alt 4)),
      IsMaximal D' → D' ⊆ blackSinglePeaked (LinearOrdering.ofEquiv (altEquivFin 4).symm) →
      D' = D4_4 :=
  fun _ hmax hsub ↦
    (eq_blackSinglePeaked_of_isMaximal_of_subset hmax hsub).trans D4_4_eq_blackSinglePeaked.symm

/-- `D_{4,4}` decomposes as the never-last join `D_{3,3}(1, 2, 3) ◇ D_{3,3}(2, 3, 4)`. -/
theorem D4_4_eq_nlJoin :
    D4_4 =
      nlJoinNat (by decide : 2 ≤ 4) (triple33 (alt 3 1) (alt 3 2) (alt 3 3))
        (triple33 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩) := by
  rw [D4_4_def, ← domainAlt3_list33_eq_triple33, ← domainTail4_list33_eq_triple33,
    nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- All hypotheses of the repaired never-last composition sufficiency theorem (Condorcetness,
ampleness, maximality, and copiousness on `n = 4`) hold jointly for the factors `D_{3,3}(1, 2, 3)`
and `D_{3,3}(2, 3, 4)` of `D_{4,4}`. -/
theorem D4_4_thm1_hypotheses :
    let D₁ := triple33 (alt 3 1) (alt 3 2) (alt 3 3)
    let D₂ : Set (LinearOrdering (Finset.Icc 2 4)) :=
      triple33 ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩
    IsCondorcet D₁ ∧ IsCondorcet D₂ ∧
    IsMaximal D₁ ∧ IsMaximal D₂ ∧
    IsAmple D₁ ∧ IsAmple D₂ ∧
    IsCopious D₁ ∧ IsCopious D₂ ∧
    IsCondorcet (joinInteriorNat (by decide : 2 ≤ 4) D₁ D₂) ∧
    (∀ i j : Alt 3, i ≠ j → i ≠ alt 3 1 → j ≠ alt 3 1 →
      ¬IsRightObstruction D₁ (alt 3 1) i j) ∧
    (∀ i j : Finset.Icc 2 4, i ≠ j → i ≠ ⟨4, by decide⟩ → j ≠ ⟨4, by decide⟩ →
      ¬IsRightObstruction D₂ ⟨4, by decide⟩ i j) ∧
    (∀ i j : Alt 3, i ≠ j → i ≠ alt 3 1 → j ≠ alt 3 1 →
      ¬SatisfiesNever D₁ (alt 3 1) (alt 3 1) i j .third) ∧
    (∀ i j : Finset.Icc 2 4, i ≠ j → i ≠ ⟨4, by decide⟩ → j ≠ ⟨4, by decide⟩ →
      ¬SatisfiesNever D₂ ⟨4, by decide⟩ ⟨4, by decide⟩ i j .third) := by
  dsimp only
  refine ⟨isMaximal_triple33_alt3.isCondorcet, isCondorcet_triple33 icc24_cov,
    isMaximal_triple33_alt3, isMaximal_triple33 (by decide) (by decide) (by decide) icc24_cov,
    isAmple_triple33 (by decide) (by decide) (by decide) alt3_cov,
    isAmple_triple33 (by decide) (by decide) (by decide) icc24_cov,
    isCopious_triple33 (by decide) (by decide) (by decide) alt3_cov,
    isCopious_triple33 (by decide) (by decide) (by decide) icc24_cov,
    isCondorcet_joinInteriorNat_4 _ _, ?_, ?_, ?_, ?_⟩
  · rw [← domainAlt3_list33_eq_triple33]
    exact not_isRightObstruction_domainAlt3_one (by decide) (by decide)
  · rw [← domainTail4_list33_eq_triple33]
    exact not_isRightObstruction_domainTail4_four (by decide) (by decide)
  · rw [← domainAlt3_list33_eq_triple33]
    exact not_satisfiesNever_domainAlt3_one_third (by decide)
  · rw [← domainTail4_list33_eq_triple33]
    exact not_satisfiesNever_domainTail4_four_third (by decide)

/-- Instantiation of the repaired never-last composition theorems on the factors of `D_{4,4}`,
yielding Condorcetness, ampleness, maximality, and copiousness directly from `nlJoinNat`. -/
theorem D4_4_via_thm1 :
    IsCondorcet D4_4 ∧ IsAmple D4_4 ∧ IsMaximal D4_4 ∧ IsCopious D4_4 := by
  obtain ⟨_, _, hM₁, hM₂, hA₁, hA₂, hCop₁, hCop₂, hE, hno₁, hno₂, hnn₁, hnn₂⟩ :=
    D4_4_thm1_hypotheses
  have hC : IsCondorcet D4_4 := by
    rw [D4_4_eq_nlJoin]
    exact nlJoinNat_isCondorcet (by decide : 2 ≤ 4) hE hno₁ hno₂ hnn₁ hnn₂
  refine ⟨hC, ?_, ?_, ?_⟩
  · rw [D4_4_eq_nlJoin]
    exact nlJoinNat_isAmple (by decide : 3 ≤ 4) hA₁ hA₂
  · rw [D4_4_eq_nlJoin]
    exact nlJoinNat_isMaximal (by decide : 2 ≤ 4) hM₁ hM₂ hA₁ hA₂ (D4_4_eq_nlJoin ▸ hC)
  · rw [D4_4_eq_nlJoin]
    exact nlJoinNat_isCopious (by decide : 4 ≤ 4) hCop₁ hCop₂ (D4_4_eq_nlJoin ▸ hC)

/-- Undirected edge list (8 edges) of the covering graph of `D_{4,4}`. -/
@[expose] def edgesFig1 : List (PermTuple4 × PermTuple4) :=
  [(⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩),
   (⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
   (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
   (⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
   (⟨2, 1, 3, 0, by decide⟩, ⟨2, 3, 1, 0, by decide⟩),
   (⟨2, 3, 1, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩)]

/-- Exact edge characterization of the covering graph of `D_{4,4}`. -/
theorem coveringGraph_D4_4_adj_iff (u v : D4_4) :
    (coveringGraph D4_4).Adj u v ↔
      ∃ p ∈ edgesFig1, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) :=
  coveringGraph_domainAlt4_exact_edges_of_bool' listD4_4 edgesFig1 (by decide) u v

end Example1SinglePeaked

section Example2TheCrab

/-- List of 8 permutation tuples on `Fin 4` defining `D_{4,5}` ("The Crab"):
`[1234, 2134, 2314, 3214, 2341, 3241, 2431, 4231]`. -/
@[expose] def listD4_5 : List PermTuple4 :=
  [⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩,
   ⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩,
   ⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩,
   ⟨1, 3, 2, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩]

/-- The four-alternative maximal Condorcet domain `D_{4,5}` ("The Crab"). -/
def D4_5 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_5

/-- Definitional characterization of `D4_5`. -/
theorem D4_5_def : D4_5 = domainAlt4 listD4_5 := by
  unfold D4_5; rfl

/-- Membership characterization for `D4_5`. -/
@[simp]
theorem mem_D4_5_iff (t : PermTuple4) : mkAlt4 t ∈ D4_5 ↔ t ∈ listD4_5 :=
  mem_domainAlt4_iff listD4_5 t

/-- `D_{4,5}` is a maximal Condorcet domain. -/
theorem D4_5_isMaximal : IsMaximal D4_5 := by
  rw [D4_5_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,5}` is Arrow single-peaked. -/
theorem D4_5_isArrowSP : IsArrowSinglePeaked D4_5 := by
  rw [D4_5_def, isArrowSP_domainAlt4_iff]
  decide

/-- `D_{4,5}` is copious. -/
theorem D4_5_isCopious : IsCopious D4_5 := by
  rw [D4_5_def, isCopious_domainAlt4_iff]
  decide

/-- `D_{4,5}` does not have maximal width (it contains no pair of reversed linear orders). -/
theorem D4_5_not_hasMaximalWidth : ¬HasMaximalWidth D4_5 := by
  rw [D4_5_def, ← hasMaximalWidth_domainAlt4_iff']
  decide

/-- `D_{4,5}` is not Black single-peaked. -/
theorem D4_5_not_isBlackSinglePeaked : ¬IsBlackSinglePeaked D4_5 :=
  not_isBlackSinglePeaked_of_isMaximal_of_not_hasMaximalWidth
    D4_5_isMaximal D4_5_not_hasMaximalWidth

/-- `D_{4,5}` is defined by the four never-conditions `2N_{1,2,3}3`, `2N_{1,2,4}3`,
`3N_{1,3,4}3`, and `2N_{2,3,4}3`. -/
theorem D4_5_eq_fourNever :
    D4_5 =
      neverDomainAlt4 (1, 0, 1, 2, .third) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
      neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (1, 1, 2, 3, .third) := by
  rw [D4_5_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_5
    (1, 0, 1, 2, .third) (1, 0, 1, 3, .third)
    (2, 0, 2, 3, .third) (1, 1, 2, 3, .third) (by decide)

/-- `D_{4,5}` decomposes as the never-last join `D_{3,3}(1, 2, 3) ◇ D_{3,3}(3, 2, 4)`. -/
theorem D4_5_eq_nlJoin :
    D4_5 =
      nlJoinNat (by decide : 2 ≤ 4) (triple33 (alt 3 1) (alt 3 2) (alt 3 3))
        (triple33 (⟨3, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨4, by decide⟩) := by
  rw [D4_5_def, ← domainAlt3_list33_eq_triple33, ← domainTail4_324_eq_triple33,
    nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- Undirected edge list (8 edges) of the covering graph of `D_{4,5}`. -/
@[expose] def edgesFig2 : List (PermTuple4 × PermTuple4) :=
  [(⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩),
   (⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
   (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
   (⟨3, 1, 2, 0, by decide⟩, ⟨1, 3, 2, 0, by decide⟩),
   (⟨1, 3, 2, 0, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
   (⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩)]

/-- Exact edge characterization of the covering graph of `D_{4,5}`. -/
theorem coveringGraph_D4_5_adj_iff (u v : D4_5) :
    (coveringGraph D4_5).Adj u v ↔
      ∃ p ∈ edgesFig2, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) :=
  coveringGraph_domainAlt4_exact_edges_of_bool' listD4_5 edgesFig2 (by decide) u v

end Example2TheCrab

section Example3TheSun

/-- List of 8 permutation tuples on `Fin 4` defining `D_{4,6}` ("The Sun"):
`[3124, 3214, 2314, 2134, 3421, 3241, 2341, 2431]`. -/
@[expose] def listD4_6 : List PermTuple4 :=
  [⟨2, 0, 1, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩,
   ⟨1, 2, 0, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩,
   ⟨2, 3, 1, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩,
   ⟨1, 2, 3, 0, by decide⟩, ⟨1, 3, 2, 0, by decide⟩]

/-- The four-alternative maximal Condorcet domain `D_{4,6}` ("The Sun"). -/
def D4_6 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_6

/-- Definitional characterization of `D4_6`. -/
theorem D4_6_def : D4_6 = domainAlt4 listD4_6 := by
  unfold D4_6; rfl

/-- Membership characterization for `D4_6`. -/
@[simp]
theorem mem_D4_6_iff (t : PermTuple4) : mkAlt4 t ∈ D4_6 ↔ t ∈ listD4_6 :=
  mem_domainAlt4_iff listD4_6 t

/-- `D_{4,6}` is a maximal Condorcet domain. -/
theorem D4_6_isMaximal : IsMaximal D4_6 := by
  rw [D4_6_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,6}` is copious. -/
theorem D4_6_isCopious : IsCopious D4_6 := by
  rw [D4_6_def, isCopious_domainAlt4_iff]
  decide

/-- `D_{4,6}` does not have maximal width. -/
theorem D4_6_not_hasMaximalWidth : ¬HasMaximalWidth D4_6 := by
  rw [D4_6_def, ← hasMaximalWidth_domainAlt4_iff']
  decide

/-- `D_{4,6}` is not Black single-peaked. -/
theorem D4_6_not_isBlackSinglePeaked : ¬IsBlackSinglePeaked D4_6 :=
  not_isBlackSinglePeaked_of_isMaximal_of_not_hasMaximalWidth
    D4_6_isMaximal D4_6_not_hasMaximalWidth

/-- `D_{4,6}` is defined by the four never-conditions `1N_{1,2,3}1`, `2N_{1,2,4}3`,
`3N_{1,3,4}3`, and `4N_{2,3,4}1`. -/
theorem D4_6_eq_fourNever :
    D4_6 =
      neverDomainAlt4 (0, 0, 1, 2, .first) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
      neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (3, 1, 2, 3, .first) := by
  rw [D4_6_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_6
    (0, 0, 1, 2, .first) (1, 0, 1, 3, .third)
    (2, 0, 2, 3, .third) (3, 1, 2, 3, .first) (by decide)

/-- `D_{4,6}` decomposes as the never-last join `D_{3,1}(2, 1, 3) ◇ D_{3,1}(2, 4, 3)`. -/
theorem D4_6_eq_nlJoin :
    D4_6 =
      nlJoinNat (by decide : 2 ≤ 4) (triple31 (alt 3 2) (alt 3 1) (alt 3 3))
        (triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨4, by decide⟩ ⟨3, by decide⟩) := by
  rw [D4_6_def, ← domainAlt3_213_eq_triple31, ← domainTail4_243_eq_triple31,
    nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- Undirected edge list (8 edges) of the covering graph of `D_{4,6}`. -/
@[expose] def edgesFig3 : List (PermTuple4 × PermTuple4) :=
  [(⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
   (⟨1, 2, 3, 0, by decide⟩, ⟨1, 3, 2, 0, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
   (⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
   (⟨2, 0, 1, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
   (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
   (⟨2, 1, 3, 0, by decide⟩, ⟨2, 3, 1, 0, by decide⟩)]

/-- Exact edge characterization of the covering graph of `D_{4,6}`. -/
theorem coveringGraph_D4_6_adj_iff (u v : D4_6) :
    (coveringGraph D4_6).Adj u v ↔
      ∃ p ∈ edgesFig3, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) :=
  coveringGraph_domainAlt4_exact_edges_of_bool' listD4_6 edgesFig3 (by decide) u v

end Example3TheSun

section Example4HalfCrabHalfSun

/-- List of 8 permutation tuples on `Fin 4` defining `D_{4,7}` ("Half Crab half Sun"):
`[3124, 3214, 2314, 2134, 4321, 3421, 3241, 2341]`. -/
@[expose] def listD4_7 : List PermTuple4 :=
  [⟨2, 0, 1, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩,
   ⟨1, 2, 0, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩,
   ⟨3, 2, 1, 0, by decide⟩, ⟨2, 3, 1, 0, by decide⟩,
   ⟨2, 1, 3, 0, by decide⟩, ⟨1, 2, 3, 0, by decide⟩]

/-- The four-alternative maximal Condorcet domain `D_{4,7}` ("Half Crab half Sun"). -/
def D4_7 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_7

/-- Definitional characterization of `D4_7`. -/
theorem D4_7_def : D4_7 = domainAlt4 listD4_7 := by
  unfold D4_7; rfl

/-- Membership characterization for `D4_7`. -/
@[simp]
theorem mem_D4_7_iff (t : PermTuple4) : mkAlt4 t ∈ D4_7 ↔ t ∈ listD4_7 :=
  mem_domainAlt4_iff listD4_7 t

/-- `D_{4,7}` is a maximal Condorcet domain. -/
theorem D4_7_isMaximal : IsMaximal D4_7 := by
  rw [D4_7_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,7}` is copious. -/
theorem D4_7_isCopious : IsCopious D4_7 := by
  rw [D4_7_def, isCopious_domainAlt4_iff]
  decide

/-- `D_{4,7}` does not have maximal width. -/
theorem D4_7_not_hasMaximalWidth : ¬HasMaximalWidth D4_7 := by
  rw [D4_7_def, ← hasMaximalWidth_domainAlt4_iff']
  decide

/-- `D_{4,7}` is not Black single-peaked. -/
theorem D4_7_not_isBlackSinglePeaked : ¬IsBlackSinglePeaked D4_7 :=
  not_isBlackSinglePeaked_of_isMaximal_of_not_hasMaximalWidth
    D4_7_isMaximal D4_7_not_hasMaximalWidth

/-- Repaired never-condition characterization of `D_{4,7}`: `1N_{1,2,3}1`, `2N_{1,2,4}3`,
`3N_{1,3,4}3`, and `3N_{2,3,4}3`. -/
theorem D4_7_eq_fourNever :
    D4_7 =
      neverDomainAlt4 (0, 0, 1, 2, .first) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
      neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (2, 1, 2, 3, .third) := by
  rw [D4_7_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_7
    (0, 0, 1, 2, .first) (1, 0, 1, 3, .third)
    (2, 0, 2, 3, .third) (2, 1, 2, 3, .third) (by decide)

/-- Counterexample (`3124 ∈ D_{4,7}`) refuting the never-condition `3N_{1,2,3}1` on `D_{4,7}`. -/
theorem D4_7_not_literal_L342_1 :
    ¬SatisfiesNever D4_7 (alt 4 3) (alt 4 1) (alt 4 2) (alt 4 3) .first := by
  intro h
  have hmem : mkAlt4 ⟨2, 0, 1, 3, by decide⟩ ∈ D4_7 := by
    rw [D4_7_def, mem_domainAlt4_iff]; simp [listD4_7]
  have hat : AtTripleRank (mkAlt4 ⟨2, 0, 1, 3, by decide⟩)
      (alt 4 3) (alt 4 1) (alt 4 2) (alt 4 3) .first := by
    have h1 : alt 4 1 = (altEquivFin 4).symm 0 := by decide
    have h2 : alt 4 2 = (altEquivFin 4).symm 1 := by decide
    have h3 : alt 4 3 = (altEquivFin 4).symm 2 := by decide
    rw [h1, h2, h3, atTripleRank_mkAlt4_iff]
    decide
  exact (satisfiesNever_def _ _ _ _ _ _).mp h _ hmem hat

/-- Counterexample (`4321 ∈ D_{4,7}`) refuting the never-condition `1N_{1,2,4}3` on `D_{4,7}`. -/
theorem D4_7_not_literal_L342_2 :
    ¬SatisfiesNever D4_7 (alt 4 1) (alt 4 1) (alt 4 2) (alt 4 4) .third := by
  intro h
  have hmem : mkAlt4 ⟨3, 2, 1, 0, by decide⟩ ∈ D4_7 := by
    rw [D4_7_def, mem_domainAlt4_iff]; simp [listD4_7]
  have hat : AtTripleRank (mkAlt4 ⟨3, 2, 1, 0, by decide⟩)
      (alt 4 1) (alt 4 1) (alt 4 2) (alt 4 4) .third := by
    have h1 : alt 4 1 = (altEquivFin 4).symm 0 := by decide
    have h2 : alt 4 2 = (altEquivFin 4).symm 1 := by decide
    have h4 : alt 4 4 = (altEquivFin 4).symm 3 := by decide
    rw [h1, h2, h4, atTripleRank_mkAlt4_iff]
    decide
  exact (satisfiesNever_def _ _ _ _ _ _).mp h _ hmem hat

/-- Counterexample (`4321 ∈ D_{4,7}`) refuting the never-condition `1N_{1,3,4}3` on `D_{4,7}`. -/
theorem D4_7_not_literal_L342_3 :
    ¬SatisfiesNever D4_7 (alt 4 1) (alt 4 1) (alt 4 3) (alt 4 4) .third := by
  intro h
  have hmem : mkAlt4 ⟨3, 2, 1, 0, by decide⟩ ∈ D4_7 := by
    rw [D4_7_def, mem_domainAlt4_iff]; simp [listD4_7]
  have hat : AtTripleRank (mkAlt4 ⟨3, 2, 1, 0, by decide⟩)
      (alt 4 1) (alt 4 1) (alt 4 3) (alt 4 4) .third := by
    have h1 : alt 4 1 = (altEquivFin 4).symm 0 := by decide
    have h3 : alt 4 3 = (altEquivFin 4).symm 2 := by decide
    have h4 : alt 4 4 = (altEquivFin 4).symm 3 := by decide
    rw [h1, h3, h4, atTripleRank_mkAlt4_iff]
    decide
  exact (satisfiesNever_def _ _ _ _ _ _).mp h _ hmem hat

/-- Counterexample (`4321 ∈ D_{4,7}`) refuting the never-condition `2N_{2,3,4}3` on `D_{4,7}`. -/
theorem D4_7_not_literal_L342_4 :
    ¬SatisfiesNever D4_7 (alt 4 2) (alt 4 2) (alt 4 3) (alt 4 4) .third := by
  intro h
  have hmem : mkAlt4 ⟨3, 2, 1, 0, by decide⟩ ∈ D4_7 := by
    rw [D4_7_def, mem_domainAlt4_iff]; simp [listD4_7]
  have hat : AtTripleRank (mkAlt4 ⟨3, 2, 1, 0, by decide⟩)
      (alt 4 2) (alt 4 2) (alt 4 3) (alt 4 4) .third := by
    have h2 : alt 4 2 = (altEquivFin 4).symm 1 := by decide
    have h3 : alt 4 3 = (altEquivFin 4).symm 2 := by decide
    have h4 : alt 4 4 = (altEquivFin 4).symm 3 := by decide
    rw [h2, h3, h4, atTripleRank_mkAlt4_iff]
    decide
  exact (satisfiesNever_def _ _ _ _ _ _).mp h _ hmem hat

/-- All four swapped never-conditions (`3N_{1,2,3}1`, `1N_{1,2,4}3`, `1N_{1,3,4}3`,
`2N_{2,3,4}3`) fail on `D_{4,7}`. -/
theorem D4_7_literal_L342_fails :
    ¬SatisfiesNever D4_7 (alt 4 3) (alt 4 1) (alt 4 2) (alt 4 3) .first ∧
    ¬SatisfiesNever D4_7 (alt 4 1) (alt 4 1) (alt 4 2) (alt 4 4) .third ∧
    ¬SatisfiesNever D4_7 (alt 4 1) (alt 4 1) (alt 4 3) (alt 4 4) .third ∧
    ¬SatisfiesNever D4_7 (alt 4 2) (alt 4 2) (alt 4 3) (alt 4 4) .third :=
  ⟨D4_7_not_literal_L342_1, D4_7_not_literal_L342_2,
   D4_7_not_literal_L342_3, D4_7_not_literal_L342_4⟩

/-- Repaired never-last join decomposition `D_{4,7} = D_{3,1}(2, 1, 3) ◇ D_{3,3}(2, 3, 4)`. -/
theorem D4_7_eq_nlJoin :
    D4_7 =
      nlJoinNat (by decide : 2 ≤ 4) (triple31 (alt 3 2) (alt 3 1) (alt 3 3))
        (triple33 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩) := by
  rw [D4_7_def, ← domainAlt3_213_eq_triple31, ← domainTail4_list33_eq_triple33,
    nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- `D_{4,7}` is distinct from `D_{3,1}(2, 1, 3) ◇ D_{3,1}(2, 3, 4)` (for instance, `3421`
belongs to `D_{4,7}` but not to that join). -/
theorem D4_7_ne_literal_L375 :
    D4_7 ≠
      nlJoinNat (by decide : 2 ≤ 4) (triple31 (alt 3 2) (alt 3 1) (alt 3 3))
        (triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩) := by
  intro heq
  have hmem : mkAlt4 ⟨2, 3, 1, 0, by decide⟩ ∈ D4_7 := by
    rw [D4_7_def, mem_domainAlt4_iff]; simp [listD4_7]
  rw [heq, ← domainAlt3_213_eq_triple31, ← domainTail4_list31_eq_triple31,
    nlJoinNat4_eq_domainAlt4, mem_domainAlt4_iff] at hmem
  exact not_mem_of_any_beqTuple4_eq_false (by decide) hmem

/-- The join `D_{3,1}(2, 1, 3) ◇ D_{3,1}(2, 3, 4)` is not even a Condorcet domain. -/
theorem D4_7_literal_L375_not_isCondorcet :
    ¬IsCondorcet
      (nlJoinNat (by decide : 2 ≤ 4) (triple31 (alt 3 2) (alt 3 1) (alt 3 3))
        (triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩)) := by
  rw [← domainAlt3_213_eq_triple31, ← domainTail4_list31_eq_triple31,
    nlJoinNat4_eq_domainAlt4, isCondorcet_domainAlt4_iff]
  decide

/-- Undirected edge list (8 edges) of the covering graph of `D_{4,7}`. -/
@[expose] def edgesFig4 : List (PermTuple4 × PermTuple4) :=
  [(⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
   (⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
   (⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
   (⟨2, 0, 1, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
   (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
   (⟨2, 1, 3, 0, by decide⟩, ⟨2, 3, 1, 0, by decide⟩),
   (⟨2, 3, 1, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩)]

/-- Exact edge characterization of the covering graph of `D_{4,7}`. -/
theorem coveringGraph_D4_7_adj_iff (u v : D4_7) :
    (coveringGraph D4_7).Adj u v ↔
      ∃ p ∈ edgesFig4, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) :=
  coveringGraph_domainAlt4_exact_edges_of_bool' listD4_7 edgesFig4 (by decide) u v

end Example4HalfCrabHalfSun

end Papers.arxiv_2412_09852

end
