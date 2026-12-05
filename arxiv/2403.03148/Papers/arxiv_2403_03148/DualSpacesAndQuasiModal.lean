module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v1), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.CanonicalExtension.Distrib
public import Papers.arxiv_2403_03148.PolyCorrespondence
public import Papers.arxiv_2403_03148.PrecontactCorrespondence
public import Papers.arxiv_2403_03148.SubordCorrespondence

/-!
# Dual Spaces and Quasi-Modal Operators (Section 6.3)

This module formalizes Section 6.3 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v1`):

- Complete join/meet preservation of lifted tense operators `◇^σ, ■^π, ▷^π, ◁^σ` on
  `CanonicalExtension A`;
- Priestley and canonical-extension subordination spaces `S_*`, precontact spaces `C_*`, and dual
  precontact spaces `D_*` on `{j : CanonicalExtension A // CompleteSupIrred j}`;
- Isomorphism of Priestley and canonical-extension subordination spaces
  (`lemma_6_8_subordSpace_iso`);
- Celani's correspondence theorem (`prop_6_9_celani`), extended subordination space correspondence
  (`prop_6_10_more_dual_subord`), and precontact space correspondence
  (`prop_6_11_precontact_space`).

For Proposition 6.11(ii)–(iv), the paper's `κ` and `R_{C^c}` translations conflate
`¬ (▷^π κ(j) ≤ κ(j))` with `▷^π j ≤ κ(j)` in (ii) and reverse the argument order of `R_{C^c}`
from Definition 6.8 in (iii)–(iv); we prove the sharp characterizations in
`prop_6_11_precontact_space`, prove the literal item (iv) equivalence on precontact lattices in
`prop_6_11_iv_literal` (since both sides hold automatically under `(SI)^▷`), and provide
counterexamples to the literal statements of (ii)–(iii) in `ErrataCounterexamples.lean`. Section
6.4 (quasi-modal operators and positive bi-subordination lattices) is formalized in
`QuasiModalOperators.lean`.

## Main declarations

- `Papers.arxiv_2403_03148.slantedDiaSigma_sSup`, `Papers.arxiv_2403_03148.slantedBoxPi_sInf`,
  `Papers.arxiv_2403_03148.slantedRTrPi_sSup`, `Papers.arxiv_2403_03148.slantedLTrSigma_sInf`:
  complete join/meet preservation of lifted tense operators.
- `Papers.arxiv_2403_03148.priestleySubordRel`, `Papers.arxiv_2403_03148.subordSpaceRel`,
  `Papers.arxiv_2403_03148.precontactSpaceRel`,
  `Papers.arxiv_2403_03148.dualPrecontactSpaceRel`:
  relational dual spaces on `{j : CanonicalExtension A // CompleteSupIrred j}`.
- `Papers.arxiv_2403_03148.lemma_6_8_subordSpace_iso`: isomorphism of Priestley and `J^∞(A^δ)`
  subordination spaces.
- `Papers.arxiv_2403_03148.prop_6_9_celani`,
  `Papers.arxiv_2403_03148.prop_6_10_more_dual_subord`,
  `Papers.arxiv_2403_03148.prop_6_11_precontact_space`,
  `Papers.arxiv_2403_03148.prop_6_11_iv_literal`: dual space correspondence theorems.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v1`), Section 6.3
  (`ssec: dual charact`): Definitions 6.7–6.8 (`def: subordination space in adelta`,
  `def: precontact space in adelta`), unlabelled Lemma 6.8 (`manuscript.tex` lines 2921–2928),
  Proposition 6.9 (`prop: celani`), Proposition 6.10 (`prop:more dual charact subordination`), and
  Proposition 6.11 (`prop: precontact space`).

## Formalization Notes

1. Proposition 6.10(iv) (`prop:more dual charact subordination`) corresponds to `SubordSL2` rather
   than Definition 3.1's literal `SubordSL2Literal`; see
   `Papers.arxiv_2403_03148.subord_SL2_literal_counterexample`.
2. In Proposition 6.11(ii)–(iii) (`prop: precontact space`), the literal dual-space conditions on
   `R_{C^c}` fail in both directions on precontact distributive lattices; see
   `Papers.arxiv_2403_03148.prop_6_11_precontact_space`,
   `Papers.arxiv_2403_03148.prop_6_11_ii_iii_literal_counterexamples`, and
   `README.md#formalization-notes`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension

/-! ### Complete Join and Meet Preservation of Lifted Tense Operators -/

section LiftedCompletePreservation

variable {A : Type u} [Lattice A] [BoundedOrder A]

/-- Lifted `◇^σ` of a tense pair `(◇, ■)` preserves arbitrary suprema. -/
theorem slantedDiaSigma_sSup {dia box : A → CanonicalExtension A} (ht : IsTenseDiaBox dia box)
    (S : Set (CanonicalExtension A)) :
    slantedDiaSigma dia (sSup S) = ⨆ u ∈ S, slantedDiaSigma dia u := by
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ slantedDiaSigma_mono dia (le_sSup hu))
  rw [lemma_2_5_1 ht]
  refine sSup_le fun u hu ↦ ?_
  rw [← lemma_2_5_1 ht]
  exact le_iSup₂_of_le u hu le_rfl

/-- Lifted `■^π` of a tense pair `(◇, ■)` preserves arbitrary infima. -/
theorem slantedBoxPi_sInf {dia box : A → CanonicalExtension A} (ht : IsTenseDiaBox dia box)
    (S : Set (CanonicalExtension A)) :
    slantedBoxPi box (sInf S) = ⨅ u ∈ S, slantedBoxPi box u := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ slantedBoxPi_mono box (sInf_le hu)) ?_
  rw [← lemma_2_5_1 ht]
  refine le_sInf fun u hu ↦ ?_
  rw [lemma_2_5_1 ht]
  exact iInf₂_le u hu

/-- Lifted `▷^π` of a tense pair `(▷, ▶)` sends arbitrary suprema to infima. -/
theorem slantedRTrPi_sSup {rtr btr : A → CanonicalExtension A} (ht : IsTenseRTrBTr rtr btr)
    (S : Set (CanonicalExtension A)) :
    slantedRTrPi rtr (sSup S) = ⨅ u ∈ S, slantedRTrPi rtr u := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ slantedRTrPi_anti rtr (le_sSup hu)) ?_
  rw [lemma_2_5_2 ht]
  refine sSup_le fun u hu ↦ ?_
  rw [← lemma_2_5_2 ht]
  exact iInf₂_le u hu

/-- Lifted `◁^σ` of a tense pair `(◁, ◀)` sends arbitrary infima to suprema. -/
theorem slantedLTrSigma_sInf {ltr bltr : A → CanonicalExtension A} (ht : IsTenseLTrBLTr ltr bltr)
    (S : Set (CanonicalExtension A)) :
    slantedLTrSigma ltr (sInf S) = ⨆ u ∈ S, slantedLTrSigma ltr u := by
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ slantedLTrSigma_anti ltr (sInf_le hu))
  rw [lemma_2_5_3 ht]
  refine le_sInf fun u hu ↦ ?_
  rw [← lemma_2_5_3 ht]
  exact le_iSup₂_of_le u hu le_rfl

end LiftedCompletePreservation

/-! ### Section 6.3: Subordination, Precontact, and Dual Precontact Spaces -/

section DualSpaces

variable {A : Type u} [DistribLattice A] [BoundedOrder A]

omit [BoundedOrder A] in
private lemma completeSupIrred_not_le_bot {j : CanonicalExtension A} (hj : CompleteSupIrred j) :
    ¬ j ≤ ⊥ := fun hle ↦ by
  obtain ⟨_, hx, _⟩ := hj ∅ (le_antisymm hle bot_le ▸ sSup_empty.symm)

omit [BoundedOrder A] in
private lemma completeInfIrred_not_top_le {m : CanonicalExtension A} (hm : CompleteInfIrred m) :
    ¬ ⊤ ≤ m := fun hle ↦ by
  obtain ⟨_, hx, _⟩ := hm ∅ (le_antisymm le_top hle ▸ sInf_empty.symm)

omit [BoundedOrder A] in
private lemma isClosed_completeSupIrred {j : CanonicalExtension A} (hj : CompleteSupIrred j) :
    IsClosed j := by
  obtain ⟨P, _, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
  exact ⟨P, rfl⟩

omit [BoundedOrder A] in
private lemma isOpen_completeInfIrred {m : CanonicalExtension A} (hm : CompleteInfIrred m) :
    IsOpen m := by
  obtain ⟨J, _, rfl⟩ := completeInfIrred_iff_exists_isPrime.mp hm
  exact ⟨J, rfl⟩

private lemma exists_supIrred_le_of_le_diaSigma {dia box : A → CanonicalExtension A}
    (ht : IsTenseDiaBox dia box) {k u : CanonicalExtension A}
    (hk : CompleteSupIrred k) (hle : k ≤ slantedDiaSigma dia u) :
    ∃ j : {x : CanonicalExtension A // CompleteSupIrred x},
      j.1 ≤ u ∧ k ≤ slantedDiaSigma dia j.1 := by
  let S : Set (CanonicalExtension A) := {x | x ∈ {y | CompleteSupIrred y} ∧ x ≤ u}
  have hsup : u = sSup S := isSupDense_completeSupIrred.eq_sSup u
  have hk' : k ≤ sSup (slantedDiaSigma dia '' S) := by
    rw [sSup_image, ← slantedDiaSigma_sSup ht S, ← hsup]
    exact hle
  obtain ⟨_, ⟨j, hj, rfl⟩, hkj⟩ := hk.completelyJoinPrime hk'
  exact ⟨⟨j, hj.1⟩, hj.2, hkj⟩

private lemma exists_infIrred_ge_of_boxPi_le {dia box : A → CanonicalExtension A}
    (ht : IsTenseDiaBox dia box) {u m : CanonicalExtension A}
    (hm : CompleteInfIrred m) (hle : slantedBoxPi box u ≤ m) :
    ∃ n : {y : CanonicalExtension A // CompleteInfIrred y},
      u ≤ n.1 ∧ slantedBoxPi box n.1 ≤ m := by
  let S : Set (CanonicalExtension A) := {y | y ∈ {z | CompleteInfIrred z} ∧ u ≤ y}
  have hinf : u = sInf S := isInfDense_completeInfIrred.eq_sInf u
  have hm' : sInf (slantedBoxPi box '' S) ≤ m := by
    rw [sInf_image, ← slantedBoxPi_sInf ht S, ← hinf]
    exact hle
  obtain ⟨_, ⟨n, hn, rfl⟩, hnm⟩ := hm.completelyMeetPrime hm'
  exact ⟨⟨n, hn.1⟩, hn.2, hnm⟩

private lemma exists_supIrred_le_of_rtrPi_le {rtr btr : A → CanonicalExtension A}
    (ht : IsTenseRTrBTr rtr btr) {u m : CanonicalExtension A}
    (hm : CompleteInfIrred m) (hle : slantedRTrPi rtr u ≤ m) :
    ∃ j : {x : CanonicalExtension A // CompleteSupIrred x},
      j.1 ≤ u ∧ slantedRTrPi rtr j.1 ≤ m := by
  let S : Set (CanonicalExtension A) := {x | x ∈ {y | CompleteSupIrred y} ∧ x ≤ u}
  have hsup : u = sSup S := isSupDense_completeSupIrred.eq_sSup u
  have hm' : sInf (slantedRTrPi rtr '' S) ≤ m := by
    rw [sInf_image, ← slantedRTrPi_sSup ht S, ← hsup]
    exact hle
  obtain ⟨_, ⟨j, hj, rfl⟩, hjm⟩ := hm.completelyMeetPrime hm'
  exact ⟨⟨j, hj.1⟩, hj.2, hjm⟩

/-- Priestley subordination space relation `(P, Q) ∈ R_≺` iff `≺[P] ⊆ Q` (Section 6.3, eq. 2913). -/
def priestleySubordRel (r : A → A → Prop)
    (P Q : {P : Order.PFilter A // P.IsPrime}) : Prop :=
  ∀ ⦃a b : A⦄, a ∈ P.1 → r a b → b ∈ Q.1

/-- Dual specialization order `j ⊑ k ↔ k ≤ j` on `J^∞(A^δ)` (Definition 6.7). -/
def subordSpaceSqsubset (j k : {j : CanonicalExtension A // CompleteSupIrred j}) : Prop :=
  k.1 ≤ j.1

/-- Canonical-extension subordination space relation `R_≺(j, i) ↔ i ≤ ◇^σ j` (Definition 6.7). -/
def subordSpaceRel (r : A → A → Prop)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) : Prop :=
  i.1 ≤ slantedDiaSigma (diaOfSubord r) j.1

/-- Precontact space relation `R_{C^c}(j, i) ↔ ▷^π j ≤ κ(i)` (Definition 6.8). -/
def precontactSpaceRel (C : A → A → Prop)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) : Prop :=
  slantedRTrPi (rtrOfPrecontact C) j.1 ≤ kappa i.1

/-- Dual precontact space relation `R_{D^c}(j, i) ↔ i ≤ ◁^σ κ(j)` (Definition 6.8). -/
def dualPrecontactSpaceRel (D : A → A → Prop)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) : Prop :=
  i.1 ≤ slantedLTrSigma (ltrOfDualPrecontact D) (kappa j.1)

omit [BoundedOrder A] in
@[simp, grind =]
theorem priestleySubordRel_iff (r : A → A → Prop)
    (P Q : {P : Order.PFilter A // P.IsPrime}) :
    priestleySubordRel r P Q ↔ ∀ ⦃a b : A⦄, a ∈ P.1 → r a b → b ∈ Q.1 := Iff.rfl

omit [BoundedOrder A] in
@[simp, grind =]
theorem subordSpaceSqsubset_iff
    (j k : {j : CanonicalExtension A // CompleteSupIrred j}) :
    subordSpaceSqsubset j k ↔ k.1 ≤ j.1 := Iff.rfl

omit [BoundedOrder A] in
@[simp, grind =]
theorem subordSpaceRel_iff (r : A → A → Prop)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) :
    subordSpaceRel r j i ↔ i.1 ≤ slantedDiaSigma (diaOfSubord r) j.1 := Iff.rfl

omit [BoundedOrder A] in
@[simp, grind =]
theorem precontactSpaceRel_iff (C : A → A → Prop)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) :
    precontactSpaceRel C j i ↔ slantedRTrPi (rtrOfPrecontact C) j.1 ≤ kappa i.1 := Iff.rfl

omit [BoundedOrder A] in
@[simp, grind =]
theorem dualPrecontactSpaceRel_iff (D : A → A → Prop)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) :
    dualPrecontactSpaceRel D j i ↔
      i.1 ≤ slantedLTrSigma (ltrOfDualPrecontact D) (kappa j.1) := Iff.rfl

/-- Definition 6.7 equivalence: for a subordination lattice `(A, r)`,
`R_≺(j, i) ↔ ■^π κ(i) ≤ κ(j)`. -/
theorem subordSpaceRel_iff_boxPi_kappa {r : A → A → Prop} (hn : IsNormalSubord r)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) :
    subordSpaceRel r j i ↔ slantedBoxPi (boxOfSubord r) (kappa i.1) ≤ kappa j.1 := by
  have ht := (cor_4_2_1 ⟨hn.1.1.1.1.1, hn.2.1.1.1.1⟩ hn.1.1.1.1.2 hn.1.1.1.2).1
  rw [le_kappa_iff_not_le j.2, ← lemma_2_5_1 ht, le_kappa_iff_not_le i.2, not_not]
  rfl

/-- Definition 6.8 equivalence for precontact lattices:
`R_{C^c}(j, i) ↔ ▶^π i ≤ κ(j)`. -/
theorem precontactSpaceRel_iff_btrPi_kappa {C : A → A → Prop} (hn : IsNormalPrecontact C)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) :
    precontactSpaceRel C j i ↔ slantedRTrPi (btrOfPrecontact C) i.1 ≤ kappa j.1 := by
  have ht := (cor_4_2_2 ⟨hn.1.1.1.1.1, hn.2.1.1.1.1⟩ hn.1.1.1.1.2 hn.1.1.1.2).1
  change slantedRTrPi (rtrOfPrecontact C) j.1 ≤ kappa i.1 ↔ _
  rw [le_kappa_iff_not_le i.2, le_kappa_iff_not_le j.2, lemma_2_5_2 ht]

/-- Definition 6.8 equivalence for dual precontact lattices:
`R_{D^c}(j, i) ↔ j ≤ ◀^σ κ(i)`. -/
theorem dualPrecontactSpaceRel_iff_bltrSigma_kappa {D : A → A → Prop}
    (hn : IsNormalDualPrecontact D)
    (j i : {j : CanonicalExtension A // CompleteSupIrred j}) :
    dualPrecontactSpaceRel D j i ↔ j.1 ≤ slantedLTrSigma (bltrOfDualPrecontact D) (kappa i.1) := by
  have ht := (cor_4_2_3 ⟨hn.1.1.1.1.1, hn.2.1.1.1.1⟩ hn.1.1.1.1.2 hn.1.1.1.2).1
  change i.1 ≤ _ ↔ j.1 ≤ _
  rw [← not_not (a := i.1 ≤ _), ← le_kappa_iff_not_le i.2,
    ← not_not (a := j.1 ≤ _), ← le_kappa_iff_not_le j.2, lemma_2_5_3 ht]

/-- Lemma 6.8 (Section 6.3, line 2921): for any subordination lattice `(A, r)`, the Priestley
subordination space `({P // P.IsPrime}, ⊆, R_≺)` and `((J^∞(A^δ), ⊑), R_≺)` are isomorphic via
`primeFilterOrderIsoCompleteSupIrred`. -/
theorem lemma_6_8_subordSpace_iso {r : A → A → Prop} (hn : IsNormalSubord r)
    (P Q : {P : Order.PFilter A // P.IsPrime}) :
    (P ≤ Q ↔ subordSpaceSqsubset
      (primeFilterOrderIsoCompleteSupIrred (OrderDual.toDual P))
      (primeFilterOrderIsoCompleteSupIrred (OrderDual.toDual Q))) ∧
    (priestleySubordRel r P Q ↔ subordSpaceRel r
      (primeFilterOrderIsoCompleteSupIrred (OrderDual.toDual P))
      (primeFilterOrderIsoCompleteSupIrred (OrderDual.toDual Q))) := by
  have hm : IsDiaMonotone r := hn.1.1.1
  have h46 := (lemma_4_6_1 hm).2.1
  refine ⟨?_, ?_⟩
  · change P ≤ Q ↔ closedOfFilter Q.1 ≤ closedOfFilter P.1
    rw [closedOfFilter_le_closedOfFilter_iff]
    rfl
  · change priestleySubordRel r P Q ↔
      closedOfFilter Q.1 ≤ slantedDiaSigma (diaOfSubord r) (closedOfFilter P.1)
    obtain ⟨D, hDne, hDdir, heq⟩ := isClosed_iff_exists_directed.mp ⟨P.1, rfl⟩
    have hcl : IsClosed (slantedDiaSigma (diaOfSubord r) (closedOfFilter P.1)) := by
      rw [heq]; exact ((lemma_4_6_1 hm).1 D hDne hDdir).2.2
    constructor
    · intro hPQ
      refine hcl.le_isClosed_iff.mpr fun b hb ↦ ?_
      obtain ⟨a, haP, hab⟩ := (h46 (closedOfFilter P.1) b ⟨P.1, rfl⟩).mp hb
      exact closedOfFilter_le_toCE_iff.mpr (hPQ (closedOfFilter_le_toCE_iff.mp haP) hab)
    · intro hle a b haP hab
      have hb : slantedDiaSigma (diaOfSubord r) (closedOfFilter P.1) ≤ toCE b :=
        (h46 (closedOfFilter P.1) b ⟨P.1, rfl⟩).mpr ⟨a, closedOfFilter_le_toCE_iff.mpr haP, hab⟩
      exact closedOfFilter_le_toCE_iff.mp (hle.trans hb)

omit [BoundedOrder A] in
private lemma boxPi_open_of_isOpen {r : A → A → Prop} (hm : IsBoxMonotone r)
    {o : CanonicalExtension A} (ho : IsOpen o) :
    IsOpen (slantedBoxPi (boxOfSubord r) o) := by
  obtain ⟨U, hUne, hUdir, rfl⟩ := isOpen_iff_exists_directed.mp ho
  exact ((lemma_4_6_2 hm).1 U hUne hUdir).2.2

omit [BoundedOrder A] in
private lemma diaSigma_closed_of_isClosed {r : A → A → Prop} (hm : IsDiaMonotone r)
    {k : CanonicalExtension A} (hk : IsClosed k) :
    IsClosed (slantedDiaSigma (diaOfSubord r) k) := by
  obtain ⟨D, hDne, hDdir, rfl⟩ := isClosed_iff_exists_directed.mp hk
  exact ((lemma_4_6_1 hm).1 D hDne hDdir).2.2

/-- Proposition 6.9 (`prop: celani`, cf. Celani 2020 Theorem 5.7): for any subordination lattice
`(A, r)`,
(i) `r ⊆ ≤` iff `R_≺` is reflexive;
(ii) `(D)` holds iff `R_≺` is transitive;
(iii) `(T)` holds iff `R_≺` is dense. -/
theorem prop_6_9_celani {r : A → A → Prop} (hn : IsNormalSubord r) :
    ((∀ a b : A, r a b → a ≤ b) ↔ ∀ j, subordSpaceRel r j j) ∧
    (SubordD r ↔ ∀ j i k, subordSpaceRel r j i → subordSpaceRel r i k → subordSpaceRel r j k) ∧
    (SubordT r ↔ ∀ j i, subordSpaceRel r j i →
      ∃ k, subordSpaceRel r j k ∧ subordSpaceRel r k i) := by
  have hm : IsMonotoneSubord r := ⟨hn.1.1.1, hn.2.1.1⟩
  have ht := (cor_4_2_1 ⟨hm.1.1.1, hm.2.1.1⟩ hm.1.1.2 hm.1.2).1
  have h46 := (lemma_4_6_1 hm.1).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [(prop_5_1_1_i hm).1]
    refine ⟨fun h j ↦ ?_, fun h a ↦ ?_⟩
    · have hjcl := isClosed_completeSupIrred j.2
      rw [subordSpaceRel, slantedDiaSigma_of_isClosed _ hjcl, slantedDiaSigmaClosed_def]
      exact le_iInf₂ fun a hja ↦ hja.trans (h a)
    · rw [isSupDense_completeSupIrred.eq_sSup (toCE a)]
      refine sSup_le fun j hj ↦ ?_
      exact (h ⟨j, hj.1⟩).trans ((slantedDiaSigma_mono _ hj.2).trans
        (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).le)
  · refine ⟨fun hd j i k hji hik ↦ ?_, fun h ↦ (prop_5_1_1_iv hm).mpr fun a ↦ ?_⟩
    · have hjcl := isClosed_completeSupIrred j.2
      have hcl_dj := diaSigma_closed_of_isClosed hm.1 hjcl
      have hstep : slantedDiaSigma (diaOfSubord r) (slantedDiaSigma (diaOfSubord r) j.1) ≤
          slantedDiaSigma (diaOfSubord r) j.1 := by
        refine hcl_dj.le_isClosed_iff.mpr fun c hc ↦ ?_
        obtain ⟨a, hja, hac⟩ := (h46 j.1 c hjcl).mp hc
        obtain ⟨b, hab, hbc⟩ := hd hac
        have h1 : slantedDiaSigma (diaOfSubord r) j.1 ≤ toCE b :=
          (h46 j.1 b hjcl).mpr ⟨a, hja, hab⟩
        exact (h46 _ c hcl_dj).mpr ⟨b, h1, hbc⟩
      exact hik.trans ((slantedDiaSigma_mono (diaOfSubord r) hji).trans hstep)
    · rw [isSupDense_completeSupIrred.eq_sSup (slantedDiaSigma (diaOfSubord r) (diaOfSubord r a))]
      refine sSup_le fun k hk ↦ ?_
      obtain ⟨i, hi_da, hki⟩ := exists_supIrred_le_of_le_diaSigma ht hk.1 hk.2
      obtain ⟨j, hj_a, hij⟩ := exists_supIrred_le_of_le_diaSigma ht i.2
        (hi_da.trans (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).symm.le)
      exact (h j i ⟨k, hk.1⟩ hij hki).trans ((slantedDiaSigma_mono _ hj_a).trans
        (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).le)
  · refine ⟨fun htr j i hji ↦ ?_, fun h ↦ (prop_5_1_1_iii hm).mpr fun a ↦ ?_⟩
    · have hjcl := isClosed_completeSupIrred j.2
      have hcl_dj := diaSigma_closed_of_isClosed hm.1 hjcl
      have hcl_ddj := diaSigma_closed_of_isClosed hm.1 hcl_dj
      have hstep : slantedDiaSigma (diaOfSubord r) j.1 ≤
          slantedDiaSigma (diaOfSubord r) (slantedDiaSigma (diaOfSubord r) j.1) := by
        refine hcl_ddj.le_isClosed_iff.mpr fun c hc ↦ ?_
        obtain ⟨b, hdb, hbc⟩ := (h46 _ c hcl_dj).mp hc
        obtain ⟨a, hja, hab⟩ := (h46 j.1 b hjcl).mp hdb
        exact (h46 j.1 c hjcl).mpr ⟨a, hja, htr hab hbc⟩
      obtain ⟨k, hkj, hik⟩ := exists_supIrred_le_of_le_diaSigma ht i.2 (hji.trans hstep)
      exact ⟨k, hkj, hik⟩
    · conv_lhs => rw [isSupDense_completeSupIrred.eq_sSup (diaOfSubord r a)]
      refine sSup_le fun i hi ↦ ?_
      obtain ⟨j, hj_a, hij⟩ := exists_supIrred_le_of_le_diaSigma ht hi.1
        (hi.2.trans (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).symm.le)
      obtain ⟨k, hjk, hki⟩ := h j ⟨i, hi.1⟩ hij
      exact hki.trans (slantedDiaSigma_mono _
        (hjk.trans ((slantedDiaSigma_mono _ hj_a).trans
          (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).le)))

/-- Proposition 6.10 (`prop:more dual charact subordination`): dual characterizations of
`(CT)`, `(S9)`, `(SL1)`, and `(SL2)` on the subordination space `S_*`. -/
theorem prop_6_10_more_dual_subord {r : A → A → Prop} (hn : IsNormalSubord r) :
    (SubordCT r ↔ ∀ i j, subordSpaceRel r j i →
      ∃ k, subordSpaceSqsubset j k ∧ subordSpaceRel r j k ∧ subordSpaceRel r k i) ∧
    (SubordS9 r ↔ ∀ i j k,
      (subordSpaceRel r k i ∧ subordSpaceRel r k j ↔
        ∃ k', subordSpaceSqsubset k' i ∧ subordSpaceRel r k' j ∧ subordSpaceRel r k k')) ∧
    (SubordSL1 r ↔ ∀ i j k i',
      subordSpaceRel r i' i → subordSpaceRel r i' j → subordSpaceRel r k i' →
      ∃ j', subordSpaceSqsubset j' i ∧ subordSpaceSqsubset j' j ∧ subordSpaceRel r k j') ∧
    (SubordSL2 r ↔ ∀ i j k i',
      subordSpaceRel r i' k → subordSpaceRel r i i' → subordSpaceRel r j i' →
      ∃ j', subordSpaceRel r j' k ∧ subordSpaceSqsubset i j' ∧ subordSpaceSqsubset j j') := by
  have hm : IsMonotoneSubord r := ⟨hn.1.1.1, hn.2.1.1⟩
  have ht := (cor_4_2_1 ⟨hm.1.1.1, hm.2.1.1⟩ hm.1.1.2 hm.1.2).1
  have h46_1 := (lemma_4_6_1 hm.1).2.1
  have h46_2 := (lemma_4_6_2 hm.2).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) (CT)
    refine ⟨fun hct i j hji ↦ ?_, fun h ↦ (prop_5_1_2_i hm).mpr fun a ↦ ?_⟩
    · have hjcl := isClosed_completeSupIrred j.2
      have hdj_cl := diaSigma_closed_of_isClosed hm.1 hjcl
      have hinf_cl := hjcl.inf hdj_cl
      have hres_cl := diaSigma_closed_of_isClosed hm.1 hinf_cl
      have hstep : slantedDiaSigma (diaOfSubord r) j.1 ≤
          slantedDiaSigma (diaOfSubord r) (j.1 ⊓ slantedDiaSigma (diaOfSubord r) j.1) := by
        refine hres_cl.le_isClosed_iff.mpr fun c hc ↦ ?_
        obtain ⟨d, hd, hdc⟩ := (h46_1 _ c hinf_cl).mp hc
        obtain ⟨x, y, hjx, hdy, hxy⟩ :=
          (inf_isClosed_le_isOpen_iff hjcl hdj_cl (isOpen_toCE d)).mp hd
        obtain ⟨z, hjz, hzy⟩ := (h46_1 j.1 y hjcl).mp hdy
        have hxz_y : r (x ⊓ z) y := hm.1.1.2 inf_le_right hzy
        have hxy_d : (x ⊓ z) ⊓ y ≤ d :=
          (inf_le_inf_right y inf_le_left).trans (toCE_le_toCE_iff.mp hxy)
        have hrc : r (x ⊓ z) c := hct hxz_y (hm.1.1.2 hxy_d hdc)
        exact (h46_1 j.1 c hjcl).mpr ⟨x ⊓ z, by rw [toCE_inf]; exact le_inf hjx hjz, hrc⟩
      obtain ⟨k, hkj, hik⟩ := exists_supIrred_le_of_le_diaSigma ht i.2 (hji.trans hstep)
      exact ⟨k, hkj.trans inf_le_left, hkj.trans inf_le_right, hik⟩
    · conv_lhs => rw [isSupDense_completeSupIrred.eq_sSup (diaOfSubord r a)]
      refine sSup_le fun i hi ↦ ?_
      obtain ⟨j, hj_a, hij⟩ := exists_supIrred_le_of_le_diaSigma ht hi.1
        (hi.2.trans (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).symm.le)
      obtain ⟨k, hkj, hjk_r, hki⟩ := h ⟨i, hi.1⟩ j hij
      have hk_inf : k.1 ≤ toCE a ⊓ diaOfSubord r a := le_inf (hkj.trans hj_a)
        (hjk_r.trans ((slantedDiaSigma_mono _ hj_a).trans
          (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).le))
      exact hki.trans (slantedDiaSigma_mono _ hk_inf)
  · -- (ii) (S9)
    have hs9_iff : SubordS9 r ↔ ∀ a b : A,
        slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b) =
          boxOfSubord r a ⊔ boxOfSubord r b :=
      ⟨fun ⟨hf, hb⟩ a b ↦ le_antisymm ((prop_5_1_3_iii hm).mp hf a b)
          ((prop_5_1_3_ii hm).mp hb a b),
        fun h ↦ ⟨(prop_5_1_3_iii hm).mpr fun a b ↦ (h a b).le,
          (prop_5_1_3_ii hm).mpr fun a b ↦ (h a b).ge⟩⟩
    rw [hs9_iff]
    refine ⟨fun hs9 i j k ↦ ?_, fun h a b ↦ ?_⟩
    · simp only [subordSpaceRel_iff_boxPi_kappa hn, subordSpaceSqsubset]
      have hm_i := isOpen_completeInfIrred (completeInfIrred_kappa i.2)
      have hm_j := isOpen_completeInfIrred (completeInfIrred_kappa j.2)
      have hbj := boxPi_open_of_isOpen hm.2 hm_j
      have hbi := boxPi_open_of_isOpen hm.2 hm_i
      have harg_op := hm_i.sup hbj
      have hlhs_op := boxPi_open_of_isOpen hm.2 harg_op
      have heq_ij : slantedBoxPi (boxOfSubord r)
          (kappa i.1 ⊔ slantedBoxPi (boxOfSubord r) (kappa j.1)) =
          slantedBoxPi (boxOfSubord r) (kappa i.1) ⊔
            slantedBoxPi (boxOfSubord r) (kappa j.1) := by
        refine le_antisymm ?_ ?_
        · refine hlhs_op.le_isOpen_iff.mpr fun x hx ↦ ?_
          obtain ⟨d, hd, hxd⟩ := (h46_2 _ x harg_op).mp hx
          obtain ⟨a₁, c, ha₁, hc, hdac⟩ :=
            (isClosed_le_sup_isOpen_iff (isClosed_toCE d) hm_i hbj).mp hd
          obtain ⟨b₁, hb₁, hcb₁⟩ := (h46_2 _ c hm_j).mp hc
          have hsub : toCE (a₁ ⊔ c) ≤ toCE a₁ ⊔ boxOfSubord r b₁ := by
            rw [toCE_sup]; exact sup_le_sup_left ((lemma_4_1_1_i hcb₁).2) _
          have hx_le : toCE x ≤ slantedBoxPi (boxOfSubord r) (toCE a₁ ⊔ boxOfSubord r b₁) := by
            have hxr : r x (a₁ ⊔ c) := hm.1.2 hxd (toCE_le_toCE_iff.mp hdac)
            exact (lemma_4_1_1_i hxr).2.trans (by
              simpa only [slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) (a₁ ⊔ c)] using
                slantedBoxPi_mono (boxOfSubord r) hsub)
          rw [hs9 a₁ b₁] at hx_le
          exact hx_le.trans (sup_le_sup
            ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) a₁).symm.trans_le
              (slantedBoxPi_mono _ ha₁))
            ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b₁).symm.trans_le
              (slantedBoxPi_mono _ hb₁)))
        · refine (hbi.sup hbj).le_isOpen_iff.mpr fun x hx ↦ ?_
          obtain ⟨x₁, x₂, hx₁, hx₂, hxx⟩ :=
            (isClosed_le_sup_isOpen_iff (isClosed_toCE x) hbi hbj).mp hx
          obtain ⟨a₁, ha₁, hxa₁⟩ := (h46_2 _ x₁ hm_i).mp hx₁
          obtain ⟨b₁, hb₁, hxb₁⟩ := (h46_2 _ x₂ hm_j).mp hx₂
          have hx_sup : toCE x ≤ boxOfSubord r a₁ ⊔ boxOfSubord r b₁ :=
            hxx.trans (by
              rw [toCE_sup]; exact sup_le_sup (lemma_4_1_1_i hxa₁).2 (lemma_4_1_1_i hxb₁).2)
          rw [← hs9 a₁ b₁] at hx_sup
          exact hx_sup.trans (slantedBoxPi_mono _ (sup_le_sup ha₁
            ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b₁).symm.trans_le
              (slantedBoxPi_mono _ hb₁))))
      constructor
      · rintro ⟨hki, hkj⟩
        obtain ⟨m, hm_ge, hmk⟩ := exists_infIrred_ge_of_boxPi_le ht
          (completeInfIrred_kappa k.2) (heq_ij.trans_le (sup_le hki hkj))
        let k' := kappaOrderIso.symm m
        have hk'm : kappa k'.1 = m.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m)
        have hik' : i.1 ≤ k'.1 := kappaOrderIso.le_iff_le.mp
          (show kappa i.1 ≤ kappa k'.1 from hk'm ▸ le_sup_left.trans hm_ge)
        exact ⟨k', hik', hk'm ▸ le_sup_right.trans hm_ge, hk'm ▸ hmk⟩
      · rintro ⟨k', hik', hk'j, hkk'⟩
        have hsup_le : slantedBoxPi (boxOfSubord r) (kappa i.1) ⊔
            slantedBoxPi (boxOfSubord r) (kappa j.1) ≤ kappa k.1 := by
          rw [← heq_ij]
          exact (slantedBoxPi_mono _ (sup_le (kappaOrderIso.monotone hik') hk'j)).trans hkk'
        exact ⟨le_sup_left.trans hsup_le, le_sup_right.trans hsup_le⟩
    · refine le_antisymm ?_ ?_
      · conv_rhs => rw [isInfDense_completeInfIrred.eq_sInf (boxOfSubord r a ⊔ boxOfSubord r b)]
        refine le_sInf fun m hm_mem ↦ ?_
        let k := kappaOrderIso.symm ⟨m, hm_mem.1⟩
        have hkm : kappa k.1 = m :=
          congrArg Subtype.val (kappaOrderIso.apply_symm_apply ⟨m, hm_mem.1⟩)
        obtain ⟨m₁, hm₁_ge, hm₁k⟩ := exists_infIrred_ge_of_boxPi_le ht
          (completeInfIrred_kappa k.2)
          ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) a).trans_le (hkm ▸ le_sup_left.trans hm_mem.2))
        obtain ⟨m₂, hm₂_ge, hm₂k⟩ := exists_infIrred_ge_of_boxPi_le ht
          (completeInfIrred_kappa k.2)
          ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b).trans_le (hkm ▸ le_sup_right.trans hm_mem.2))
        let i := kappaOrderIso.symm m₁
        let j := kappaOrderIso.symm m₂
        have him₁ : kappa i.1 = m₁.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m₁)
        have hjm₂ : kappa j.1 = m₂.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m₂)
        obtain ⟨k', hik', hk'j, hkk'⟩ := (h i j k).mp
          ⟨(subordSpaceRel_iff_boxPi_kappa hn k i).mpr (him₁ ▸ hm₁k),
           (subordSpaceRel_iff_boxPi_kappa hn k j).mpr (hjm₂ ▸ hm₂k)⟩
        have ha_k' : toCE a ≤ kappa k'.1 := hm₁_ge.trans (him₁ ▸ kappaOrderIso.monotone hik')
        have hb_k' : boxOfSubord r b ≤ kappa k'.1 :=
          (slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b).symm.trans_le
            ((slantedBoxPi_mono _ (hjm₂ ▸ hm₂_ge)).trans
              ((subordSpaceRel_iff_boxPi_kappa hn k' j).mp hk'j))
        rw [← hkm]
        exact (slantedBoxPi_mono _ (sup_le ha_k' hb_k')).trans
          ((subordSpaceRel_iff_boxPi_kappa hn k k').mp hkk')
      · conv_rhs =>
          rw [isInfDense_completeInfIrred.eq_sInf
            (slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b))]
        refine le_sInf fun m hm_mem ↦ ?_
        let k := kappaOrderIso.symm ⟨m, hm_mem.1⟩
        have hkm : kappa k.1 = m :=
          congrArg Subtype.val (kappaOrderIso.apply_symm_apply ⟨m, hm_mem.1⟩)
        obtain ⟨m', hm'_ge, hm'k⟩ := exists_infIrred_ge_of_boxPi_le ht
          (completeInfIrred_kappa k.2) (hkm ▸ hm_mem.2)
        let k' := kappaOrderIso.symm m'
        have hk'm' : kappa k'.1 = m'.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m')
        obtain ⟨m₂, hm₂_ge, hm₂k'⟩ := exists_infIrred_ge_of_boxPi_le ht
          (completeInfIrred_kappa k'.2)
          ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b).trans_le (hk'm' ▸ le_sup_right.trans hm'_ge))
        let j := kappaOrderIso.symm m₂
        have hjm₂ : kappa j.1 = m₂.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m₂)
        obtain ⟨hkk', hkj⟩ := (h k' j k).mpr ⟨k', le_rfl,
          (subordSpaceRel_iff_boxPi_kappa hn k' j).mpr (hjm₂ ▸ hm₂k'),
          (subordSpaceRel_iff_boxPi_kappa hn k k').mpr (hk'm' ▸ hm'k)⟩
        have ha_m : boxOfSubord r a ≤ m :=
          (slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) a).symm.trans_le
            ((slantedBoxPi_mono _ (hk'm' ▸ le_sup_left.trans hm'_ge)).trans
              (hkm ▸ (subordSpaceRel_iff_boxPi_kappa hn k k').mp hkk'))
        have hb_m : boxOfSubord r b ≤ m :=
          (slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b).symm.trans_le
            ((slantedBoxPi_mono _ (hjm₂ ▸ hm₂_ge)).trans
              (hkm ▸ (subordSpaceRel_iff_boxPi_kappa hn k j).mp hkj))
        exact sup_le ha_m hb_m
  · -- (iii) (SL1)
    rw [prop_5_1_3_i hm]
    refine ⟨fun hsl i j k i' hi'i hi'j hki' ↦ ?_, fun h a b ↦ ?_⟩
    · simp only [subordSpaceRel_iff_boxPi_kappa hn, subordSpaceSqsubset] at hi'i hi'j hki' ⊢
      have ho_i := isOpen_completeInfIrred (completeInfIrred_kappa i.2)
      have ho_j := isOpen_completeInfIrred (completeInfIrred_kappa j.2)
      have ho_ij := ho_i.sup ho_j
      have hbo_ij := boxPi_open_of_isOpen hm.2 ho_ij
      have hstep : slantedBoxPi (boxOfSubord r) (kappa i.1 ⊔ kappa j.1) ≤
          slantedBoxPi (boxOfSubord r)
            (slantedBoxPi (boxOfSubord r) (kappa i.1) ⊔
              slantedBoxPi (boxOfSubord r) (kappa j.1)) := by
        refine hbo_ij.le_isOpen_iff.mpr fun x hx ↦ ?_
        obtain ⟨d, hd, hxd⟩ := (h46_2 _ x ho_ij).mp hx
        obtain ⟨a₁, b₁, ha₁, hb₁, hdab⟩ :=
          (isClosed_le_sup_isOpen_iff (isClosed_toCE d) ho_i ho_j).mp hd
        have hxab : r x (a₁ ⊔ b₁) := hm.1.2 hxd (toCE_le_toCE_iff.mp hdab)
        exact (lemma_4_1_1_i hxab).2.trans ((hsl a₁ b₁).trans (slantedBoxPi_mono _ (sup_le_sup
          ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) a₁).symm.trans_le (slantedBoxPi_mono _ ha₁))
          ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b₁).symm.trans_le (slantedBoxPi_mono _ hb₁)))))
      obtain ⟨m, hm_ge, hmk⟩ := exists_infIrred_ge_of_boxPi_le ht
        (completeInfIrred_kappa k.2)
        (hstep.trans ((slantedBoxPi_mono _ (sup_le hi'i hi'j)).trans hki'))
      let j' := kappaOrderIso.symm m
      have hj'm : kappa j'.1 = m.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m)
      have hij' : i.1 ≤ j'.1 := kappaOrderIso.le_iff_le.mp
        (show kappa i.1 ≤ kappa j'.1 from hj'm ▸ le_sup_left.trans hm_ge)
      have hjj' : j.1 ≤ j'.1 := kappaOrderIso.le_iff_le.mp
        (show kappa j.1 ≤ kappa j'.1 from hj'm ▸ le_sup_right.trans hm_ge)
      exact ⟨j', hij', hjj', hj'm ▸ hmk⟩
    · conv_rhs =>
        rw [isInfDense_completeInfIrred.eq_sInf
          (slantedBoxPi (boxOfSubord r) (boxOfSubord r a ⊔ boxOfSubord r b))]
      refine le_sInf fun m hm_mem ↦ ?_
      let k := kappaOrderIso.symm ⟨m, hm_mem.1⟩
      have hkm : kappa k.1 = m :=
        congrArg Subtype.val (kappaOrderIso.apply_symm_apply ⟨m, hm_mem.1⟩)
      obtain ⟨m', hm'_ge, hm'k⟩ := exists_infIrred_ge_of_boxPi_le ht
        (completeInfIrred_kappa k.2) (hkm ▸ hm_mem.2)
      let i' := kappaOrderIso.symm m'
      have hi'm' : kappa i'.1 = m'.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m')
      obtain ⟨m₁, hm₁_ge, hm₁i'⟩ := exists_infIrred_ge_of_boxPi_le ht
        (completeInfIrred_kappa i'.2)
        ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) a).trans_le (hi'm' ▸ le_sup_left.trans hm'_ge))
      obtain ⟨m₂, hm₂_ge, hm₂i'⟩ := exists_infIrred_ge_of_boxPi_le ht
        (completeInfIrred_kappa i'.2)
        ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b).trans_le (hi'm' ▸ le_sup_right.trans hm'_ge))
      let i := kappaOrderIso.symm m₁
      let j := kappaOrderIso.symm m₂
      have him₁ : kappa i.1 = m₁.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m₁)
      have hjm₂ : kappa j.1 = m₂.1 := congrArg Subtype.val (kappaOrderIso.apply_symm_apply m₂)
      obtain ⟨j', hij', hjj', hkj'⟩ := h i j k i'
        ((subordSpaceRel_iff_boxPi_kappa hn i' i).mpr (him₁ ▸ hm₁i'))
        ((subordSpaceRel_iff_boxPi_kappa hn i' j).mpr (hjm₂ ▸ hm₂i'))
        ((subordSpaceRel_iff_boxPi_kappa hn k i').mpr (hi'm' ▸ hm'k))
      have hab_j' : toCE (a ⊔ b) ≤ kappa j'.1 := by
        rw [toCE_sup]
        exact sup_le (hm₁_ge.trans (him₁ ▸ kappaOrderIso.monotone hij'))
          (hm₂_ge.trans (hjm₂ ▸ kappaOrderIso.monotone hjj'))
      rw [← hkm]
      exact (slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) (a ⊔ b)).symm.trans_le
        ((slantedBoxPi_mono _ hab_j').trans ((subordSpaceRel_iff_boxPi_kappa hn k j').mp hkj'))
  · -- (iv) (SL2)
    rw [prop_5_1_2_ii hm]
    refine ⟨fun hsl i j k i' hi'k hii' hji' ↦ ?_, fun h a b ↦ ?_⟩
    · have hicl := isClosed_completeSupIrred i.2
      have hjcl := isClosed_completeSupIrred j.2
      have hij_cl := hicl.inf hjcl
      have hdij_cl := diaSigma_closed_of_isClosed hm.1 hij_cl
      have hstep : slantedDiaSigma (diaOfSubord r)
          (slantedDiaSigma (diaOfSubord r) i.1 ⊓ slantedDiaSigma (diaOfSubord r) j.1) ≤
          slantedDiaSigma (diaOfSubord r) (i.1 ⊓ j.1) := by
        refine hdij_cl.le_isClosed_iff.mpr fun c hc ↦ ?_
        obtain ⟨d, hd, hdc⟩ := (h46_1 _ c hij_cl).mp hc
        obtain ⟨x, y, hix, hjy, hxy⟩ :=
          (inf_isClosed_le_isOpen_iff hicl hjcl (isOpen_toCE d)).mp hd
        have hxy_c : r (x ⊓ y) c := hm.1.1.2 (toCE_le_toCE_iff.mp hxy) hdc
        have h1 : slantedDiaSigma (diaOfSubord r) i.1 ⊓ slantedDiaSigma (diaOfSubord r) j.1 ≤
            diaOfSubord r x ⊓ diaOfSubord r y := inf_le_inf
          ((slantedDiaSigma_mono _ hix).trans
            (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) x).le)
          ((slantedDiaSigma_mono _ hjy).trans
            (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) y).le)
        exact (slantedDiaSigma_mono _ h1).trans ((hsl x y).trans (lemma_4_1_1_i hxy_c).1)
      obtain ⟨j', hj', hkj'⟩ := exists_supIrred_le_of_le_diaSigma ht k.2
        (hi'k.trans ((slantedDiaSigma_mono _ (le_inf hii' hji')).trans hstep))
      exact ⟨j', hkj', hj'.trans inf_le_left, hj'.trans inf_le_right⟩
    · conv_lhs =>
        rw [isSupDense_completeSupIrred.eq_sSup
          (slantedDiaSigma (diaOfSubord r) (diaOfSubord r a ⊓ diaOfSubord r b))]
      refine sSup_le fun k hk ↦ ?_
      obtain ⟨i', hi', hki'⟩ := exists_supIrred_le_of_le_diaSigma ht hk.1 hk.2
      obtain ⟨i, hi_a, hi'i⟩ := exists_supIrred_le_of_le_diaSigma ht i'.2
        ((hi'.trans inf_le_left).trans (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) a).symm.le)
      obtain ⟨j, hj_b, hi'j⟩ := exists_supIrred_le_of_le_diaSigma ht i'.2
        ((hi'.trans inf_le_right).trans (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) b).symm.le)
      obtain ⟨j', hj'k, hij', hjj'⟩ := h i j ⟨k, hk.1⟩ i' hki' hi'i hi'j
      have hj'ab : j'.1 ≤ toCE (a ⊓ b) := by
        rw [toCE_inf]; exact le_inf (hij'.trans hi_a) (hjj'.trans hj_b)
      exact hj'k.trans ((slantedDiaSigma_mono _ hj'ab).trans
        (slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2) (a ⊓ b)).le)

/-- Proposition 6.11 (`prop: precontact space`): dual characterizations on the precontact space
`C_* = ((J^∞(A^δ), ⊑), R_{C^c})` of a precontact lattice `(A, C)`:
(i) `(NS)` iff `∀ j, R_{C^c}(j, j)`;
(ii) repaired `(SFN)` iff `∀ j, j ≤ ▷^π (κ j)` (i.e. `∀ m ∈ M^∞(A^δ), ¬ (▷^π m ≤ m)`);
(iii) repaired `(ALT)^▷` iff `∀ j k i, R_{C^c}(j, i) → R_{C^c}(k, i) → R_{C^c}(j, k)`;
(iv) repaired `(CMO)` iff `∀ k j i h, R_{C^c}(h, k) → subordSpaceSqsubset j h →
subordSpaceSqsubset i h → R_{C^c}(i, k) ∨ R_{C^c}(i, j)`.
(See `ErrataCounterexamples.lean` for counterexamples to the literal statements of (ii)–(iii);
item (iv) holds literally by `prop_6_11_iv_literal`.) -/
theorem prop_6_11_precontact_space {C : A → A → Prop} (hn : IsNormalPrecontact C) :
    (PrecontactNS C ↔ ∀ j, precontactSpaceRel C j j) ∧
    (PrecontactSFN C ↔ ∀ j : {j : CanonicalExtension A // CompleteSupIrred j},
      j.1 ≤ slantedRTrPi (rtrOfPrecontact C) (kappa j.1)) ∧
    (PrecontactALTRight C ↔ ∀ j k i,
      precontactSpaceRel C j i → precontactSpaceRel C k i → precontactSpaceRel C j k) ∧
    (PrecontactCMO C ↔ ∀ k j i h,
      precontactSpaceRel C h k → subordSpaceSqsubset j h → subordSpaceSqsubset i h →
      precontactSpaceRel C i k ∨ precontactSpaceRel C i j) := by
  have hanti : IsAntitonePrecontact C := ⟨hn.1.1.1, hn.2.1.1⟩
  have ht := (cor_4_2_2 ⟨hanti.1.1.1, hanti.2.1.1⟩ hanti.1.1.2 hanti.1.2).1
  have h46_3 := (lemma_4_6_3 hanti.1).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) (NS)
    rw [prop_5_3_1_v hanti]
    refine ⟨fun hns j ↦ ?_, fun h a ↦ ?_⟩
    · rw [precontactSpaceRel, le_kappa_iff_not_le j.2]
      intro hj_rtr
      have hjcl := isClosed_completeSupIrred j.2
      obtain ⟨b, c, hjb, hjc, hncb⟩ := (h46_3.2 j.1 j.1 hjcl hjcl).mp hj_rtr
      have hjbc : j.1 ≤ toCE (b ⊓ c) := by rw [toCE_inf]; exact le_inf hjb hjc
      have hnc_bc : ¬ C (b ⊓ c) (b ⊓ c) :=
        hanti.1.2 (hanti.1.1.2 hncb inf_le_right) inf_le_left
      have hbot : toCE (b ⊓ c) ≤ ⊥ :=
        (le_inf le_rfl ((lemma_4_1_2_i hnc_bc).1)).trans (hns (b ⊓ c))
      exact completeSupIrred_not_le_bot j.2 (hjbc.trans hbot)
    · conv_lhs => rw [isSupDense_completeSupIrred.eq_sSup (toCE a ⊓ rtrOfPrecontact C a)]
      refine sSup_le fun j hj ↦ ?_
      have hja : j ≤ toCE a := hj.2.trans inf_le_left
      have hjr : j ≤ slantedRTrPi (rtrOfPrecontact C) j :=
        (hj.2.trans inf_le_right).trans
          ((slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a).symm.trans_le
            (slantedRTrPi_anti _ hja))
      exact False.elim (((le_kappa_iff_not_le hj.1 _).mp (h ⟨j, hj.1⟩)) hjr)
  · -- (ii) repaired (SFN)
    rw [prop_5_3_1_vi hanti]
    refine ⟨fun hsfn j ↦ ?_, fun h a ↦ ?_⟩
    · by_contra hnot
      have hle_kap : slantedRTrPi (rtrOfPrecontact C) (kappa j.1) ≤ kappa j.1 :=
        (le_kappa_iff_not_le j.2 _).mpr hnot
      obtain ⟨i, hi_le, hir⟩ := exists_supIrred_le_of_rtrPi_le ht
        (completeInfIrred_kappa j.2) hle_kap
      have ho := isOpen_completeInfIrred (completeInfIrred_kappa j.2)
      have hicl := isClosed_completeSupIrred i.2
      obtain ⟨a', hia', ha'kap⟩ := (hicl.le_isOpen_iff_exists ho).mp hi_le
      have hrtr_le : rtrOfPrecontact C a' ≤ kappa j.1 :=
        (slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a').symm.trans_le
          ((slantedRTrPi_anti _ hia').trans hir)
      have htop_le : ⊤ ≤ kappa j.1 := (hsfn a').trans (sup_le ha'kap hrtr_le)
      exact completeInfIrred_not_top_le (completeInfIrred_kappa j.2) htop_le
    · conv_rhs => rw [isInfDense_completeInfIrred.eq_sInf (toCE a ⊔ rtrOfPrecontact C a)]
      refine le_sInf fun m hm_mem ↦ ?_
      let j := kappaOrderIso.symm ⟨m, hm_mem.1⟩
      have hjm : kappa j.1 = m :=
        congrArg Subtype.val (kappaOrderIso.apply_symm_apply ⟨m, hm_mem.1⟩)
      have ha_kap : toCE a ≤ kappa j.1 := hjm ▸ le_sup_left.trans hm_mem.2
      have hr_kap : rtrOfPrecontact C a ≤ kappa j.1 := hjm ▸ le_sup_right.trans hm_mem.2
      have hj_le : j.1 ≤ rtrOfPrecontact C a :=
        (h j).trans ((slantedRTrPi_anti _ ha_kap).trans
          (slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a).le)
      exact False.elim (((le_kappa_iff_not_le j.2 _).mp hr_kap) hj_le)
  · -- (iii) repaired (ALT)^▷
    rw [prop_5_3_5_i hanti.1]
    refine ⟨fun halt j k i hji hki ↦ ?_, fun h a ↦ ?_⟩
    · rw [precontactSpaceRel, le_kappa_iff_not_le k.2]
      intro hkj
      have hjcl := isClosed_completeSupIrred j.2
      have hkcl := isClosed_completeSupIrred k.2
      obtain ⟨b, a, hkb, hja, hnab⟩ := (h46_3.2 k.1 j.1 hkcl hjcl).mp hkj
      have hrtr_a : rtrOfPrecontact C a ≤ kappa i.1 :=
        (slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a).symm.trans_le
          ((slantedRTrPi_anti _ hja).trans hji)
      have hrtr_b : rtrOfPrecontact C b ≤ kappa i.1 :=
        (slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) b).symm.trans_le
          ((slantedRTrPi_anti _ hkb).trans hki)
      have hrr_a : slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a) ≤
          rtrOfPrecontact C b := by
        simpa only [slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) b] using
          slantedRTrPi_anti (rtrOfPrecontact C) ((lemma_4_1_2_i hnab).1)
      have htop_le : ⊤ ≤ kappa i.1 :=
        (halt a).trans (sup_le hrtr_a (hrr_a.trans hrtr_b))
      exact completeInfIrred_not_top_le (completeInfIrred_kappa i.2) htop_le
    · conv_rhs =>
        rw [isInfDense_completeInfIrred.eq_sInf
          (rtrOfPrecontact C a ⊔ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a))]
      refine le_sInf fun m hm_mem ↦ ?_
      let i := kappaOrderIso.symm ⟨m, hm_mem.1⟩
      have him : kappa i.1 = m :=
        congrArg Subtype.val (kappaOrderIso.apply_symm_apply ⟨m, hm_mem.1⟩)
      obtain ⟨j, hj_a, hji⟩ := exists_supIrred_le_of_rtrPi_le ht
        (completeInfIrred_kappa i.2)
        ((slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a).trans_le
          (him ▸ le_sup_left.trans hm_mem.2))
      obtain ⟨k, hk_ra, hki⟩ := exists_supIrred_le_of_rtrPi_le ht
        (completeInfIrred_kappa i.2) (him ▸ le_sup_right.trans hm_mem.2)
      have hjk : slantedRTrPi (rtrOfPrecontact C) j.1 ≤ kappa k.1 := h j k i hji hki
      have hk_rtr : k.1 ≤ slantedRTrPi (rtrOfPrecontact C) j.1 :=
        hk_ra.trans ((slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a).symm.trans_le
          (slantedRTrPi_anti _ hj_a))
      exact False.elim (((le_kappa_iff_not_le k.2 _).mp hjk) hk_rtr)
  · -- (iv) repaired (CMO)
    rw [prop_5_3_4_i hanti.1]
    refine ⟨fun hcmo k j i h hhk hjh hih ↦ ?_, fun h a ↦ ?_⟩
    · by_contra hnot
      rw [not_or] at hnot
      obtain ⟨hnik, hnij⟩ := hnot
      have hk_rtr : k.1 ≤ slantedRTrPi (rtrOfPrecontact C) i.1 :=
        not_not.mp fun h' ↦ hnik ((le_kappa_iff_not_le k.2 _).mpr h')
      have hj_rtr : j.1 ≤ slantedRTrPi (rtrOfPrecontact C) i.1 :=
        not_not.mp fun h' ↦ hnij ((le_kappa_iff_not_le j.2 _).mpr h')
      have hicl := isClosed_completeSupIrred i.2
      have hkcl := isClosed_completeSupIrred k.2
      have hjcl := isClosed_completeSupIrred j.2
      obtain ⟨b₁, a₁, hkb₁, hia₁, hna₁b₁⟩ := (h46_3.2 k.1 i.1 hkcl hicl).mp hk_rtr
      obtain ⟨c₁, a₂, hjc₁, hia₂, hna₂c₁⟩ := (h46_3.2 j.1 i.1 hjcl hicl).mp hj_rtr
      have ha_inf : i.1 ≤ toCE (a₁ ⊓ a₂) := by rw [toCE_inf]; exact le_inf hia₁ hia₂
      have hnb : ¬ C (a₁ ⊓ a₂) b₁ := hanti.1.1.2 hna₁b₁ inf_le_left
      have hnc : ¬ C (a₁ ⊓ a₂) c₁ := hanti.1.1.2 hna₂c₁ inf_le_right
      have hkb_le : k.1 ≤ rtrOfPrecontact C (a₁ ⊓ a₂) :=
        hkb₁.trans (lemma_4_1_2_i hnb).1
      have h_inf_le : h.1 ≤ toCE (a₁ ⊓ a₂) ⊓ rtrOfPrecontact C (a₁ ⊓ a₂) :=
        le_inf (hih.trans ha_inf) (hjh.trans (hjc₁.trans (lemma_4_1_2_i hnc).1))
      have hk_le_h : k.1 ≤ slantedRTrPi (rtrOfPrecontact C) h.1 :=
        hkb_le.trans ((hcmo (a₁ ⊓ a₂)).trans (slantedRTrPi_anti _ h_inf_le))
      exact ((le_kappa_iff_not_le k.2 _).mp hhk) hk_le_h
    · conv_lhs => rw [isSupDense_completeSupIrred.eq_sSup (rtrOfPrecontact C a)]
      refine sSup_le fun k hk ↦ ?_
      rw [lemma_2_5_2 ht, isSupDense_completeSupIrred.eq_sSup (toCE a ⊓ rtrOfPrecontact C a)]
      refine sSup_le fun h₀ hh ↦ ?_
      have hsup_a := isSupDense_completeSupIrred.eq_sSup (toCE a)
      have hha : h₀ ≤ sSup {x | x ∈ {y | CompleteSupIrred y} ∧ x ≤ toCE a} :=
        (hh.2.trans inf_le_left).trans hsup_a.le
      obtain ⟨i, hi, hhi⟩ := hh.1.completelyJoinPrime hha
      have hsup_ra := isSupDense_completeSupIrred.eq_sSup (rtrOfPrecontact C a)
      have hhra : h₀ ≤ sSup {x | x ∈ {y | CompleteSupIrred y} ∧ x ≤ rtrOfPrecontact C a} :=
        (hh.2.trans inf_le_right).trans hsup_ra.le
      obtain ⟨j, hj, hhj⟩ := hh.1.completelyJoinPrime hhra
      by_contra hnot
      have hhk : precontactSpaceRel C ⟨h₀, hh.1⟩ ⟨k, hk.1⟩ :=
        (precontactSpaceRel_iff_btrPi_kappa hn ⟨h₀, hh.1⟩ ⟨k, hk.1⟩).mpr
          ((le_kappa_iff_not_le hh.1 _).mpr hnot)
      rcases h ⟨k, hk.1⟩ ⟨j, hj.1⟩ ⟨i, hi.1⟩ ⟨h₀, hh.1⟩ hhk hhj hhi with hik | hij
      · have hk_le : k ≤ slantedRTrPi (rtrOfPrecontact C) i :=
          hk.2.trans ((slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a).symm.trans_le
            (slantedRTrPi_anti _ hi.2))
        exact ((le_kappa_iff_not_le hk.1 _).mp hik) hk_le
      · have hj_le : j ≤ slantedRTrPi (rtrOfPrecontact C) i :=
          hj.2.trans ((slantedRTrPi_toCE (lemma_4_3_9 hanti.1.1.2) a).symm.trans_le
            (slantedRTrPi_anti _ hi.2))
        exact ((le_kappa_iff_not_le hj.1 _).mp hij) hj_le

/-- Proposition 6.11(iv) (literal statement on precontact lattices): because `(SI)^▷` entails
`(CMO)` and `i ⊑ h` (`h ≤ i`) entails `κ(h) ≤ κ(i)`, both sides of the printed equivalence hold
on every precontact lattice `(A, C)`. -/
theorem prop_6_11_iv_literal {C : A → A → Prop} (hn : IsNormalPrecontact C) :
    PrecontactCMO C ↔ ∀ k j i h,
      precontactSpaceRel C k h → subordSpaceSqsubset j h → subordSpaceSqsubset i h →
      precontactSpaceRel C k i ∨ precontactSpaceRel C j i :=
  ⟨fun _ _ _ i h hkh _ hih ↦ Or.inl ((le_kappa_iff_not_le i.2 _).mpr fun hi ↦
      ((le_kappa_iff_not_le h.2 _).mp hkh) (hih.trans hi)),
    fun _ _ _ _ hab _ ↦ hn.1.1.1.1.2 hab inf_le_left⟩

end DualSpaces

end Papers.arxiv_2403_03148
