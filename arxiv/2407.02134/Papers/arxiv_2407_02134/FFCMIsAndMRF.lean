module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02134.HuTheorem
public import Papers.arxiv_2407_02134.Separoids
public import Papers.arxiv_2407_02134.FIndepAndDual

import Mathlib.Tactic.TFAE

/-!
# Full Conditional Mutual $CR$-Independences, $CR$-MRFs, and $CR$-Markov Chains

Formalization of Sections 4.4 and 4.5 (`def:f_fcmi`, `def:image_of_FCMIs`,
`lem:atoms_in_peculiar_set`, `pro:another_sum_formula`, `thm:FCMIs_characterization`,
`rem:remark_on_generality`, `def:type_II_atoms`, `lem:atoms_image_disconnected`,
`thm:mrf_characterization`, `cor:F_Markov_Chain_Charac`,
`cor:information_terms_markov_chains`) of Leon Lang, Clélia de Mulatier, Rick Quax, and
Patrick Forré, *Abstract Markov Random Fields* (`arXiv:2407.02134v1`,
DOI `10.46298/compositionality-8-1`).

## Main declarations

- `IsFFCMI`, `isFFCMI_def`, `isFFCMI_iff`.
- `condPartImage`, `condPartImage_def`, `mem_condPartImage_iff`.
- `condPartAtomSet`, `condPartAtomSet_def`, `mem_condPartAtomSet_iff`,
  `condPartAtomSet_eq`, `condPartImage_eq_iUnion`.
- `finsetIterCR_finsetProd_eq_sum`.
- `tfae_fFCMI`, `isFCMI_fIndep_iff_finsetIterCR`, `isFCMI_fIndep_iff_forall_sub`,
  `isFCMI_fIndep_iff_forall_atom`, `isFFCMI_iff_forall_atom`,
  `tfae_condMutIndep_finsetProd`.
- `IsDisconnectedAtom`, `isDisconnectedAtom_def`, `isDisconnectedAtom_iff`,
  `isDisconnectedAtom_iff_exists_not_reachable`, `isDisconnectedAtom_iff_not_preconnected`.
- `isDisconnectedAtom_of_mem_condPartImage`, `isFMRF_iff_forall_disconnectedAtom`.
- `IsIntervalFinset`, `isIntervalFinset_def`, `isIntervalFinset_iff`,
  `isIntervalFinset_iff_eq_Icc`, `isDisconnectedAtom_pathGraph_iff`.
- `isFMarkovChain_iff_non_interval`, `isFMarkovChain_finsetIterCR_eq_endpoints`,
  `isFMarkovChain_finsetIterCR_eq_endpoints_uncond`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `def:f_fcmi` (L1615–1625): `IsFFCMI`.
- `def:image_of_FCMIs` (L1627–1636): `condPartImage`.
- `lem:atoms_in_peculiar_set` (L1639–1667): `condPartAtomSet`, `condPartAtomSet_eq`,
  `condPartImage_eq_iUnion`.
- `pro:another_sum_formula` (L1677–1695): `finsetIterCR_finsetProd_eq_sum`.
- `thm:FCMIs_characterization` (L1716–1748): `tfae_fFCMI`, `isFCMI_fIndep_iff_*`,
  `isFFCMI_iff_forall_atom`.
- `rem:remark_on_generality` (L1764–1768): `tfae_condMutIndep_finsetProd`.
- `def:type_II_atoms` (L511–518): `IsDisconnectedAtom`, `isDisconnectedAtom_iff_*`.
- `lem:atoms_image_disconnected` (L1783–1799): `isDisconnectedAtom_of_mem_condPartImage`.
- `thm:mrf_characterization` (L778–788, L1805–1832): `isFMRF_iff_forall_disconnectedAtom`.
- `cor:F_Markov_Chain_Charac` (L1837–1850): `IsIntervalFinset`,
  `isDisconnectedAtom_pathGraph_iff`, `isFMarkovChain_iff_non_interval`.
- `cor:information_terms_markov_chains` (L1879–1899):
  `isFMarkovChain_finsetIterCR_eq_endpoints`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators

section FFCMI

section Definitions

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Full conditional mutual `F`-independence (`CR`-FCMI) induced by a conditional partition
`K` with `2 ≤ q` parts (`def:f_fcmi`). -/
def IsFFCMI {n q : ℕ} (F : M → G) (X : Fin n → M) (K : CondPartition n q) : Prop :=
  2 ≤ q ∧ IsFCMI (fIndep F) X K

/-- Definitional equality for `IsFFCMI`. -/
lemma isFFCMI_def {n q : ℕ} (F : M → G) (X : Fin n → M) (K : CondPartition n q) :
    IsFFCMI F X K = (2 ≤ q ∧ IsFCMI (fIndep F) X K) := rfl

/-- Characterization of `IsFFCMI`. -/
@[simp, grind =] lemma isFFCMI_iff {n q : ℕ} {F : M → G} {X : Fin n → M}
    {K : CondPartition n q} :
    IsFFCMI F X K ↔ 2 ≤ q ∧ IsFCMI (fIndep F) X K := Iff.rfl

end Definitions

/-- Image `IM(K)` of a conditional partition `K` in `Atom n` (`def:image_of_FCMIs`). -/
def condPartImage {n q : ℕ} (K : CondPartition n q) : Set (Atom n) :=
  { p : Atom n | ∃ (I : Finset (Fin q)) (W : Fin q → Finset (Fin n)),
      2 ≤ I.card ∧ (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ K.L i) ∧ p.supp = I.biUnion W }

/-- Definitional equality for `condPartImage`. -/
lemma condPartImage_def {n q : ℕ} (K : CondPartition n q) :
    condPartImage K =
      { p : Atom n | ∃ (I : Finset (Fin q)) (W : Fin q → Finset (Fin n)),
          2 ≤ I.card ∧ (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ K.L i) ∧ p.supp = I.biUnion W } := rfl

/-- Membership characterization for `condPartImage`. -/
@[simp, grind =] lemma mem_condPartImage_iff {n q : ℕ} {K : CondPartition n q} {p : Atom n} :
    p ∈ condPartImage K ↔
      ∃ (I : Finset (Fin q)) (W : Fin q → Finset (Fin n)),
        2 ≤ I.card ∧ (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ K.L i) ∧ p.supp = I.biUnion W := Iff.rfl

/-- Atom set `A_I = (⋂ i ∈ I, unionDisk (K.L i)) \ unionDisk (K.J ∪ (K.LUnion \ I.biUnion K.L))`
associated to a subset `I ⊆ Fin q` (`lem:atoms_in_peculiar_set`). -/
def condPartAtomSet {n q : ℕ} (K : CondPartition n q) (I : Finset (Fin q)) : Set (Atom n) :=
  (⋂ i ∈ I, unionDisk (K.L i)) \ unionDisk (K.J ∪ (K.LUnion \ I.biUnion K.L))

/-- Definitional equality for `condPartAtomSet`. -/
lemma condPartAtomSet_def {n q : ℕ} (K : CondPartition n q) (I : Finset (Fin q)) :
    condPartAtomSet K I =
      (⋂ i ∈ I, unionDisk (K.L i)) \ unionDisk (K.J ∪ (K.LUnion \ I.biUnion K.L)) := rfl

/-- Membership characterization for `condPartAtomSet`. -/
@[simp, grind =] lemma mem_condPartAtomSet_iff {n q : ℕ} {K : CondPartition n q}
    {I : Finset (Fin q)} {p : Atom n} :
    p ∈ condPartAtomSet K I ↔
      (∀ i ∈ I, p ∈ unionDisk (K.L i)) ∧
        p ∉ unionDisk (K.J ∪ (K.LUnion \ I.biUnion K.L)) := by
  simp only [condPartAtomSet_def, Set.mem_sdiff, Set.mem_iInter]

/-- Characterization of `condPartAtomSet K I` as atoms supported on unions `I.biUnion W` of
nonempty subsets `W i ⊆ K.L i` (`lem:atoms_in_peculiar_set`). -/
theorem condPartAtomSet_eq {n q : ℕ} (K : CondPartition n q) (I : Finset (Fin q)) :
    condPartAtomSet K I =
      { p : Atom n | ∃ W : Fin q → Finset (Fin n),
          (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ K.L i) ∧ p.supp = I.biUnion W } := by
  ext p
  rw [mem_condPartAtomSet_iff]
  simp only [Set.mem_ofPred_eq, mem_unionDisk_iff, not_exists, not_and]
  constructor
  · rintro ⟨hmem, hnot⟩
    refine ⟨fun i ↦ p.supp ∩ K.L i, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨l, hlL, hlp⟩ := hmem i hi
      exact ⟨⟨l, Finset.mem_inter.mpr ⟨hlp, hlL⟩⟩, Finset.inter_subset_right⟩
    · ext l
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hlp
        have hlU : l ∈ K.J ∪ K.LUnion := K.union_LUnion_eq_univ ▸ Finset.mem_univ l
        rcases Finset.mem_union.mp hlU with hlJ | hlL
        · exact absurd hlp (hnot l (Finset.mem_union_left _ hlJ))
        · have hlI : l ∈ I.biUnion K.L := by
            by_contra hnlI
            exact hnot l (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlL, hnlI⟩)) hlp
          obtain ⟨i, hiI, hli⟩ := Finset.mem_biUnion.mp hlI
          exact ⟨i, hiI, hlp, hli⟩
      · rintro ⟨_, _, hlp, _⟩
        exact hlp
  · rintro ⟨W, hW, hsupp⟩
    refine ⟨fun i hi ↦ ?_, fun l hl hlp ↦ ?_⟩
    · obtain ⟨w, hw⟩ := (hW i hi).1
      exact ⟨w, (hW i hi).2 hw, hsupp ▸ Finset.mem_biUnion.mpr ⟨i, hi, hw⟩⟩
    · rw [hsupp] at hlp
      obtain ⟨i, hiI, hli⟩ := Finset.mem_biUnion.mp hlp
      have hlLi : l ∈ K.L i := (hW i hiI).2 hli
      have hlLU : l ∈ K.LUnion :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hlLi⟩
      rcases Finset.mem_union.mp hl with hlJ | hlDiff
      · exact Finset.disjoint_left.mp K.disjoint_J_LUnion hlJ hlLU
      · exact (Finset.mem_sdiff.mp hlDiff).2 (Finset.mem_biUnion.mpr ⟨i, hiI, hlLi⟩)

/-- Decomposition of `condPartImage K` as the union of `condPartAtomSet K I` over all
`I : Finset (Fin q)` with `2 ≤ I.card` (`lem:atoms_in_peculiar_set`). -/
theorem condPartImage_eq_iUnion {n q : ℕ} (K : CondPartition n q) :
    condPartImage K =
      ⋃ I ∈ Finset.univ.filter (fun I : Finset (Fin q) ↦ 2 ≤ I.card),
        condPartAtomSet K I := by
  ext p
  simp only [mem_condPartImage_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, exists_prop]
  constructor
  · rintro ⟨I, W, hI, hW, hsupp⟩
    refine ⟨I, hI, ?_⟩
    rw [condPartAtomSet_eq K I]
    exact ⟨W, hW, hsupp⟩
  · rintro ⟨I, hI, hp⟩
    rw [condPartAtomSet_eq K I] at hp
    obtain ⟨W, hW, hsupp⟩ := hp
    exact ⟨I, W, hI, hW, hsupp⟩

section ReindexingHelpers

private lemma orderIso_fin_lt_eq {α : Type*} [LinearOrder α] {k : ℕ}
    (f g : Fin k ≃o α) (hnot : ∃ j : Fin k, f j ≠ g j) :
    ∃ j : Fin k, (∀ j' : Fin k, j' < j → f j' = g j') ∧ f j ≠ g j := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ f j ≠ g j
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hnot
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.min' hS, fun j' hj' ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
  by_contra hne
  exact absurd (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hne⟩))
    (not_le_of_gt hj')

private lemma orderIso_fin_min_not_lt {α : Type*} [LinearOrder α] {k : ℕ}
    (f g : Fin k ≃o α) {j : Fin k} (hmin : ∀ j' : Fin k, j' < j → f j' = g j') :
    ¬ f j < g j := by
  intro hlt
  let j' := g.symm (f j)
  have hgj' : g j' = f j := g.apply_symm_apply (f j)
  have hj'_lt : j' < j := g.lt_iff_lt.mp (hgj'.symm ▸ hlt)
  have heq := (hmin j' hj'_lt).trans hgj'
  exact hj'_lt.ne (f.injective heq)

private lemma orderIso_fin_unique {α : Type*} [LinearOrder α] {k : ℕ} (f g : Fin k ≃o α) :
    f = g := by
  by_contra hne
  obtain ⟨j, hmin, hj⟩ := orderIso_fin_lt_eq f g (DFunLike.ne_iff.mp hne)
  rcases lt_trichotomy (f j) (g j) with hlt | heq | hgt
  · exact orderIso_fin_min_not_lt f g hmin hlt
  · exact hj heq
  · exact orderIso_fin_min_not_lt g f (fun j' hj' ↦ (hmin j' hj').symm) hgt

private lemma iterCR_congr_eq {M G : Type*} [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] {F : M → G} {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (Y₁ : Fin (q₁ + 1) → M) (Y₂ : Fin (q₂ + 1) → M)
    (hY : ∀ j : Fin (q₁ + 1), Y₁ j = Y₂ ⟨j.val, by omega⟩) :
    iterCR F Y₁ = iterCR F Y₂ := by
  subst hq
  congr 1
  funext j
  exact hY j

private lemma finsetIterCR_congr_orderIso {m n : ℕ} {M G : Type*} [CommMonoid M]
    [AddCommGroup G] [DistribMulAction M G] (F : M → G) (X' : Fin m → M) (X : Fin n → M)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (hA : A.Nonempty) (hB : B.Nonempty)
    (f : A ≃o B) (hX : ∀ a : A, X' a.1 = X (f a).1) :
    finsetIterCR F X' A hA = finsetIterCR F X B hB := by
  have hcard : A.card = B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr f.toEquiv
  let eA := A.orderIsoOfFin (Nat.sub_add_cancel hA.card_pos).symm
  let eB := B.orderIsoOfFin (Nat.sub_add_cancel hB.card_pos).symm
  let finIso : Fin (A.card - 1 + 1) ≃o Fin (B.card - 1 + 1) :=
    { toFun := fun k ↦ ⟨k.val, by omega⟩
      invFun := fun k ↦ ⟨k.val, by omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := Iff.rfl }
  have hiso : finIso.trans eB = eA.trans f := orderIso_fin_unique _ _
  rw [finsetIterCR_def, finsetIterCR_def]
  refine iterCR_congr_eq (by omega) _ _ fun j ↦ ?_
  have heq := congrArg (fun g : Fin (A.card - 1 + 1) ≃o B ↦ (g j).1) hiso
  dsimp only [OrderIso.trans_apply, finIso] at heq
  exact (hX (eA j)).trans (congrArg X heq.symm)

private lemma filter_orderIso_mem_eq_prod {m n : ℕ} {M : Type*} [CommMonoid M]
    {S : Finset (Fin n)} (e : Fin m ≃o S) (X : Fin n → M) {T : Finset (Fin n)} (hTS : T ⊆ S) :
    finsetProd (fun k ↦ X (e k).1) (Finset.univ.filter fun k ↦ (e k).1 ∈ T) =
      finsetProd X T := by
  simp only [finsetProd_def]
  refine Finset.prod_bij (fun k _ ↦ (e k).1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    exact (Finset.mem_filter.mp hk).2
  · intro k₁ _ k₂ _ h
    exact e.injective (Subtype.ext h)
  · intro x hx
    refine ⟨e.symm ⟨x, hTS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa using hx
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hTS hx⟩)

private def filter_orderIso_subset {m n : ℕ} {S : Finset (Fin n)} (e : Fin m ≃o S)
    {T : Finset (Fin n)} (hTS : T ⊆ S) :
    ↥(Finset.univ.filter fun k : Fin m ↦ (e k).1 ∈ T) ≃o ↥T where
  toFun k := ⟨(e k.1).1, (Finset.mem_filter.mp k.2).2⟩
  invFun x := ⟨e.symm ⟨x.1, hTS x.2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  left_inv k := Subtype.ext (by simp only [Subtype.coe_eta, OrderIso.symm_apply_apply])
  right_inv := fun x ↦ Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x.1, hTS x.2⟩))
  map_rel_iff' := by
    intro a b
    change (e a.1).1 ≤ (e b.1).1 ↔ a.1 ≤ b.1
    exact Subtype.coe_le_coe.trans e.le_iff_le

end ReindexingHelpers

section Characterization

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Expansion of an interaction term of block products `finsetProd X (L i)` as a sum over
nonempty sub-tuples `W i ⊆ L i` (`pro:another_sum_formula`). -/
theorem finsetIterCR_finsetProd_eq_sum {n q : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M)
    (L : Fin q → Finset (Fin n)) (hL : Pairwise fun i j ↦ Disjoint (L i) (L j))
    (I : Finset (Fin q)) (hI : I.Nonempty) :
    finsetIterCR F (fun i ↦ finsetProd X (L i)) I hI =
      ∑ W ∈ Finset.univ.filter (fun W : Fin q → Finset (Fin n) ↦
          (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ L i) ∧ (∀ i ∉ I, W i = ∅)),
        finsetProd X (I.biUnion L \ I.biUnion W) •
          (if hW : (I.biUnion W).Nonempty then finsetIterCR F X (I.biUnion W) hW else 0) := by
  classical
  let S : Finset (Fin n) := I.biUnion L
  let m : ℕ := S.card
  let e : Fin m ≃o S := S.orderIsoOfFin rfl
  let X' : Fin m → M := fun k ↦ X (e k).1
  let L' : Fin q → Finset (Fin m) := fun i ↦ Finset.univ.filter fun k ↦ (e k).1 ∈ L i
  have hL_sub : ∀ i ∈ I, L i ⊆ S := fun i hi ↦ Finset.subset_biUnion_of_mem L hi
  have hprod_L : ∀ i ∈ I, finsetProd X' (L' i) = finsetProd X (L i) := fun i hi ↦
    filter_orderIso_mem_eq_prod e X (hL_sub i hi)
  let k₀ : ℕ := I.card - 1
  have hk₀ : k₀ + 1 = I.card := Nat.sub_add_cancel hI.card_pos
  let eI : Fin (k₀ + 1) ≃o I := I.orderIsoOfFin hk₀.symm
  let Lseq : Fin (k₀ + 1) → Finset (Fin m) := fun r ↦ L' (eI r).1
  let A' : Set (Atom m) := ⋂ i ∈ I, unionDisk (L' i)
  have hA'_inter : (⋂ r, unionDisk (Lseq r)) \ unionDisk (∅ : Finset (Fin m)) = A' := by
    rw [unionDisk_empty, Set.sdiff_empty]
    ext p
    simp only [A', Lseq, Set.mem_iInter]
    refine ⟨fun h i hi ↦ ?_, fun h r ↦ h (eI r).1 (eI r).2⟩
    have hp := h (eI.symm ⟨i, hi⟩)
    rwa [congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)] at hp
  have hLHS : finsetIterCR F (fun i ↦ finsetProd X (L i)) I hI = huMeasure F X' A' := by
    have hhu := huMeasure_eq_iterCR hF hidem X' (∅ : Finset (Fin m)) Lseq
    rw [hA'_inter, finsetProd_empty, one_smul] at hhu
    rw [hhu, finsetIterCR_def]
    refine iterCR_congr_eq rfl _ _ fun r ↦ ?_
    exact (hprod_L (eI r).1 (eI r).2).symm
  rw [hLHS, huMeasure_eq_sum_atoms F X' A']
  let FW : Finset (Fin q → Finset (Fin n)) := Finset.univ.filter fun W ↦
    (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ L i) ∧ (∀ i ∉ I, W i = ∅)
  let suppW : (Fin q → Finset (Fin n)) → Finset (Fin m) := fun W ↦
    Finset.univ.filter fun k ↦ (e k).1 ∈ I.biUnion W
  have hW_ne : ∀ W ∈ FW, (I.biUnion W).Nonempty := by
    intro W hW
    obtain ⟨i₀, hi₀⟩ := hI
    obtain ⟨w, hw⟩ := ((Finset.mem_filter.mp hW).2.1 i₀ hi₀).1
    exact ⟨w, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hw⟩⟩
  have hW_sub : ∀ W ∈ FW, I.biUnion W ⊆ S := by
    intro W hW x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hL_sub i hi (((Finset.mem_filter.mp hW).2.1 i hi).2 hxi)
  have hsupp_ne : ∀ W ∈ FW, (suppW W).Nonempty := by
    intro W hW
    obtain ⟨w, hw⟩ := hW_ne W hW
    refine ⟨e.symm ⟨w, hW_sub W hW hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using hw
  refine (Finset.sum_bij (fun W hW ↦ (⟨suppW W, hsupp_ne W hW⟩ : Atom m))
    ?_ ?_ ?_ ?_).symm
  · intro W hW
    rw [Set.Finite.mem_toFinset]
    simp only [A', Set.mem_iInter, mem_unionDisk_iff]
    intro i hi
    obtain ⟨w, hw⟩ := ((Finset.mem_filter.mp hW).2.1 i hi).1
    have hwL : w ∈ L i := ((Finset.mem_filter.mp hW).2.1 i hi).2 hw
    have hwS : w ∈ S := hL_sub i hi hwL
    refine ⟨e.symm ⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · simpa using hwL
    · simpa using Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
  · intro W₁ h₁ W₂ h₂ hEq
    have hsuppEq : suppW W₁ = suppW W₂ := congrArg Atom.supp hEq
    have hbiEq : I.biUnion W₁ = I.biUnion W₂ := by
      ext x
      constructor
      · intro hx
        have hk : e.symm ⟨x, hW_sub W₁ h₁ hx⟩ ∈ suppW W₁ := by
          simp only [suppW, Finset.mem_filter, Finset.mem_univ, true_and,
            OrderIso.apply_symm_apply]
          exact hx
        rw [hsuppEq] at hk
        simpa [suppW] using hk
      · intro hx
        have hk : e.symm ⟨x, hW_sub W₂ h₂ hx⟩ ∈ suppW W₂ := by
          simp only [suppW, Finset.mem_filter, Finset.mem_univ, true_and,
            OrderIso.apply_symm_apply]
          exact hx
        rw [← hsuppEq] at hk
        simpa [suppW] using hk
    funext i
    by_cases hi : i ∈ I
    · have hrec : ∀ W ∈ FW, W i = (I.biUnion W) ∩ L i := by
        intro W hW
        ext x
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        constructor
        · intro hx
          exact ⟨⟨i, hi, hx⟩, ((Finset.mem_filter.mp hW).2.1 i hi).2 hx⟩
        · rintro ⟨⟨j, hj, hxj⟩, hxLi⟩
          rcases eq_or_ne j i with rfl | hne
          · exact hxj
          · exfalso
            exact Finset.disjoint_left.mp (hL hne)
              (((Finset.mem_filter.mp hW).2.1 j hj).2 hxj) hxLi
      rw [hrec W₁ h₁, hbiEq, ← hrec W₂ h₂]
    · exact ((Finset.mem_filter.mp h₁).2.2 i hi).trans
        ((Finset.mem_filter.mp h₂).2.2 i hi).symm
  · intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    simp only [A', Set.mem_iInter, mem_unionDisk_iff] at hp
    let W : Fin q → Finset (Fin n) := fun i ↦
      if i ∈ I then (p.supp.image fun k ↦ (e k).1) ∩ L i else ∅
    have hWF : W ∈ FW := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only [W]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        obtain ⟨k, hkL, hkp⟩ := hp i hi
        refine ⟨⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hkp,
          (Finset.mem_filter.mp hkL).2⟩⟩, Finset.inter_subset_right⟩
      · dsimp only [W]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hbi : I.biUnion W = p.supp.image fun k ↦ (e k).1 := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, hxi⟩
        dsimp only [W] at hxi
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hxi
        exact Finset.mem_image.mp (Finset.mem_inter.mp hxi).1
      · rintro ⟨k, hkp, rfl⟩
        have hxS : (e k).1 ∈ S := (e k).2
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxS
        refine ⟨i, hi, ?_⟩
        dsimp only [W]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hkp, hxi⟩
    refine ⟨W, hWF, Atom.ext ?_⟩
    ext k
    simp only [suppW, Finset.mem_filter, Finset.mem_univ, true_and, hbi, Finset.mem_image]
    exact ⟨fun ⟨k', hk', heq⟩ ↦ (e.injective (Subtype.ext heq)) ▸ hk',
      fun hk ↦ ⟨k, hk, rfl⟩⟩
  · intro W hW
    let p : Atom m := ⟨suppW W, hsupp_ne W hW⟩
    have hp_eq : huMeasure F X' {p} =
        finsetProd X' (Finset.univ \ p.supp) • finsetIterCR F X' p.supp p.nonempty :=
      huMeasure_singleton_atom hF hidem X' p
    have hsdiff_eq : Finset.univ \ p.supp =
        Finset.univ.filter fun k : Fin m ↦ (e k).1 ∈ S \ I.biUnion W := by
      ext k
      simp only [p, suppW, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        (e k).2]
    have hprod_eq : finsetProd X' (Finset.univ \ p.supp) = finsetProd X (S \ I.biUnion W) := by
      rw [hsdiff_eq]
      exact filter_orderIso_mem_eq_prod e X Finset.sdiff_subset
    have hW_ne' : (I.biUnion W).Nonempty := hW_ne W hW
    have hiter_eq : finsetIterCR F X' p.supp p.nonempty =
        finsetIterCR F X (I.biUnion W) hW_ne' :=
      finsetIterCR_congr_orderIso F X' X p.supp (I.biUnion W) p.nonempty hW_ne'
        (filter_orderIso_subset e (hW_sub W hW)) fun _ ↦ rfl
    rw [hp_eq, hprod_eq, hiter_eq]
    split_ifs
    rfl

private lemma sdiff_biUnion_eq_LUnion_sdiff {n q : ℕ} (K : CondPartition n q)
    (I : Finset (Fin q)) :
    (Finset.univ \ I).biUnion K.L = K.LUnion \ I.biUnion K.L := by
  ext x
  rw [CondPartition.LUnion_def]
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
    not_exists, not_and]
  constructor
  · rintro ⟨i, hiI, hxi⟩
    refine ⟨⟨i, hxi⟩, fun j hjI hxj ↦ ?_⟩
    exact Finset.disjoint_left.mp (K.disjoint_L (ne_of_mem_of_not_mem hjI hiI)) hxj hxi
  · rintro ⟨⟨i, hxi⟩, hnot⟩
    exact ⟨i, fun hiI ↦ hnot i hiI hxi, hxi⟩

private lemma union_sdiff_biUnion_eq {n q : ℕ} (K : CondPartition n q)
    (I : Finset (Fin q)) (W : Fin q → Finset (Fin n)) (hW : ∀ i ∈ I, W i ⊆ K.L i) :
    (K.J ∪ (K.LUnion \ I.biUnion K.L)) ∪ (I.biUnion K.L \ I.biUnion W) =
      K.J ∪ (K.LUnion \ I.biUnion W) := by
  have hsub1 : I.biUnion W ⊆ I.biUnion K.L := Finset.biUnion_mono hW
  have hsub2 : I.biUnion K.L ⊆ K.LUnion :=
    Finset.biUnion_subset_biUnion_of_subset_left K.L (Finset.subset_univ I)
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ((hxJ | ⟨hxL, hxI⟩) | ⟨hxI, hxW⟩)
    · exact Or.inl hxJ
    · exact Or.inr ⟨hxL, fun hx ↦ hxI (hsub1 hx)⟩
    · exact Or.inr ⟨hsub2 hxI, hxW⟩
  · rintro (hxJ | ⟨hxL, hxW⟩)
    · exact Or.inl (Or.inl hxJ)
    · by_cases hxI : x ∈ I.biUnion K.L
      · exact Or.inr ⟨hxI, hxW⟩
      · exact Or.inl (Or.inr ⟨hxL, hxI⟩)

private lemma univ_sdiff_biUnion_eq {n q : ℕ} (K : CondPartition n q)
    (I : Finset (Fin q)) (W : Fin q → Finset (Fin n)) (hW : ∀ i ∈ I, W i ⊆ K.L i) :
    Finset.univ \ I.biUnion W = K.J ∪ (K.LUnion \ I.biUnion W) := by
  have hsub : I.biUnion W ⊆ K.LUnion :=
    (Finset.biUnion_mono hW).trans
      (Finset.biUnion_subset_biUnion_of_subset_left K.L (Finset.subset_univ I))
  ext x
  have hxU := K.union_LUnion_eq_univ ▸ Finset.mem_univ x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hxU ⊢
  constructor
  · intro hxW
    rcases hxU with hxJ | hxL
    · exact Or.inl hxJ
    · exact Or.inr ⟨hxL, hxW⟩
  · rintro (hxJ | ⟨_, hxW⟩)
    · exact fun hx ↦ Finset.disjoint_left.mp K.disjoint_J_LUnion hxJ (hsub hx)
    · exact hxW

/-- Four-way characterization of `IsFCMI (fIndep F) X K` for any conditional partition `K`
(`thm:FCMIs_characterization`). -/
theorem tfae_fFCMI {n q : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (K : CondPartition n q) :
    List.TFAE [
      IsFCMI (fIndep F) X K,
      ∀ (I : Finset (Fin q)) (hI : 2 ≤ I.card),
        finsetProd X (K.J ∪ (K.LUnion \ I.biUnion K.L)) •
          finsetIterCR F (fun i ↦ finsetProd X (K.L i)) I (Finset.card_pos.mp (by omega)) = 0,
      ∀ (I : Finset (Fin q)), 2 ≤ I.card → ∀ (W : Fin q → Finset (Fin n)),
        (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ K.L i) → ∀ hW : (I.biUnion W).Nonempty,
          finsetProd X (K.J ∪ (K.LUnion \ I.biUnion W)) •
            finsetIterCR F X (I.biUnion W) hW = 0,
      ∀ p ∈ condPartImage K, huMeasure F X {p} = 0
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [isFCMI_iff, ← isFCondMutIndep_iff, isFCondMutIndep_iff_finsetIterCR hF hidem]
    refine forall₂_congr fun I _ ↦ ?_
    rw [finsetProd_def (fun i ↦ finsetProd X (K.L i)), ← finsetProd_biUnion hidem,
      ← finsetProd_union hidem, sdiff_biUnion_eq_LUnion_sdiff]
  tfae_have 3 → 2 := by
    intro h3 I hI
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    rw [finsetIterCR_finsetProd_eq_sum hF hidem X K.L K.disjoint_L I hIne, Finset.smul_sum]
    refine Finset.sum_eq_zero fun W hW ↦ ?_
    obtain ⟨hWi, _⟩ := (Finset.mem_filter.mp hW).2
    obtain ⟨i₀, hi₀⟩ := hIne
    obtain ⟨w, hw⟩ := (hWi i₀ hi₀).1
    have hWne : (I.biUnion W).Nonempty := ⟨w, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hw⟩⟩
    split_ifs
    rw [← mul_smul, ← finsetProd_union hidem,
      union_sdiff_biUnion_eq K I W fun i hi ↦ (hWi i hi).2]
    exact h3 I hI W hWi hWne
  tfae_have 3 → 4 := by
    intro h3 p hp
    obtain ⟨I, W, hI, hW, hsupp⟩ := mem_condPartImage_iff.mp hp
    rw [huMeasure_singleton_atom hF hidem X p]
    have hWne : (I.biUnion W).Nonempty := hsupp ▸ p.nonempty
    have hsdiff : Finset.univ \ p.supp = K.J ∪ (K.LUnion \ I.biUnion W) := by
      rw [hsupp]
      exact univ_sdiff_biUnion_eq K I W fun i hi ↦ (hW i hi).2
    have hiter : finsetIterCR F X p.supp p.nonempty = finsetIterCR F X (I.biUnion W) hWne := by
      simp only [hsupp]
    rw [hsdiff, hiter]
    exact h3 I hI W hW hWne
  tfae_have 4 → 3 := by
    intro h4 I hI W hW hWne
    let p : Atom n := ⟨I.biUnion W, hWne⟩
    have hp : p ∈ condPartImage K := mem_condPartImage_iff.mpr ⟨I, W, hI, hW, rfl⟩
    have hzero := h4 p hp
    rw [huMeasure_singleton_atom hF hidem X p] at hzero
    have hsdiff : Finset.univ \ p.supp = K.J ∪ (K.LUnion \ I.biUnion W) :=
      univ_sdiff_biUnion_eq K I W fun i hi ↦ (hW i hi).2
    rwa [hsdiff] at hzero
  tfae_have 2 → 4 := by
    intro h2 p hp
    rw [condPartImage_eq_iUnion K, Set.mem_iUnion₂] at hp
    obtain ⟨I, hIf, hpI⟩ := hp
    have hI : 2 ≤ I.card := (Finset.mem_filter.mp hIf).2
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    let k₀ : ℕ := I.card - 1
    let eI : Fin (k₀ + 1) ≃o I := I.orderIsoOfFin (Nat.sub_add_cancel hIne.card_pos).symm
    let Lseq : Fin (k₀ + 1) → Finset (Fin n) := fun r ↦ K.L (eI r).1
    have hinter : (⋂ r, unionDisk (Lseq r)) = ⋂ i ∈ I, unionDisk (K.L i) := by
      ext x
      simp only [Lseq, Set.mem_iInter]
      refine ⟨fun h i hi ↦ ?_, fun h r ↦ h (eI r).1 (eI r).2⟩
      have hx := h (eI.symm ⟨i, hi⟩)
      rwa [congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)] at hx
    have hmeas : huMeasure F X (condPartAtomSet K I) = 0 := by
      rw [condPartAtomSet_def, ← hinter, huMeasure_eq_iterCR hF hidem X _ Lseq]
      exact h2 I hI
    exact (subset_determination hF hidem X hmeas).1 p hpI
  tfae_finish

/-- Equivalence between `IsFCMI (fIndep F) X K` and vanishing of `≥ 2`-order conditional
block-product `finsetIterCR` terms. -/
theorem isFCMI_fIndep_iff_finsetIterCR {n q : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (K : CondPartition n q) :
    IsFCMI (fIndep F) X K ↔
      ∀ (I : Finset (Fin q)) (hI : 2 ≤ I.card),
        finsetProd X (K.J ∪ (K.LUnion \ I.biUnion K.L)) •
          finsetIterCR F (fun i ↦ finsetProd X (K.L i)) I (Finset.card_pos.mp (by omega)) = 0 :=
  (tfae_fFCMI hF hidem X K).out 1 2

/-- Equivalence between `IsFCMI (fIndep F) X K` and vanishing of conditional `finsetIterCR`
terms over all nonempty sub-selections `W i ⊆ K.L i`. -/
theorem isFCMI_fIndep_iff_forall_sub {n q : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (K : CondPartition n q) :
    IsFCMI (fIndep F) X K ↔
      ∀ (I : Finset (Fin q)), 2 ≤ I.card → ∀ (W : Fin q → Finset (Fin n)),
        (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ K.L i) → ∀ hW : (I.biUnion W).Nonempty,
          finsetProd X (K.J ∪ (K.LUnion \ I.biUnion W)) •
            finsetIterCR F X (I.biUnion W) hW = 0 :=
  (tfae_fFCMI hF hidem X K).out 1 3

/-- Equivalence between `IsFCMI (fIndep F) X K` and vanishing of `huMeasure F X` on all atoms
in `condPartImage K`. -/
theorem isFCMI_fIndep_iff_forall_atom {n q : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (K : CondPartition n q) :
    IsFCMI (fIndep F) X K ↔ ∀ p ∈ condPartImage K, huMeasure F X {p} = 0 :=
  (tfae_fFCMI hF hidem X K).out 1 4

/-- Characterization of `IsFFCMI F X K` in terms of `huMeasure` vanishing on `condPartImage K`
(`thm:FCMIs_characterization`). -/
theorem isFFCMI_iff_forall_atom {n q : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (K : CondPartition n q)
    (hq : 2 ≤ q) :
    IsFFCMI F X K ↔ ∀ p ∈ condPartImage K, huMeasure F X {p} = 0 := by
  rw [isFFCMI_iff, isFCMI_fIndep_iff_forall_atom hF hidem X K]
  exact and_iff_right hq

/-- Equivalence of properties 1–3 of `tfae_fFCMI` without the fullness condition
`J ∪ LUnion = Finset.univ` (`rem:remark_on_generality`). -/
theorem tfae_condMutIndep_finsetProd {n q : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (J : Finset (Fin n))
    (L : Fin q → Finset (Fin n)) (hL : Pairwise fun i j ↦ Disjoint (L i) (L j))
    (hJL : ∀ i : Fin q, Disjoint J (L i)) :
    List.TFAE [
      IsFCondMutIndep F (fun i ↦ finsetProd X (L i)) (finsetProd X J),
      ∀ (I : Finset (Fin q)) (hI : 2 ≤ I.card),
        finsetProd X (J ∪ (Finset.univ.biUnion L \ I.biUnion L)) •
          finsetIterCR F (fun i ↦ finsetProd X (L i)) I (Finset.card_pos.mp (by omega)) = 0,
      ∀ (I : Finset (Fin q)), 2 ≤ I.card → ∀ (W : Fin q → Finset (Fin n)),
        (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ L i) → ∀ hW : (I.biUnion W).Nonempty,
          finsetProd X (J ∪ (Finset.univ.biUnion L \ I.biUnion W)) •
            finsetIterCR F X (I.biUnion W) hW = 0
    ] := by
  classical
  let S : Finset (Fin n) := J ∪ Finset.univ.biUnion L
  let n' : ℕ := S.card
  let e : Fin n' ≃o S := S.orderIsoOfFin rfl
  let X' : Fin n' → M := fun k ↦ X (e k).1
  let K' : CondPartition n' q :=
    { J := Finset.univ.filter fun k ↦ (e k).1 ∈ J
      L := fun i ↦ Finset.univ.filter fun k ↦ (e k).1 ∈ L i
      disjoint_L := fun i j hij ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        exact Finset.disjoint_left.mp (hL hij)
          (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
      disjoint_J_L := fun i ↦ by
        rw [Finset.disjoint_left]
        intro k hkJ hkL
        exact Finset.disjoint_left.mp (hJL i)
          (Finset.mem_filter.mp hkJ).2 (Finset.mem_filter.mp hkL).2
      union_eq_univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, iff_true]
        simpa [Finset.mem_biUnion] using Finset.mem_union.mp (e k).2 }
  have hJ_sub : J ⊆ S := Finset.subset_union_left
  have hL_sub : ∀ i : Fin q, L i ⊆ S := fun i ↦
    (Finset.subset_biUnion_of_mem L (Finset.mem_univ i)).trans Finset.subset_union_right
  have hJ_prod : finsetProd X' K'.J = finsetProd X J :=
    filter_orderIso_mem_eq_prod e X hJ_sub
  have hL_prod : ∀ i : Fin q, finsetProd X' (K'.L i) = finsetProd X (L i) := fun i ↦
    filter_orderIso_mem_eq_prod e X (hL_sub i)
  have hK'L_bi : ∀ I : Finset (Fin q),
      I.biUnion K'.L = Finset.univ.filter fun k : Fin n' ↦ (e k).1 ∈ I.biUnion L := fun I ↦ by
    ext k
    simp only [K', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  have hK'L_U : K'.LUnion = Finset.univ.filter fun k : Fin n' ↦ (e k).1 ∈ Finset.univ.biUnion L :=
    hK'L_bi Finset.univ
  have ht := tfae_fFCMI hF hidem X' K'
  have h1 : IsFCMI (fIndep F) X' K' ↔
      IsFCondMutIndep F (fun i ↦ finsetProd X (L i)) (finsetProd X J) := by
    simp only [isFCMI_iff, isFCondMutIndep_iff, hJ_prod, hL_prod]
  have h2 : (∀ (I : Finset (Fin q)) (hI : 2 ≤ I.card),
      finsetProd X' (K'.J ∪ (K'.LUnion \ I.biUnion K'.L)) •
        finsetIterCR F (fun i ↦ finsetProd X' (K'.L i)) I (Finset.card_pos.mp (by omega)) = 0) ↔
      (∀ (I : Finset (Fin q)) (hI : 2 ≤ I.card),
        finsetProd X (J ∪ (Finset.univ.biUnion L \ I.biUnion L)) •
          finsetIterCR F (fun i ↦ finsetProd X (L i)) I (Finset.card_pos.mp (by omega)) = 0) := by
    refine forall₂_congr fun I _ ↦ ?_
    have hfilt : K'.J ∪ (K'.LUnion \ I.biUnion K'.L) =
        Finset.univ.filter fun k : Fin n' ↦
          (e k).1 ∈ J ∪ (Finset.univ.biUnion L \ I.biUnion L) := by
      ext k
      simp only [K', hK'L_U, hK'L_bi, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
    have hsub : J ∪ (Finset.univ.biUnion L \ I.biUnion L) ⊆ S :=
      Finset.union_subset hJ_sub (Finset.sdiff_subset.trans Finset.subset_union_right)
    have hprod_eq : finsetProd X' (K'.J ∪ (K'.LUnion \ I.biUnion K'.L)) =
        finsetProd X (J ∪ (Finset.univ.biUnion L \ I.biUnion L)) := by
      rw [hfilt]
      exact filter_orderIso_mem_eq_prod e X hsub
    simp_rw [hprod_eq, hL_prod]
  have h3 : (∀ (I : Finset (Fin q)), 2 ≤ I.card → ∀ (W : Fin q → Finset (Fin n')),
      (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ K'.L i) → ∀ hW : (I.biUnion W).Nonempty,
        finsetProd X' (K'.J ∪ (K'.LUnion \ I.biUnion W)) •
          finsetIterCR F X' (I.biUnion W) hW = 0) ↔
      (∀ (I : Finset (Fin q)), 2 ≤ I.card → ∀ (W : Fin q → Finset (Fin n)),
        (∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ L i) → ∀ hW : (I.biUnion W).Nonempty,
          finsetProd X (J ∪ (Finset.univ.biUnion L \ I.biUnion W)) •
            finsetIterCR F X (I.biUnion W) hW = 0) := by
    have hterm : ∀ {I : Finset (Fin q)} {W' : Fin q → Finset (Fin n')}
        {W : Fin q → Finset (Fin n)} (_ : ∀ i ∈ I, W i ⊆ L i)
        (_ : I.biUnion W' = Finset.univ.filter fun k : Fin n' ↦ (e k).1 ∈ I.biUnion W)
        (hW'ne : (I.biUnion W').Nonempty) (hWne : (I.biUnion W).Nonempty),
        finsetProd X' (K'.J ∪ (K'.LUnion \ I.biUnion W')) •
            finsetIterCR F X' (I.biUnion W') hW'ne =
          finsetProd X (J ∪ (Finset.univ.biUnion L \ I.biUnion W)) •
            finsetIterCR F X (I.biUnion W) hWne := by
      intro I W' W hW hbiW' hW'ne hWne
      have hbi_sub : I.biUnion W ⊆ S := fun x hx ↦ by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hL_sub i (hW i hi hxi)
      have hfilt : K'.J ∪ (K'.LUnion \ I.biUnion W') =
          Finset.univ.filter fun k : Fin n' ↦
            (e k).1 ∈ J ∪ (Finset.univ.biUnion L \ I.biUnion W) := by
        ext k
        simp only [K', hK'L_U, hbiW', Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and]
      have hprod_eq : finsetProd X' (K'.J ∪ (K'.LUnion \ I.biUnion W')) =
          finsetProd X (J ∪ (Finset.univ.biUnion L \ I.biUnion W)) := by
        rw [hfilt]
        exact filter_orderIso_mem_eq_prod e X
          (Finset.union_subset hJ_sub (Finset.sdiff_subset.trans Finset.subset_union_right))
      have hiter_eq : finsetIterCR F X' (I.biUnion W') hW'ne =
          finsetIterCR F X (I.biUnion W) hWne := by
        have hT' : (Finset.univ.filter fun k : Fin n' ↦ (e k).1 ∈ I.biUnion W).Nonempty :=
          hbiW' ▸ hW'ne
        have hcon := finsetIterCR_congr_orderIso F X' X _ (I.biUnion W) hT' hWne
          (filter_orderIso_subset e hbi_sub) fun _ ↦ rfl
        simpa only [hbiW'] using hcon
      rw [hprod_eq, hiter_eq]
    constructor
    · intro h I hI W hW hWne
      let W' : Fin q → Finset (Fin n') := fun i ↦ Finset.univ.filter fun k ↦ (e k).1 ∈ W i
      have hW' : ∀ i ∈ I, (W' i).Nonempty ∧ W' i ⊆ K'.L i := fun i hi ↦ by
        obtain ⟨⟨w, hw⟩, hwL⟩ := hW i hi
        refine ⟨⟨e.symm ⟨w, hL_sub i (hwL hw)⟩, ?_⟩, fun k hk ↦ ?_⟩
        · simpa [W'] using hw
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwL (Finset.mem_filter.mp hk).2⟩
      have hbi_sub : I.biUnion W ⊆ S := fun x hx ↦ by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hL_sub i ((hW i hi).2 hxi)
      have hW'ne : (I.biUnion W').Nonempty := by
        obtain ⟨w, hw⟩ := hWne
        obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hw
        exact ⟨e.symm ⟨w, hbi_sub hw⟩,
          Finset.mem_biUnion.mpr ⟨i, hi, by simpa [W'] using hwi⟩⟩
      have hbiW' : I.biUnion W' =
          Finset.univ.filter fun k : Fin n' ↦ (e k).1 ∈ I.biUnion W := by
        ext k; simp only [W', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hterm (fun i hi ↦ (hW i hi).2) hbiW' hW'ne hWne]
      exact h I hI W' hW' hW'ne
    · intro h I hI W' hW' hW'ne
      let W : Fin q → Finset (Fin n) := fun i ↦ (W' i).image fun k ↦ (e k).1
      have hW : ∀ i ∈ I, (W i).Nonempty ∧ W i ⊆ L i := fun i hi ↦ by
        obtain ⟨⟨k, hk⟩, hkL⟩ := hW' i hi
        refine ⟨⟨(e k).1, Finset.mem_image_of_mem _ hk⟩, fun x hx ↦ ?_⟩
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp (hkL hk')).2
      have hWne : (I.biUnion W).Nonempty := by
        obtain ⟨k, hk⟩ := hW'ne
        obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp hk
        exact ⟨(e k).1, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hki⟩⟩
      have hbiW' : I.biUnion W' =
          Finset.univ.filter fun k : Fin n' ↦ (e k).1 ∈ I.biUnion W := by
        ext k
        simp only [W, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact ⟨fun ⟨i, hi, hk⟩ ↦ ⟨i, hi, k, hk, rfl⟩,
          fun ⟨i, hi, k', hk', heq⟩ ↦ ⟨i, hi, (e.injective (Subtype.ext heq)) ▸ hk'⟩⟩
      rw [hterm (fun i hi ↦ (hW i hi).2) hbiW' hW'ne hWne]
      exact h I hI W hW hWne
  tfae_have 1 ↔ 2 := h1.symm.trans ((ht.out 1 2).trans h2)
  tfae_have 2 ↔ 3 := h2.symm.trans ((ht.out 2 3).trans h3)
  tfae_finish

end Characterization

end FFCMI

section MRFAndMarkovChains

/-- An atom `p : Atom n` is disconnected with respect to `G : SimpleGraph (Fin n)` if
`Finset.univ \ p.supp` is a cutset of `G` (`def:type_II_atoms`). -/
def IsDisconnectedAtom {n : ℕ} (G : SimpleGraph (Fin n)) (p : Atom n) : Prop :=
  IsCutset G (Finset.univ \ p.supp)

/-- Definitional equality for `IsDisconnectedAtom`. -/
lemma isDisconnectedAtom_def {n : ℕ} (G : SimpleGraph (Fin n)) (p : Atom n) :
    IsDisconnectedAtom G p = IsCutset G (Finset.univ \ p.supp) := rfl

/-- Characterization of `IsDisconnectedAtom`. -/
@[simp, grind =] lemma isDisconnectedAtom_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p : Atom n} :
    IsDisconnectedAtom G p ↔ IsCutset G (Finset.univ \ p.supp) := Iff.rfl

private def complGraphSdiffIsoInduce {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    complGraph G (Finset.univ \ S) ≃g G.induce (S : Set (Fin n)) where
  toEquiv := Equiv.subtypeEquivRight fun x ↦ by
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  map_rel_iff' := Iff.rfl

/-- An atom `p` is disconnected in `G` iff there exist two vertices in `p.supp` not reachable from
each other in `G.induce (p.supp : Set (Fin n))` (`def:type_II_atoms`). -/
theorem isDisconnectedAtom_iff_exists_not_reachable {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Atom n) :
    IsDisconnectedAtom G p ↔
      ∃ u v : (p.supp : Set (Fin n)), ¬ (G.induce (p.supp : Set (Fin n))).Reachable u v := by
  rw [isDisconnectedAtom_iff, isCutset_iff_exists_not_reachable]
  let φ := complGraphSdiffIsoInduce G p.supp
  constructor
  · rintro ⟨u, v, hnr⟩
    refine ⟨φ u, φ v, fun hr ↦ hnr (φ.reachable_iff.mp hr)⟩
  · rintro ⟨u, v, hnr⟩
    refine ⟨φ.symm u, φ.symm v, fun hr ↦ hnr ?_⟩
    exact (φ.reachable_iff.mpr hr).elim fun w ↦ by
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at w
      exact ⟨w⟩

/-- An atom `p` is disconnected in `G` iff `G.induce (p.supp : Set (Fin n))` is not preconnected
(`def:type_II_atoms`). -/
theorem isDisconnectedAtom_iff_not_preconnected {n : ℕ} (G : SimpleGraph (Fin n)) (p : Atom n) :
    IsDisconnectedAtom G p ↔ ¬ (G.induce (p.supp : Set (Fin n))).Preconnected := by
  rw [isDisconnectedAtom_iff_exists_not_reachable, SimpleGraph.Preconnected]
  push Not
  rfl

/-- Every atom in `condPartImage (cutsetCondPartition G U)` for a cutset `U` of `G` is
disconnected (`lem:atoms_image_disconnected`). -/
theorem isDisconnectedAtom_of_mem_condPartImage {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) {p : Atom n}
    (hp : p ∈ condPartImage (cutsetCondPartition G U)) :
    IsDisconnectedAtom G p := by
  obtain ⟨I, W, hI, hW, hsupp⟩ := mem_condPartImage_iff.mp hp
  obtain ⟨i, hiI, j, hjI, hij⟩ := Finset.one_lt_card.mp hI
  obtain ⟨u, huW⟩ := (hW i hiI).1
  obtain ⟨v, hvW⟩ := (hW j hjI).1
  have hu_supp : u ∈ p.supp := hsupp ▸ Finset.mem_biUnion.mpr ⟨i, hiI, huW⟩
  have hv_supp : v ∈ p.supp := hsupp ▸ Finset.mem_biUnion.mpr ⟨j, hjI, hvW⟩
  have hsub_sdiff : p.supp ⊆ Finset.univ \ U := by
    intro x hx
    rw [hsupp] at hx
    obtain ⟨k, hkI, hxk⟩ := Finset.mem_biUnion.mp hx
    have hk_comp := (hW k hkI).2 hxk
    rw [cutsetCondPartition_L] at hk_comp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      Finset.disjoint_right.mp (disjoint_compFinset_left G U _) hk_comp⟩
  rw [isDisconnectedAtom_iff_exists_not_reachable]
  refine ⟨⟨u, hu_supp⟩, ⟨v, hv_supp⟩, fun hreach ↦ ?_⟩
  obtain ⟨w⟩ := hreach
  let f : G.induce (p.supp : Set (Fin n)) →g complGraph G U :=
    { toFun := fun x ↦ ⟨x.1, hsub_sdiff x.2⟩
      map_rel' := fun hadj ↦ hadj }
  have hreach_U : (complGraph G U).Reachable ⟨u, hsub_sdiff hu_supp⟩ ⟨v, hsub_sdiff hv_supp⟩ :=
    ⟨w.map f⟩
  have hu_comp := (hW i hiI).2 huW
  have hv_comp := (hW j hjI).2 hvW
  rw [cutsetCondPartition_L, mem_compFinset_iff] at hu_comp hv_comp
  obtain ⟨_, hcu⟩ := hu_comp
  obtain ⟨_, hcv⟩ := hv_comp
  have hceq := hcu.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach_U).trans hcv)
  exact hij ((complCompEquiv G U).injective hceq)

section MRFAndMarkovChainTheorems

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Characterization of `F`-Markov random fields in terms of vanishing of `huMeasure` on
all disconnected atoms (`thm:mrf_characterization`). -/
theorem isFMRF_iff_forall_disconnectedAtom {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (Gr : SimpleGraph (Fin n)) (X : Fin n → M) :
    IsSeparoidMRF Gr (fIndep F) X ↔
      ∀ p : Atom n, IsDisconnectedAtom Gr p → huMeasure F X {p} = 0 := by
  rw [isSeparoidMRF_iff_hasCutsetProp (isSeparoid_fIndep hF hidem) Gr X,
    hasCutsetProp_iff_condPartition]
  constructor
  · intro hMRF p hp
    let U : Finset (Fin n) := Finset.univ \ p.supp
    have hU : IsCutset Gr U := hp
    have hfcmi := hMRF U hU
    rw [isFCMI_fIndep_iff_forall_atom hF hidem X (cutsetCondPartition Gr U)] at hfcmi
    refine hfcmi p (mem_condPartImage_iff.mpr ?_)
    refine ⟨Finset.univ, (cutsetCondPartition Gr U).L, ?_, fun i _ ↦ ?_, ?_⟩
    · simpa only [Finset.card_fin] using hU.two_le_nat_card
    · exact ⟨compFinset_nonempty Gr U _, Finset.Subset.rfl⟩
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cutsetCondPartition_L,
        mem_compFinset_iff]
      exact ⟨fun hx ↦ ⟨(complCompEquiv Gr U).symm ((complGraph Gr U).connectedComponentMk
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦ (Finset.mem_sdiff.mp hxU).2 hx⟩⟩),
          fun hxU ↦ (Finset.mem_sdiff.mp hxU).2 hx,
          ((complCompEquiv Gr U).apply_symm_apply _).symm⟩,
        fun ⟨_, hx, _⟩ ↦ by simpa [U] using hx⟩
  · intro h U _
    rw [isFCMI_fIndep_iff_forall_atom hF hidem X (cutsetCondPartition Gr U)]
    intro p hp
    exact h p (isDisconnectedAtom_of_mem_condPartImage Gr U hp)

end MRFAndMarkovChainTheorems

/-- An order-interval subset of `Fin n`: closed under taking elements between two members. -/
def IsIntervalFinset {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ a b c : Fin n, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S

/-- Definitional equality for `IsIntervalFinset`. -/
lemma isIntervalFinset_def {n : ℕ} (S : Finset (Fin n)) :
    IsIntervalFinset S = ∀ a b c : Fin n, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S := rfl

/-- Characterization of `IsIntervalFinset`. -/
@[simp, grind =] lemma isIntervalFinset_iff {n : ℕ} {S : Finset (Fin n)} :
    IsIntervalFinset S ↔ ∀ a b c : Fin n, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S := Iff.rfl

/-- A nonempty `S : Finset (Fin n)` is an interval iff `S = Finset.Icc (S.min' hS) (S.max' hS)`. -/
theorem isIntervalFinset_iff_eq_Icc {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    IsIntervalFinset S ↔ S = Finset.Icc (S.min' hS) (S.max' hS) := by
  constructor
  · intro h
    ext b
    simp only [Finset.mem_Icc]
    exact ⟨fun hb ↦ ⟨Finset.min'_le S b hb, Finset.le_max' S b hb⟩,
      fun ⟨hmin, hmax⟩ ↦ h _ b _ (Finset.min'_mem S hS) (Finset.max'_mem S hS) hmin hmax⟩
  · rintro heq a b c ha hc hab hbc
    rw [heq] at ha hc ⊢
    simp only [Finset.mem_Icc] at ha hc ⊢
    exact ⟨ha.1.trans hab, hbc.trans hc.2⟩

/-- With respect to the path graph `SimpleGraph.pathGraph n`, an atom `p` is disconnected iff
`p.supp` is not an interval in `Fin n` (`cor:F_Markov_Chain_Charac`). -/
theorem isDisconnectedAtom_pathGraph_iff {n : ℕ} (p : Atom n) :
    IsDisconnectedAtom (SimpleGraph.pathGraph n) p ↔ ¬ IsIntervalFinset p.supp := by
  rw [isDisconnectedAtom_iff_not_preconnected, not_iff_not]
  constructor
  · intro hpre a b c ha hc hab hbc
    obtain ⟨w⟩ := hpre ⟨a, ha⟩ ⟨c, hc⟩
    have hmem : b ∈ (w.map
        (SimpleGraph.Embedding.induce (p.supp : Set (Fin n))).toHom).support :=
      SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (Fin n) (w.map _) hab hbc
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hmem
    exact hy
  · intro hint
    have hreach_le : ∀ d : ℕ, ∀ u v : (p.supp : Set (Fin n)),
        u.1 ≤ v.1 → v.1.val - u.1.val = d →
        ((SimpleGraph.pathGraph n).induce (p.supp : Set (Fin n))).Reachable u v := by
      intro d
      induction d with
      | zero =>
        intro u v huv hd
        have heq : u = v := Subtype.ext (Fin.ext (by
          have : u.1.val ≤ v.1.val := huv
          omega))
        rw [heq]
      | succ d ih =>
        intro u v huv hd
        let u' : Fin n := ⟨u.1.val + 1, by omega⟩
        have hu' : u' ∈ p.supp := hint u.1 u' v.1 u.2 v.2
          (Fin.le_def.mpr (by dsimp [u']; omega)) (Fin.le_def.mpr (by dsimp [u']; omega))
        have hadj : ((SimpleGraph.pathGraph n).induce (p.supp : Set (Fin n))).Adj
            u ⟨u', hu'⟩ := by
          change (SimpleGraph.pathGraph n).Adj u.1 u'
          rw [SimpleGraph.pathGraph_adj]
          exact Or.inl rfl
        have hstep := ih ⟨u', hu'⟩ v (Fin.le_def.mpr (by dsimp [u']; omega)) (by
          dsimp [u']; omega)
        exact hadj.reachable.trans hstep
    intro u v
    rcases le_total u.1 v.1 with huv | hvu
    · exact hreach_le _ u v huv rfl
    · exact (hreach_le _ v u hvu rfl).symm

section MarkovChainCorollaries

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Characterization of `F`-Markov chains in terms of vanishing of `huMeasure` on all
non-interval atoms (`cor:F_Markov_Chain_Charac`). -/
theorem isFMarkovChain_iff_non_interval {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) :
    IsSeparoidMarkovChain (fIndep F) X ↔
      ∀ p : Atom n, ¬ IsIntervalFinset p.supp → huMeasure F X {p} = 0 := by
  rw [isSeparoidMarkovChain_iff_isSeparoidMRF (isSeparoid_fIndep hF hidem) X,
    isFMRF_iff_forall_disconnectedAtom hF hidem (SimpleGraph.pathGraph n) X]
  exact forall_congr' fun p ↦ by rw [isDisconnectedAtom_pathGraph_iff]

/-- In an `F`-Markov chain, any conditional `finsetIterCR` over a nonempty `I : Finset (Fin n)`
collapses to the endpoint interaction term `finsetProd X J • iterCR F ![X a, X b]` with
`a = I.min' hI` and `b = I.max' hI` (`cor:information_terms_markov_chains`). -/
theorem isFMarkovChain_finsetIterCR_eq_endpoints {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) {X : Fin n → M}
    (hMC : IsSeparoidMarkovChain (fIndep F) X) (I J : Finset (Fin n)) (hI : I.Nonempty) :
    finsetProd X J • finsetIterCR F X I hI =
      finsetProd X J • iterCR F ![X (I.min' hI), X (I.max' hI)] := by
  let a := I.min' hI
  let b := I.max' hI
  let k₀ : ℕ := I.card - 1
  let eI : Fin (k₀ + 1) ≃o I := I.orderIsoOfFin (Nat.sub_add_cancel hI.card_pos).symm
  let Lseq : Fin (k₀ + 1) → Finset (Fin n) := fun r ↦ {(eI r).1}
  have hinter_I : (⋂ r, unionDisk (Lseq r)) = ⋂ i ∈ I, disk i := by
    ext p
    simp only [Lseq, unionDisk_singleton, Set.mem_iInter, mem_disk_iff]
    refine ⟨fun h i hi ↦ ?_, fun h r ↦ h _ (eI r).2⟩
    have hp := h (eI.symm ⟨i, hi⟩)
    rwa [congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)] at hp
  have hLHS : finsetProd X J • finsetIterCR F X I hI =
      huMeasure F X ((⋂ i ∈ I, disk i) \ unionDisk J) := by
    rw [← hinter_I, huMeasure_eq_iterCR hF hidem X J Lseq, finsetIterCR_def]
    congr 1
    congr 1
    funext r
    exact (finsetProd_singleton X (eI r).1).symm
  have hinter_ab : (⋂ k : Fin 2, unionDisk (![{a}, {b}] k)) = disk a ∩ disk b := by
    ext p
    simp only [Set.mem_iInter, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      unionDisk_singleton, Set.mem_inter_iff]
  have hRHS : finsetProd X J • iterCR F ![X a, X b] =
      huMeasure F X ((disk a ∩ disk b) \ unionDisk J) := by
    have h := (huMeasure_eq_iterCR hF hidem X J ![{a}, {b}]).symm
    rw [hinter_ab] at h
    have hvec : (fun k : Fin 2 ↦ finsetProd X (![{a}, {b}] k)) = ![X a, X b] := by
      funext k
      match k with
      | 0 => exact finsetProd_singleton X a
      | 1 => exact finsetProd_singleton X b
    rwa [hvec] at h
  let A : Set (Atom n) := (⋂ i ∈ I, disk i) \ unionDisk J
  let B : Set (Atom n) := (disk a ∩ disk b) \ unionDisk J
  have hAB : A ⊆ B := by
    intro p hp
    simp only [A, B, Set.mem_sdiff, Set.mem_iInter, mem_disk_iff, Set.mem_inter_iff] at hp ⊢
    exact ⟨⟨hp.1 a (Finset.min'_mem I hI), hp.1 b (Finset.max'_mem I hI)⟩, hp.2⟩
  have hdiff : huMeasure F X (B \ A) = 0 := by
    rw [huMeasure_eq_sum_atoms F X (B \ A)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpBA := (Set.toFinite (B \ A)).mem_toFinset.mp hp
    simp only [A, B, Set.mem_sdiff, Set.mem_inter_iff, mem_disk_iff, Set.mem_iInter] at hpBA
    have hnon : ¬ IsIntervalFinset p.supp := by
      intro hint
      refine hpBA.2 ⟨fun i hi ↦ ?_, hpBA.1.2⟩
      exact hint a i b hpBA.1.1.1 hpBA.1.1.2 (Finset.min'_le I i hi) (Finset.le_max' I i hi)
    exact (isFMarkovChain_iff_non_interval hF hidem X).mp hMC p hnon
  have hsdiff := (huMeasure_isGroupValuedMeasure F X).sdiff hAB
  rw [hdiff, eq_comm, sub_eq_zero] at hsdiff
  rw [hLHS, hRHS, hsdiff]

/-- Unconditioned specialization (`J = ∅`) of `isFMarkovChain_finsetIterCR_eq_endpoints`
(`cor:information_terms_markov_chains`). -/
theorem isFMarkovChain_finsetIterCR_eq_endpoints_uncond {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) {X : Fin n → M}
    (hMC : IsSeparoidMarkovChain (fIndep F) X) (I : Finset (Fin n)) (hI : I.Nonempty) :
    finsetIterCR F X I hI = iterCR F ![X (I.min' hI), X (I.max' hI)] := by
  have h := isFMarkovChain_finsetIterCR_eq_endpoints hF hidem hMC I ∅ hI
  simpa only [finsetProd_empty, one_smul] using h

end MarkovChainCorollaries

end MRFAndMarkovChains

end Papers.arxiv_2407_02134
