module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler, Attila Joó,
   "Circuit-partition of infinite matroids", arXiv:2406.12811, https://arxiv.org/abs/2406.12811v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler and Attila Joó,
"Circuit-partition of infinite matroids", arXiv:2406.12811v2 (2025-09-16),
https://arxiv.org/abs/2406.12811v2. Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2406_12811/README.md.
-/

public import Papers.arxiv_2406_12811.OrientedSubmodel

import Papers.arxiv_2406_12811.Laviolette

/-!
# Directed Circuit Partitions of Finitary Binary Oriented Matroids

This module completes the characterization of directed circuit partitionability for finitary binary
oriented matroids of arbitrary cardinality:

1. **Balance permanence under elementary-submodel deletion**: for any finitary balanced oriented
   matroid `(M, O)` (without requiring `M.IsBinary`) and any elementary submodel `ℰ ≺ H_ Θ`
   (`ℵ₀ < Θ`) satisfying `ℰ.card.ord.toZFSet ⊆ ℰ` and `c.encodeOrientation O ∈ ℰ`, the deleted
   orientation `O.delete (c.decodeSet ℰ)` on `M ＼ c.decodeSet ℰ` remains balanced. Any cocircuit
   `D₀ = D₁.sdiff (c.decodeSet ℰ)` of `M ＼ c.decodeSet ℰ` whose parent cocircuit `D₁` meets
   `c.decodeSet ℰ` cannot satisfy `D₁.supp ⊆ c.decodeSet ℰ`, so the elementary-submodel cocircuit
   dichotomy forces `ℰ.card < #D₁.supp`; infinite cardinal arithmetic then preserves `#D₁.pos` and
   `#D₁.neg` upon removing `c.decodeSet ℰ`.
2. **Directed circuit partition theorem**: a binary oriented matroid `(M, O)` admits a partition of
   its ground set into directed (equivalently, positive) signed circuits if and only if `O` is
   balanced (`#D.pos = #D.neg` for every `D ∈ O.cocircuits`). Necessity holds by binary
   circuit–cocircuit inner-sum orthogonality; sufficiency is proved by well-founded transfinite
   induction on `#M.E`, reducing uncountable ground sets along a continuous elementary chain
   `ℰ : Ordinal.{u} → ZFSet.{u}` of length `(#M.E).ord` into pairwise disjoint successor slices
   `c.decodeSet (ℰ (α + 1) \ ℰ α)` of strictly smaller cardinality, each balanced by combining
   deletion balance permanence with elementary-submodel restriction balance permanence.
3. **Sharpness and intended-domain benchmarks**:
   * *Imbalanced binary benchmark*: on `freeOn {(0 : Unit)}` (`Orientation.freeOn`), the matroid is
     finitary and binary with nonempty ground set, neither balanced nor admitting a directed circuit
     partition.
   * *Essentiality of `M.IsBinary`*: Kaspar's orientation `kasparOrientation` on the finitary
     non-binary rank-`2` uniform matroid `kasparMatroid` on `ℤ` is balanced (every signed cocircuit
     splits `ℤ \ {n}` into `{m | m < n}` and `{m | n < m}`, each countably infinite), yet possesses
     no directed signed circuits and hence admits no directed circuit partition.
   * *Uncountable joint witness*: on `(uncountableTriangleMatroid, uncountableTriangleOrientation)`,
     deleting a proper countable elementary submodel `c.decodeSet ℰ` yields an uncountable binary
     oriented matroid that is balanced by `isBalanced_delete_decodeSet_of_isElementarySubmodel` and
     admits a directed circuit partition by `admitsDirectedCircuitPartition_iff_isBalanced`.
   * *Oriented-deletion cocircuit benchmark*: on `(unif 2 3, unifTwoThreeOrientation)` with
     `F = {0}`, `(unifTwoThreeOrientation.delete {0}).cocircuits` differs from filtering by
     contraction cocircuits `(unif 2 3 ／ {0}).IsCocircuit (D.supp \ {0})`.

## Main declarations

* `isBalanced_delete_empty`, `isBalanced_restrict_sdiff_of_delete`,
  `IsPosCircuitPartition.iUnion_restrict`,
  `admitsPosCircuitPartition_of_restrict_partition`: minor balance equivalences and assembly of
  positive circuit partitions across pairwise disjoint ground-set slices.
* `isBalanced_delete_decodeSet_of_isElementarySubmodel`: preservation of balance under deleting
  `c.decodeSet ℰ` for `ℰ ≺ H_ Θ` with `ℰ.card.ord.toZFSet ⊆ ℰ`.
* `admitsPosCircuitPartition_of_isBalanced`, `admitsDirectedCircuitPartition_of_isBalanced`,
  `admitsPosCircuitPartition_iff_isBalanced`,
  `admitsDirectedCircuitPartition_iff_isBalanced`: sufficiency and full equivalence between balance
  and positive/directed circuit partitionability in binary oriented matroids.
* `not_admitsDirectedCircuitPartition_freeOn_of_nonempty`,
  `not_isBalanced_freeOn_of_nonempty`,
  `freeOn_unit_not_isBalanced_and_not_admitsDirectedCircuitPartition`: negative benchmark on
  nonempty free binary oriented matroids.
* `isBalanced_kasparOrientation`, `not_exists_isDirected_circuit_kasparOrientation`,
  `not_admitsDirectedCircuitPartition_kasparOrientation`,
  `exists_finitary_isBalanced_not_admitsDirectedCircuitPartition`: non-binary sharpness showing
  `M.IsBinary` cannot be dropped from the directed circuit partition theorem.
* `exists_uncountable_elementarySubmodel_delete_isBalanced_witness`: uncountable joint
  intended-domain witness for elementary-submodel deletion balance and directed circuit partitions.
* `delete_cocircuits_unifTwoThree_ne_contract_cocircuits`: finite binary oriented matroid
  counterexample distinguishing deletion cocircuits from contraction-cocircuit filtering on
  `(unif 2 3, unifTwoThreeOrientation)`.

## Source correspondence

* `subs: oriented matroids`, `fact: oriented minor`
  (`delete_cocircuits_unifTwoThree_ne_contract_cocircuits`)
* `sec: oriented`, `lem: remove balanced`
  (`isBalanced_delete_decodeSet_of_isElementarySubmodel`)
* `sec: oriented`, `thm: poscirc partition`
  (`IsPosCircuitPartition.iUnion_restrict`,
  `admitsPosCircuitPartition_of_restrict_partition`,
  `admitsPosCircuitPartition_of_isBalanced`,
  `admitsDirectedCircuitPartition_of_isBalanced`,
  `admitsPosCircuitPartition_iff_isBalanced`,
  `admitsDirectedCircuitPartition_iff_isBalanced`,
  `freeOn_unit_not_isBalanced_and_not_admitsDirectedCircuitPartition`,
  `isBalanced_kasparOrientation`,
  `exists_finitary_isBalanced_not_admitsDirectedCircuitPartition`,
  `exists_uncountable_elementarySubmodel_delete_isBalanced_witness`)

## Formalization Notes

* In `arXiv:2406.12811v2`, Fact 2.13 (`\label{fact: oriented minor}`, `Circuit_partition.tex`,
  lines 507–509), the third displayed equation contains a minor typographical slip writing
  `\underline{D}\setminus F \in \mathcal{C}^*(M/F)` in place of
  `\underline{D}\setminus F \in \mathcal{C}^*(M\setminus F)`. The theorem
  `delete_cocircuits_unifTwoThree_ne_contract_cocircuits` verifies on the finite binary oriented
  matroid `(unif 2 3, unifTwoThreeOrientation)` with `F = {0}` that the literal
  `\mathcal{C}^*(M/F)` expression differs from `\mathcal{O}^*(\vec{M}\setminus F)`; the intended
  statement with `\mathcal{C}^*(M\setminus F)` is proved in
  `Matroid.Orientation.delete_cocircuits_eq_restrict`. See `README.md#formalization-notes`.
-/

public section

universe u

open Matroid Set Function
open scoped Cardinal ZFSet

namespace Papers.arxiv_2406_12811

/-! ### 1. Minor Balance Equivalences and Partition Assembly Across Slices -/

section MinorAndPartitionAssembly

private lemma cocircuits_eq_of_matroid_eq_of_circuits_eq {α : Type*} {M₁ M₂ : Matroid α}
    {O₁ : M₁.Orientation} {O₂ : M₂.Orientation} (hM : M₁ = M₂) (hcirc : O₁.circuits = O₂.circuits) :
    O₁.cocircuits = O₂.cocircuits := by
  rw [Orientation.cocircuits_def, Orientation.cocircuits_def, hcirc, hM]

/-- Deleting the empty set from a finitary oriented matroid preserves balance in both directions. -/
@[simp]
theorem isBalanced_delete_empty {α : Type*} {M : Matroid α} [M.Finitary] (O : M.Orientation) :
    IsBalanced (O.delete ∅) ↔ IsBalanced O := by
  have hcoc : (O.delete ∅).cocircuits = O.cocircuits :=
    cocircuits_eq_of_matroid_eq_of_circuits_eq M.delete_empty <| by
      ext C
      simp [Orientation.mem_delete_circuits_iff]
  rw [isBalanced_iff, isBalanced_iff, hcoc]

/-- Restricting `O.delete T` to `(M ＼ T).E ∩ U` (with `U ⊆ M.E`) has the same balance property as
restricting `O` directly to `S = U \ T`. -/
theorem isBalanced_restrict_sdiff_of_delete {α : Type*} {M : Matroid α} [M.Finitary]
    (O : M.Orientation) {T U S : Set α} (hU : U ⊆ M.E) (hS : S ⊆ M.E) (hS_eq : S = U \ T) :
    IsBalanced ((O.delete T).restrict (inter_subset_left : (M ＼ T).E ∩ U ⊆ (M ＼ T).E)) ↔
      IsBalanced (O.restrict hS) := by
  subst hS_eq
  have hinter_eq : (M ＼ T).E ∩ U = U \ T := by
    ext x
    simp only [delete_ground, mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨⟨_, hxT⟩, hxU⟩ ↦ ⟨hxU, hxT⟩, fun ⟨hxU, hxT⟩ ↦ ⟨⟨hU hxU, hxT⟩, hxU⟩⟩
  have hM_eq : (M ＼ T) ↾ ((M ＼ T).E ∩ U) = M ↾ (U \ T) := by
    rw [hinter_eq, M.delete_eq_restrict]
    exact M.restrict_restrict_eq (sdiff_subset_sdiff hU Subset.rfl)
  have hcirc_eq :
      ((O.delete T).restrict (inter_subset_left : (M ＼ T).E ∩ U ⊆ (M ＼ T).E)).circuits =
        (O.restrict hS).circuits := by
    ext C
    simp only [Orientation.mem_restrict_circuits_iff, Orientation.mem_delete_circuits_iff,
      hinter_eq]
    exact ⟨fun ⟨⟨hC, _⟩, hsub⟩ ↦ ⟨hC, hsub⟩,
      fun ⟨hC, hsub⟩ ↦ ⟨⟨hC, disjoint_sdiff_left.mono_left hsub⟩, hsub⟩⟩
  have hcoc := cocircuits_eq_of_matroid_eq_of_circuits_eq hM_eq hcirc_eq
  rw [isBalanced_iff, isBalanced_iff, hcoc]

/-- Given a pairwise disjoint partition `S : ι → Set α` of `M.E` and positive circuit partitions
`𝒜 i` of each restriction `O.restrict (hS i)`, the union `⋃ i, 𝒜 i` is a positive circuit partition
of `O`. -/
theorem IsPosCircuitPartition.iUnion_restrict {α ι : Type*} {M : Matroid α} [M.Finitary]
    {O : M.Orientation} {S : ι → Set α} (hS : ∀ i, S i ⊆ M.E)
    (hdisj : Pairwise (Disjoint on S)) (hcov : (⋃ i, S i) = M.E)
    {𝒜 : ι → Set (SignedSet α)}
    (h𝒜 : ∀ i, IsPosCircuitPartition (O.restrict (hS i)) (𝒜 i)) :
    IsPosCircuitPartition O (⋃ i, 𝒜 i) := by
  rw [isPosCircuitPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC
    obtain ⟨hC_res, hC_pos⟩ := (isPosCircuitPartition_iff.mp (h𝒜 i)).1 C hi
    exact ⟨((O.mem_restrict_circuits_iff (hS i)).mp hC_res).1, hC_pos⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC₁
    obtain ⟨j, hj⟩ := mem_iUnion.mp hC₂
    rcases eq_or_ne i j with rfl | hij
    · exact (isPosCircuitPartition_iff.mp (h𝒜 i)).2.1 hi hj hne
    · have hsub₁ : C₁.supp ⊆ S i :=
        ((O.mem_restrict_circuits_iff (hS i)).mp
          ((isPosCircuitPartition_iff.mp (h𝒜 i)).1 C₁ hi).1).2
      have hsub₂ : C₂.supp ⊆ S j :=
        ((O.mem_restrict_circuits_iff (hS j)).mp
          ((isPosCircuitPartition_iff.mp (h𝒜 j)).1 C₂ hj).1).2
      exact (hdisj hij).mono hsub₁ hsub₂
  · refine Subset.antisymm (iUnion₂_subset fun C hC ↦ ?_) (fun x hxE ↦ ?_)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hC
      have hCO : C ∈ O.circuits :=
        ((O.mem_restrict_circuits_iff (hS i)).mp
          ((isPosCircuitPartition_iff.mp (h𝒜 i)).1 C hi).1).1
      exact (O.isCircuit_of_mem hCO).subset_ground
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov.symm ▸ hxE)
      have hcov_i := (isPosCircuitPartition_iff.mp (h𝒜 i)).2.2
      rw [restrict_ground_eq] at hcov_i
      obtain ⟨C, hCi, hxC⟩ := mem_iUnion₂.mp (hcov_i.symm ▸ hxi)
      exact mem_biUnion (mem_iUnion.mpr ⟨i, hCi⟩) hxC

/-- If `M.E` is partitioned into pairwise disjoint subsets `S i` such that each restricted
orientation `O.restrict (hS i)` admits a positive circuit partition, then `O` admits a positive
circuit partition. -/
theorem admitsPosCircuitPartition_of_restrict_partition {α ι : Type*} {M : Matroid α} [M.Finitary]
    (O : M.Orientation) {S : ι → Set α} (hS : ∀ i, S i ⊆ M.E)
    (hdisj : Pairwise (Disjoint on S)) (hcov : (⋃ i, S i) = M.E)
    (hadm : ∀ i, AdmitsPosCircuitPartition (O.restrict (hS i))) :
    AdmitsPosCircuitPartition O := by
  choose 𝒜 h𝒜 using fun i ↦ admitsPosCircuitPartition_iff.mp (hadm i)
  exact admitsPosCircuitPartition_iff.mpr
    ⟨⋃ i, 𝒜 i, IsPosCircuitPartition.iUnion_restrict hS hdisj hcov h𝒜⟩

end MinorAndPartitionAssembly

/-! ### 2. Balance Permanence Under Deletion of an Elementary Submodel -/

section DeleteBalanced

private lemma mk_sdiff_eq_of_lt {α : Type u} {S T : Set α}
    (hS_inf : Cardinal.aleph0 ≤ #S) (hTS : #T < #S) :
    #↥(S \ T) = #S := by
  refine le_antisymm (Cardinal.mk_subtype_mono sdiff_subset) ?_
  by_contra hlt
  push Not at hlt
  have hinter_lt : #↥(S ∩ T) < #S := (Cardinal.mk_subtype_mono inter_subset_right).trans_lt hTS
  have hsum_eq : #S = #↥(S ∩ T) + #↥(S \ T) := by
    conv_lhs => rw [← inter_union_sdiff S T]
    exact Cardinal.mk_union_of_disjoint (disjoint_sdiff_right.mono_left inter_subset_right)
  have hsum_lt : #↥(S ∩ T) + #↥(S \ T) < #S := Cardinal.add_lt_of_lt hS_inf hinter_lt hlt
  exact hsum_lt.ne hsum_eq.symm

private lemma mk_pos_and_neg_eq_supp_of_isBalanced_of_aleph0_le {α : Type u} {D : SignedSet α}
    (hbal : D.IsBalanced) (hinf : Cardinal.aleph0 ≤ #D.supp) :
    #D.pos = #D.supp ∧ #D.neg = #D.supp := by
  have hp_eq_n : #D.pos = #D.neg := SignedSet.isBalanced_iff.mp hbal
  have hsupp_card : #D.supp = #D.pos + #D.pos := by
    rw [SignedSet.supp_def, Cardinal.mk_union_of_disjoint D.disjoint, hp_eq_n]
  have hp_inf : Cardinal.aleph0 ≤ #D.pos := by
    by_contra hfin
    push Not at hfin
    have hsum_fin : #D.pos + #D.pos < Cardinal.aleph0 := Cardinal.add_lt_aleph0 hfin hfin
    exact (hinf.trans_lt (hsupp_card ▸ hsum_fin)).false
  have hp_eq_supp : #D.pos = #D.supp := by
    rw [hsupp_card, Cardinal.add_eq_max hp_inf, max_self]
  exact ⟨hp_eq_supp, hp_eq_n.symm.trans hp_eq_supp⟩

/-- **Balance of Elementary-Submodel Deletions**: for any finitary balanced oriented matroid
`(M, O)`, ground-set coding `c : GroundZFCoding M.E`, and elementary submodel `ℰ ≺ H_ Θ`
(`ℵ₀ < Θ`) satisfying `ℰ.card.ord.toZFSet ⊆ ℰ` and `c.encodeOrientation O ∈ ℰ`, the deleted
orientation `O.delete (c.decodeSet ℰ)` on `M ＼ c.decodeSet ℰ` is also balanced. -/
theorem isBalanced_delete_decodeSet_of_isElementarySubmodel
    {α : Type u} {M : Matroid α} [M.Finitary] {O : M.Orientation} (hbal : IsBalanced O)
    (c : GroundZFCoding M.E) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 < Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (hO : c.encodeOrientation O ∈ ℰ) :
    IsBalanced (O.delete (c.decodeSet ℰ)) := by
  rw [isBalanced_iff]
  intro D₀ hD₀
  obtain ⟨hD₀_coc, D₁, hD₁, rfl⟩ := (O.mem_delete_cocircuits_iff (c.decodeSet ℰ)).mp hD₀
  have hD₁_bal : D₁.IsBalanced := isBalanced_iff.mp hbal D₁ hD₁
  by_cases hne : (D₁.supp ∩ c.decodeSet ℰ).Nonempty
  · have hM_mem : c.encodeMatroid ∈ ℰ :=
      c.encodeMatroid_mem_of_encodeOrientation_mem hΘ.le hℰ hO
    have hD₁_coc : M.IsCocircuit D₁.supp := O.isCocircuit_of_mem hD₁
    rcases laviolette_key_or_of_isElementarySubmodel c hΘ hℰ hcard hM_mem hD₁_coc hne with
      hsub | ⟨hℰ_lt_supp, -⟩
    · exfalso
      have hemp : (D₁.sdiff (c.decodeSet ℰ)).supp = ∅ := by
        rw [SignedSet.supp_sdiff]
        exact sdiff_eq_empty.mpr hsub
      exact hD₀_coc.nonempty.ne_empty hemp
    · have hℰ_inf : Cardinal.aleph0 ≤ ℰ.card := hℰ.aleph0_le_card hΘ.le
      have hsupp_inf : Cardinal.aleph0 ≤ #D₁.supp := hℰ_inf.trans hℰ_lt_supp.le
      obtain ⟨hp_supp, hn_supp⟩ :=
        mk_pos_and_neg_eq_supp_of_isBalanced_of_aleph0_le hD₁_bal hsupp_inf
      have hdec_le_ℰ : #(c.decodeSet ℰ) ≤ ℰ.card := by
        rw [c.mk_decodeSet ℰ]
        exact ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.mp hz).1
      have hdec_lt_pos : #(c.decodeSet ℰ) < #D₁.pos :=
        hdec_le_ℰ.trans_lt (hp_supp.symm ▸ hℰ_lt_supp)
      have hdec_lt_neg : #(c.decodeSet ℰ) < #D₁.neg :=
        hdec_le_ℰ.trans_lt (hn_supp.symm ▸ hℰ_lt_supp)
      have hp_eq : #↥(D₁.pos \ c.decodeSet ℰ) = #D₁.pos :=
        mk_sdiff_eq_of_lt (hp_supp.symm ▸ hsupp_inf) hdec_lt_pos
      have hn_eq : #↥(D₁.neg \ c.decodeSet ℰ) = #D₁.neg :=
        mk_sdiff_eq_of_lt (hn_supp.symm ▸ hsupp_inf) hdec_lt_neg
      rw [SignedSet.isBalanced_iff, SignedSet.sdiff_pos, SignedSet.sdiff_neg_set,
        hp_eq, hn_eq, hp_supp, hn_supp]
  · have hdisj : Disjoint D₁.supp (c.decodeSet ℰ) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hsdiff_eq : D₁.sdiff (c.decodeSet ℰ) = D₁ :=
      SignedSet.ext (hdisj.mono_left D₁.pos_subset_supp).sdiff_eq_left
        (hdisj.mono_left D₁.neg_subset_supp).sdiff_eq_left
    rwa [hsdiff_eq]

end DeleteBalanced

/-! ### 3. The Directed Circuit Partition Theorem -/

section MainTheorem

/-- **Sufficiency for Positive Circuit Partitions**: every balanced binary oriented matroid `(M, O)`
(of arbitrary ground-set cardinality) admits a positive circuit partition. -/
theorem admitsPosCircuitPartition_of_isBalanced
    {α : Type u} {M : Matroid α} (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) : AdmitsPosCircuitPartition O := by
  suffices hind : ∀ (κ : Cardinal.{u}) (N : Matroid α), N.IsBinary →
      ∀ (O' : N.Orientation), #N.E = κ → IsBalanced O' → AdmitsPosCircuitPartition O' from
    hind #M.E M hbin O rfl hbal
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro N hNbin O' hNcard hO'bal
    have _ : N.Finitary := hNbin.finitary
    rcases le_or_gt κ Cardinal.aleph0 with hle | hκ
    · exact admitsPosCircuitPartition_of_countable hNbin hO'bal (hNcard ▸ hle)
    · have hκ_inf : Cardinal.aleph0 ≤ κ := hκ.le
      have hκ_lim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ_inf
      have h1_lt : (1 : Ordinal.{u}) < κ.ord := by simpa using hκ_lim.add_one_lt hκ_lim.bot_lt
      let c : GroundZFCoding N.E := defaultGroundZFCoding N.E
      let Θ : Cardinal.{u} := regularCodingBound N.E Cardinal.aleph0
      have hΘreg : Θ.IsRegular := isRegular_regularCodingBound N.E Cardinal.aleph0
      have hΘω : Cardinal.aleph0 < Θ := aleph0_lt_regularCodingBound N.E Cardinal.aleph0
      have hκΘ : κ < Θ := hNcard ▸ mk_lt_regularCodingBound N.E Cardinal.aleph0
      have hcO_H : c.encodeOrientation O' ∈ H_ Θ :=
        c.encodeOrientation_mem_hereditarilyLt_regularCodingBound O' Cardinal.aleph0
      obtain ⟨ℰ, hchain⟩ := ZFSet.exists_isContinuousElementaryChain
        (Θ := Θ) (κ := κ) (lam := Cardinal.aleph0) (x := c.encodeOrientation O')
        le_rfl hκ hκΘ hΘreg hcO_H
      have ⟨h0, helem, hmono, _, hx1, hstep, hcard, hord⟩ := hchain
      let S : Set.Iio κ.ord → Set α := fun i ↦ c.decodeSet (ℰ (i.1 + 1) \ ℰ i.1)
      have hS : ∀ i : Set.Iio κ.ord, S i ⊆ N.E := fun i ↦ c.decodeSet_subset _
      have hdel_bal : ∀ ξ < κ.ord, IsBalanced (O'.delete (c.decodeSet (ℰ ξ))) := by
        intro ξ hξ
        rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ ξ) with rfl | hξ_pos
        · rwa [h0, c.decodeSet_empty, isBalanced_delete_empty O']
        · have h1ξ : (1 : Ordinal.{u}) ≤ ξ := by
            simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hξ_pos
          exact isBalanced_delete_decodeSet_of_isElementarySubmodel hO'bal c hΘω
            (helem ξ h1ξ hξ) (hord ξ hξ) (hmono 1 ξ h1ξ hξ hx1)
      have hslice_bal : ∀ i : Set.Iio κ.ord, IsBalanced (O'.restrict (hS i)) := by
        intro i
        have hi1_lt : i.1 + 1 < κ.ord := hκ_lim.add_one_lt i.2
        have h1_le : (1 : Ordinal.{u}) ≤ i.1 + 1 := le_add_of_nonneg_left zero_le
        have hℰ_succ : ZFSet.IsElementarySubmodel (ℰ (i.1 + 1)) (H_ Θ) :=
          helem (i.1 + 1) h1_le hi1_lt
        have hO'_succ : c.encodeOrientation O' ∈ ℰ (i.1 + 1) :=
          hmono 1 (i.1 + 1) h1_le hi1_lt hx1
        have hℰi_mem : ℰ i.1 ∈ ℰ (i.1 + 1) :=
          (hstep i.1 i.2).2 (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl)))
        have hdel_mem :
            c.encodeSubMatroidOrientation (O'.delete (c.decodeSet (ℰ i.1))) ∈ ℰ (i.1 + 1) :=
          c.encodeSubMatroidOrientation_delete_mem_of_encodeOrientation_mem hΘω.le hℰ_succ
            hO'_succ hℰi_mem
        have hNE_sub : (N ＼ c.decodeSet (ℰ i.1)).E ⊆ N.E := by
          rw [delete_ground]; exact sdiff_subset
        have hres_del_bal :
            IsBalanced ((O'.delete (c.decodeSet (ℰ i.1))).restrict
              (inter_subset_left :
                (N ＼ c.decodeSet (ℰ i.1)).E ∩ c.decodeSet (ℰ (i.1 + 1)) ⊆
                  (N ＼ c.decodeSet (ℰ i.1)).E)) :=
          isBalanced_restrict_inter_decodeSet_of_isElementarySubmodel c hNE_sub
            (hNbin.delete _) (hdel_bal i.1 i.2) hΘω.le hℰ_succ (hord (i.1 + 1) hi1_lt) hdel_mem
        exact (isBalanced_restrict_sdiff_of_delete O' (c.decodeSet_subset (ℰ (i.1 + 1))) (hS i)
          (c.decodeSet_sdiff (ℰ (i.1 + 1)) (ℰ i.1))).mp hres_del_bal
      have hslice_lt : ∀ i : Set.Iio κ.ord, #(S i) < κ := by
        intro i
        have hi1_lt : i.1 + 1 < κ.ord := hκ_lim.add_one_lt i.2
        have hle1 : #(S i) ≤ (ℰ (i.1 + 1)).card := by
          dsimp only [S]
          rw [c.mk_decodeSet]
          exact ZFSet.card_mono fun _ h ↦ (ZFSet.mem_sdiff.mp (ZFSet.mem_inter.mp h).1).1
        rw [hcard (i.1 + 1) hi1_lt] at hle1
        exact hle1.trans_lt (Cardinal.mul_lt_of_lt hκ_inf (Cardinal.lt_ord.mp hi1_lt) hκ)
      have hslice_adm : ∀ i : Set.Iio κ.ord, AdmitsPosCircuitPartition (O'.restrict (hS i)) :=
        fun i ↦ ih #(S i) (hslice_lt i) (N ↾ S i) (hNbin.restrict (hS i))
          (O'.restrict (hS i)) (by rw [restrict_ground_eq]) (hslice_bal i)
      have hg_mem : c.groundZF ∈ ℰ 1 := by
        have hpair := hx1
        rw [c.encodeOrientation_def] at hpair
        exact (helem 1 le_rfl h1_lt).fst_mem_of_kuratowskiPair_mem hpair
      have hg_card : c.groundZF.card = κ := c.card_groundZF.trans hNcard
      have hexu := ZFSet.existsUnique_lt_mem_succ_sdiff hΘω.le hκ_inf hchain hg_mem hg_card
      have hS_disj : Pairwise (Disjoint on S) := by
        intro i j hij
        change Disjoint (S i) (S j)
        rw [disjoint_left]
        intro a hai haj
        obtain ⟨haE, hzi⟩ := c.mem_decodeSet_iff.mp hai
        have hzj : c.elemZF ⟨a, haE⟩ ∈ ℰ (j.1 + 1) \ ℰ j.1 := c.mem_decodeSet_of_mem.mp haj
        have huniq := (hexu (c.elemZF ⟨a, haE⟩) (c.elemZF_mem_groundZF ⟨a, haE⟩)).unique
          ⟨i.2, hzi⟩ ⟨j.2, hzj⟩
        exact hij (Subtype.ext huniq)
      have hS_cov : (⋃ i : Set.Iio κ.ord, S i) = N.E := by
        refine Subset.antisymm (iUnion_subset fun i ↦ hS i) (fun a haE ↦ ?_)
        obtain ⟨ξ, ⟨hξ_lt, hz⟩, _⟩ := hexu (c.elemZF ⟨a, haE⟩) (c.elemZF_mem_groundZF ⟨a, haE⟩)
        exact mem_iUnion.mpr ⟨⟨ξ, hξ_lt⟩, c.mem_decodeSet_iff.mpr ⟨haE, hz⟩⟩
      exact admitsPosCircuitPartition_of_restrict_partition O' hS hS_disj hS_cov hslice_adm

/-- **Sufficiency for Directed Circuit Partitions**: every balanced binary oriented matroid `(M, O)`
(of arbitrary ground-set cardinality) admits a directed circuit partition. -/
theorem admitsDirectedCircuitPartition_of_isBalanced
    {α : Type u} {M : Matroid α} (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) : AdmitsDirectedCircuitPartition O :=
  (admitsDirectedCircuitPartition_iff_admitsPosCircuitPartition O).mpr
    (admitsPosCircuitPartition_of_isBalanced hbin hbal)

/-- **Positive Circuit Partition Theorem**: a binary oriented matroid `(M, O)` admits a partition of
its ground set into positive signed circuits if and only if `O` is balanced. -/
theorem admitsPosCircuitPartition_iff_isBalanced
    {α : Type u} {M : Matroid α} (hbin : M.IsBinary) (O : M.Orientation) :
    AdmitsPosCircuitPartition O ↔ IsBalanced O :=
  ⟨fun h ↦ h.isBalanced_of_isBinary hbin,
    fun h ↦ admitsPosCircuitPartition_of_isBalanced hbin h⟩

/-- **Directed Circuit Partition Theorem**: a binary oriented matroid `(M, O)` admits a partition of
its ground set into directed signed circuits if and only if `O` is balanced. -/
theorem admitsDirectedCircuitPartition_iff_isBalanced
    {α : Type u} {M : Matroid α} (hbin : M.IsBinary) (O : M.Orientation) :
    AdmitsDirectedCircuitPartition O ↔ IsBalanced O :=
  ⟨fun h ↦ h.isBalanced_of_isBinary hbin,
    fun h ↦ admitsDirectedCircuitPartition_of_isBalanced hbin h⟩

end MainTheorem

/-! ### 4. Sharpness and Intended-Domain Benchmarks -/

section Benchmarks

/-- For any nonempty ground set `E`, the free orientation `Orientation.freeOn E` admits no directed
circuit partition because it has no circuits. -/
theorem not_admitsDirectedCircuitPartition_freeOn_of_nonempty
    {α : Type u} {E : Set α} (hE : E.Nonempty) :
    ¬ AdmitsDirectedCircuitPartition (Orientation.freeOn E) := by
  intro hadm
  obtain ⟨𝒜, h𝒜⟩ := admitsDirectedCircuitPartition_iff.mp hadm
  obtain ⟨h𝒜_dir, -, h𝒜_cov⟩ := isDirectedCircuitPartition_iff.mp h𝒜
  obtain ⟨e, heE⟩ := hE
  have he_mem : e ∈ ⋃ C ∈ 𝒜, C.supp := by
    rw [h𝒜_cov, freeOn_ground]
    exact heE
  obtain ⟨C, hC𝒜, -⟩ := mem_iUnion₂.mp he_mem
  have hC_mem := (h𝒜_dir C hC𝒜).1
  rw [Orientation.freeOn_circuits] at hC_mem
  exact notMem_empty C hC_mem

/-- For any nonempty ground set `E`, the free orientation `Orientation.freeOn E` is not balanced. -/
theorem not_isBalanced_freeOn_of_nonempty
    {α : Type u} {E : Set α} (hE : E.Nonempty) :
    ¬ IsBalanced (Orientation.freeOn E) := by
  rw [← admitsDirectedCircuitPartition_iff_isBalanced (isBinary_freeOn E) (Orientation.freeOn E)]
  exact not_admitsDirectedCircuitPartition_freeOn_of_nonempty hE

/-- **Negative Binary Benchmark on `freeOn {(0 : Unit)}`**: the single-coloop matroid
`freeOn {(0 : Unit)}` with its canonical orientation `Orientation.freeOn {(0 : Unit)}` is finitary
and binary with nonempty ground set, yet is neither balanced nor partitionable into directed
circuits. -/
theorem freeOn_unit_not_isBalanced_and_not_admitsDirectedCircuitPartition :
    (Matroid.freeOn ({(0 : Unit)} : Set Unit)).Finitary ∧
      (Matroid.freeOn ({(0 : Unit)} : Set Unit)).IsBinary ∧
      (Matroid.freeOn ({(0 : Unit)} : Set Unit)).E.Nonempty ∧
      ¬ IsBalanced (Orientation.freeOn ({(0 : Unit)} : Set Unit)) ∧
      ¬ AdmitsDirectedCircuitPartition (Orientation.freeOn ({(0 : Unit)} : Set Unit)) :=
  ⟨(isBinary_freeOn _).finitary,
    isBinary_freeOn _,
    by rw [freeOn_ground]; exact singleton_nonempty (0 : Unit),
    not_isBalanced_freeOn_of_nonempty (singleton_nonempty (0 : Unit)),
    not_admitsDirectedCircuitPartition_freeOn_of_nonempty
      (singleton_nonempty (0 : Unit))⟩

private lemma mk_lt_int_eq_mk_gt_int (n : ℤ) :
    #↥{m : ℤ | m < n} = #↥{m : ℤ | n < m} :=
  Cardinal.mk_congr
    { toFun := fun x ↦ ⟨2 * n - x.1, by have hx : x.1 < n := x.2; change n < 2 * n - x.1; omega⟩
      invFun := fun x ↦ ⟨2 * n - x.1, by have hx : n < x.1 := x.2; change 2 * n - x.1 < n; omega⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp; omega)
      right_inv := fun x ↦ Subtype.ext (by dsimp; omega) }

/-- Kaspar's non-binary orientation `kasparOrientation` on `kasparMatroid = unifOn Set.univ 2` (`ℤ`)
is balanced: every signed cocircuit splits `ℤ \ {n}` into `{m | m < n}` and `{m | n < m}`, which
are placed in bijection via `m ↦ 2 * n - m`. -/
theorem isBalanced_kasparOrientation : IsBalanced kasparOrientation := by
  rw [isBalanced_iff]
  intro D hD
  rw [kasparOrientation_cocircuits, mem_kasparCocircuits_iff] at hD
  obtain ⟨n, rfl | rfl⟩ := hD
  · exact SignedSet.isBalanced_iff.mpr (mk_lt_int_eq_mk_gt_int n)
  · exact SignedSet.isBalanced_neg_iff.mpr (SignedSet.isBalanced_iff.mpr (mk_lt_int_eq_mk_gt_int n))

/-- `kasparOrientation` possesses no directed (positive or negative) signed circuit. -/
theorem not_exists_isDirected_circuit_kasparOrientation :
    ¬ ∃ C ∈ kasparOrientation.circuits, C.IsDirected := by
  rintro ⟨C, hC, hdir⟩
  rcases SignedSet.isDirected_iff.mp hdir with hpos | hneg
  · exact not_exists_isPositive_circuit_kasparOrientation ⟨C, hC, hpos⟩
  · exact not_exists_isPositive_circuit_kasparOrientation
      ⟨-C, kasparOrientation.neg_mem hC, SignedSet.isNegative_iff_neg_isPositive.mp hneg⟩

/-- `kasparOrientation` admits no directed circuit partition. -/
theorem not_admitsDirectedCircuitPartition_kasparOrientation :
    ¬ AdmitsDirectedCircuitPartition kasparOrientation := by
  intro hadm
  obtain ⟨𝒜, h𝒜⟩ := admitsDirectedCircuitPartition_iff.mp hadm
  obtain ⟨h𝒜_dir, -, h𝒜_cov⟩ := isDirectedCircuitPartition_iff.mp h𝒜
  have h0 : (0 : ℤ) ∈ ⋃ C ∈ 𝒜, C.supp := by
    rw [h𝒜_cov, kasparMatroid_ground]
    exact mem_univ 0
  obtain ⟨C, hC𝒜, -⟩ := mem_iUnion₂.mp h0
  exact not_exists_isDirected_circuit_kasparOrientation ⟨C, (h𝒜_dir C hC𝒜).1, (h𝒜_dir C hC𝒜).2⟩

/-- **Sharpness of `M.IsBinary` in the Directed Circuit Partition Theorem**: there exists a
finitary (non-binary) matroid `M` on `ℤ` with nonempty ground set and a balanced orientation
`O : M.Orientation` that admits no directed circuit partition. -/
theorem exists_finitary_isBalanced_not_admitsDirectedCircuitPartition :
    ∃ (M : Matroid ℤ) (_ : M.Finitary) (O : M.Orientation),
      M.E.Nonempty ∧
      ¬ M.IsBinary ∧
      IsBalanced O ∧
      ¬ AdmitsDirectedCircuitPartition O :=
  ⟨kasparMatroid, inferInstance, kasparOrientation,
    by rw [kasparMatroid_ground]; exact ⟨0, mem_univ 0⟩,
    not_isBinary_kasparMatroid, isBalanced_kasparOrientation,
    not_admitsDirectedCircuitPartition_kasparOrientation⟩

/-- **Uncountable Joint Witness for Elementary-Submodel Deletion and Directed Circuit Partitions**:
on `(uncountableTriangleMatroid, uncountableTriangleOrientation)`, there exist a regular uncountable
cardinal `Θ`, a ground-set coding `c`, and a proper countable elementary submodel `ℰ ≺ H_ Θ`
satisfying all hypotheses of `isBalanced_delete_decodeSet_of_isElementarySubmodel`,
such that the deleted binary oriented matroid on `uncountableTriangleMatroid ＼ c.decodeSet ℰ` has
uncountable ground set, is balanced, and admits a directed circuit partition via
`admitsDirectedCircuitPartition_iff_isBalanced`. -/
theorem exists_uncountable_elementarySubmodel_delete_isBalanced_witness :
    ∃ (Θ : Cardinal.{u}) (c : GroundZFCoding uncountableTriangleMatroid.{u}.E) (ℰ : ZFSet.{u}),
      Θ.IsRegular ∧
      Cardinal.aleph0 < Θ ∧
      ZFSet.IsElementarySubmodel ℰ (H_ Θ) ∧
      ℰ.card.ord.toZFSet ⊆ ℰ ∧
      c.encodeOrientation uncountableTriangleOrientation.{u} ∈ ℰ ∧
      #(c.decodeSet ℰ) ≤ Cardinal.aleph0 ∧
      Cardinal.aleph0 < #(uncountableTriangleMatroid.{u} ＼ c.decodeSet ℰ).E ∧
      IsBalanced (uncountableTriangleOrientation.{u}.delete (c.decodeSet ℰ)) ∧
      AdmitsDirectedCircuitPartition (uncountableTriangleOrientation.{u}.delete (c.decodeSet ℰ)) :=
  by
  let M := uncountableTriangleMatroid.{u}
  let O := uncountableTriangleOrientation.{u}
  have hbin : M.IsBinary := by
    dsimp only [M]
    rw [uncountableTriangleMatroid_def]
    exact isBinary_triCycleMatroid _
  have hbal : IsBalanced O := by
    have hcoc : O.cocircuits =
        (triCycleOrientation (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType).cocircuits :=
      cocircuits_eq_of_matroid_eq_of_circuits_eq uncountableTriangleMatroid_def
        (uncountableTriangleOrientation_circuits.trans (triCycleOrientation_circuits _).symm)
    rw [isBalanced_iff, hcoc, ← isBalanced_iff]
    exact isBalanced_triCycleOrientation _
  have hM_unc : Cardinal.aleph0 < #M.E := aleph0_lt_mk_uncountableTriangleMatroid_ground
  let Θ := regularCodingBound M.E Cardinal.aleph0
  have hΘ_reg : Θ.IsRegular := isRegular_regularCodingBound M.E Cardinal.aleph0
  have hΘ_gt : Cardinal.aleph0 < Θ := aleph0_lt_regularCodingBound M.E Cardinal.aleph0
  let c : GroundZFCoding M.E := defaultGroundZFCoding M.E
  have hO_H : c.encodeOrientation O ∈ H_ Θ :=
    c.encodeOrientation_mem_hereditarilyLt_regularCodingBound O Cardinal.aleph0
  let seed : ZFSet.{u} := {c.encodeOrientation O}
  have hseed_sub : seed ⊆ H_ Θ := fun z hz ↦ (ZFSet.mem_singleton.mp hz) ▸ hO_H
  have hseed_card : seed.card ≤ Cardinal.aleph0 :=
    ZFSet.card_singleton.trans_le Cardinal.one_le_aleph0
  obtain ⟨ℰ, hℰ, hseed_ℰ, hℰ_card⟩ :=
    ZFSet.exists_isElementarySubmodel_hereditarilyLt_card_eq le_rfl hΘ_gt hseed_sub hseed_card
  have hcard_sub : ℰ.card.ord.toZFSet ⊆ ℰ := by
    rw [hℰ_card, Cardinal.ord_aleph0]
    intro z hz
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hγ
    exact hℰ.nat_toZFSet_mem hΘ_gt.le n
  have hO_ℰ : c.encodeOrientation O ∈ ℰ := hseed_ℰ (ZFSet.mem_singleton.mpr rfl)
  have hdec_le : #(c.decodeSet ℰ) ≤ Cardinal.aleph0 := by
    rw [c.mk_decodeSet ℰ]
    exact (ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.mp hz).1).trans_eq hℰ_card
  have hdel_unc : Cardinal.aleph0 < #(M ＼ c.decodeSet ℰ).E := by
    rw [delete_ground]
    have hcard_eq : #↥(M.E \ c.decodeSet ℰ) = #M.E :=
      mk_sdiff_eq_of_lt hM_unc.le (hdec_le.trans_lt hM_unc)
    rwa [hcard_eq]
  have hdel_bal : IsBalanced (O.delete (c.decodeSet ℰ)) :=
    isBalanced_delete_decodeSet_of_isElementarySubmodel hbal c hΘ_gt hℰ hcard_sub hO_ℰ
  have hdel_adm : AdmitsDirectedCircuitPartition (O.delete (c.decodeSet ℰ)) :=
    (admitsDirectedCircuitPartition_iff_isBalanced (hbin.delete _)
      (O.delete (c.decodeSet ℰ))).mpr hdel_bal
  exact ⟨Θ, c, ℰ, hΘ_reg, hΘ_gt, hℰ, hcard_sub, hO_ℰ, hdec_le, hdel_unc, hdel_bal, hdel_adm⟩

/-- On the finite binary oriented matroid `(unif 2 3, unifTwoThreeOrientation)` and `F = {0}`, the
signed cocircuit signature `(unifTwoThreeOrientation.delete {0}).cocircuits` of the deletion is not
equal to the family obtained by filtering `D.supp \ {0}` via contraction cocircuits
`((unif 2 3) ／ {0}).IsCocircuit (D.supp \ {0})`. -/
theorem delete_cocircuits_unifTwoThree_ne_contract_cocircuits :
    (unifTwoThreeOrientation.delete ({0} : Set (Fin 3))).cocircuits ≠
      {D' : SignedSet (Fin 3) | ∃ D ∈ unifTwoThreeOrientation.cocircuits,
        ((unif 2 3) ／ ({0} : Set (Fin 3))).IsCocircuit (D.supp \ {0}) ∧
        D' = D.restrict ((unif 2 3).E \ {0})} := by
  intro hEq
  have h12_coc : (unif 2 3).IsCocircuit ({1, 2} : Set (Fin 3)) := by
    rw [isCocircuit_def, unif_dual_eq (by omega), show 3 - 2 = 1 from rfl, unif_isCircuit_iff]
    rw [encard_pair (by decide)]; norm_num
  have h01_coc : (unif 2 3).IsCocircuit ({0, 1} : Set (Fin 3)) := by
    rw [isCocircuit_def, unif_dual_eq (by omega), show 3 - 2 = 1 from rfl, unif_isCircuit_iff]
    rw [encard_pair (by decide)]; norm_num
  obtain ⟨D, hD, hDsupp⟩ :=
    unifTwoThreeOrientation.isSignature_cocircuits.exists_mem_supp_eq h12_coc
  have hdisj : Disjoint ({1, 2} : Set (Fin 3)) ({0} : Set (Fin 3)) := by
    rw [disjoint_singleton_right, mem_insert_iff, mem_singleton_iff]
    decide
  have hsdiff : D.supp \ ({0} : Set (Fin 3)) = {1, 2} := by
    rw [hDsupp, hdisj.sdiff_eq_left]
  have hcon_coc : ((unif 2 3) ／ ({0} : Set (Fin 3))).IsCocircuit (D.supp \ {0}) := by
    rw [contract_isCocircuit_iff, hsdiff]
    exact ⟨h12_coc, hdisj⟩
  let D' : SignedSet (Fin 3) := D.restrict ((unif 2 3).E \ {0})
  have hD'_rhs : D' ∈ {D' : SignedSet (Fin 3) | ∃ D ∈ unifTwoThreeOrientation.cocircuits,
      ((unif 2 3) ／ ({0} : Set (Fin 3))).IsCocircuit (D.supp \ {0}) ∧
      D' = D.restrict ((unif 2 3).E \ {0})} := ⟨D, hD, hcon_coc, rfl⟩
  have hD'_lhs : D' ∈ (unifTwoThreeOrientation.delete ({0} : Set (Fin 3))).cocircuits :=
    hEq.symm ▸ hD'_rhs
  have hdel_coc : ((unif 2 3) ＼ ({0} : Set (Fin 3))).IsCocircuit D'.supp :=
    (unifTwoThreeOrientation.delete ({0} : Set (Fin 3))).isCocircuit_of_mem hD'_lhs
  have hD'supp : D'.supp = {1, 2} := by
    dsimp only [D']
    rw [SignedSet.supp_restrict, hDsupp]
    refine Subset.antisymm inter_subset_left fun x hx ↦ ⟨hx, h12_coc.subset_ground hx, ?_⟩
    exact disjoint_left.mp hdisj hx
  rw [hD'supp] at hdel_coc
  obtain ⟨D₁, hD₁sub, hD₁coc⟩ := h01_coc.exists_subset_delete_isCocircuit (F := {0})
    ⟨1, mem_insert_of_mem 0 (mem_singleton 1), by simp only [mem_singleton_iff]; decide⟩
  have hD₁_sub_1 : D₁ ⊆ ({1} : Set (Fin 3)) := fun x hx ↦ by
    rcases (hD₁sub hx).1 with rfl | h1
    · exact ((hD₁sub hx).2 rfl).elim
    · exact h1
  have h1_sub_12 : ({1} : Set (Fin 3)) ⊆ {1, 2} := fun _ hx ↦
    mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp hx))
  have hD₁_eq : D₁ = {1, 2} :=
    hD₁coc.isCircuit.eq_of_subset_isCircuit hdel_coc.isCircuit (hD₁_sub_1.trans h1_sub_12)
  have h2_mem : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
    hD₁_sub_1 (hD₁_eq.symm ▸ mem_insert_of_mem 1 (mem_singleton 2))
  exact absurd (mem_singleton_iff.mp h2_mem) (by decide)

end Benchmarks

end Papers.arxiv_2406_12811
