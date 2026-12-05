module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11508.Combinatorial

/-!
# Subset-Tuple Equivalences and Small-Parameter Evaluations

Explicit subset-tuple bijections for the overpartition and overpartition-pair families `F`, `A`,
`AProse`, `B`, `C`, and `D`, concrete evaluations at small `n`, and the counterexample witness
at `n = 2` for Definition 2 of George E. Andrews and Mohamed El Bachraoui,
*"Legendre theorems for certain overpartitions and overpartition pairs"* (`arXiv:2412.11508v1`).

## Main declarations

- `Papers.arxiv_2412_11508.F_G_four_examples`, `A_three_examples`, `B_three_examples`,
  `C_three_examples`, `D_four_examples`, `D_five_examples`, `erratum1_witness`: concrete
  evaluations at small `n` and counterexample witness for the omitted strict bound in Definition 2.
- `Papers.arxiv_2412_11508.F'_eq_sum_tuple`, `G'_eq_sum_tuple`, `A'_eq_sum_tuple`,
  `A''_eq_sum_tuple`, `B'_eq_sum_tuple`, `C'_eq_sum_tuple`, `D'_eq_sum_tuple`: finite-sum
  representations over 4-tuples of subset specifications.

## Source correspondence

Corresponds to Section 2 (`\label{sec combinatorial}`, Definitions 1–5 and concrete examples) of
`main.tex` (`arXiv:2412.11508v1`).

## Formalization Notes

- `erratum1_witness` witnesses that the literal Definition 2 prose (`AProse`) omits the strict
  lower bound `s(\pi) < a` on overlined parts of `\lambda_2`, giving `AProse' 2 = -1` and
  `AProse'' 2 = 1` instead of `A' 2 = 0` and `A'' 2 = 0`.
- `A_three_examples`, `B_three_examples`, `C_three_examples`, and `D_four_examples` verify the
  corrected values for the typographical slips in the Section 2 numerical examples (`A₀(3)` vs
  `A₁(3)` label swap, repeated `B₀(3)` label for `B₁(3)`, `((\bar{2}), (\bar{1}))` for
  `((\bar{1}), (\bar{2}))` in `C(3)`, and `D(4) = 4` rather than `5`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11508

open Nat.Partition

/-! ### Subset-Tuple Bijections for Combinatorial Families -/

private theorem overpartition_parts_toFinset_eq {k : ℕ}
    (x : {x // x ∈ distinctOverpartitions k}) :
    x.1.1.parts.toFinset =
      (distinctOverpartitionsEquiv k x).1.1 ∪ (distinctOverpartitionsEquiv k x).1.2 := by
  have hx := mem_distinctOverpartitions.mp x.2
  have hle : x.1.2.val ≤ x.1.1.parts :=
    (Multiset.le_iff_subset x.1.2.nodup).mpr fun _ ha ↦
      Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hx.1) ha)
  ext a
  rw [distinctOverpartitionsEquiv_apply_fst, distinctOverpartitionsEquiv_apply_snd,
    Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset]
  conv_lhs => rw [← Multiset.sub_add_cancel hle, add_comm]
  rw [Multiset.mem_add]
  simp only [Finset.mem_val]

private theorem overpartitionSmallestPart_eq_of_mem {k : ℕ}
    (x : {x // x ∈ distinctOverpartitions k}) (m : ℕ)
    (hm : m + 1 ∈ (distinctOverpartitionsEquiv k x).1.1)
    (h1 : ∀ a ∈ (distinctOverpartitionsEquiv k x).1.1, m + 1 ≤ a)
    (h2 : ∀ a ∈ (distinctOverpartitionsEquiv k x).1.2, m + 1 ≤ a) :
    overpartitionSmallestPart x.1 = m + 1 := by
  have hset := overpartition_parts_toFinset_eq x
  have hne : x.1.1.parts.toFinset.Nonempty := by
    rw [hset]; exact ⟨m + 1, Finset.mem_union_left _ hm⟩
  rw [overpartitionSmallestPart_def, dite_eq_left hne, Finset.min'_eq_iff]
  refine ⟨by rw [hset]; exact Finset.mem_union_left _ hm, fun a ha ↦ ?_⟩
  rw [hset, Finset.mem_union] at ha
  exact ha.elim (h1 a) (h2 a)

private theorem smallestPart_eq_of_mem {n : ℕ} (π : DistinctOverpartitionPair n) (m : ℕ)
    (hm : m + 1 ∈ (distinctOverpartitionPairsEquiv n π).1.1.1)
    (h1 : ∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.1.1, m + 1 ≤ a)
    (h2 : ∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.1.2, m + 1 ≤ a)
    (h3 : ∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.2.1, m + 1 ≤ a)
    (h4 : ∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.2.2, m + 1 ≤ a) :
    smallestPart π = m + 1 := by
  have hπ := mem_distinctOverpartitionPairs.mp π.2
  have hs1 := overpartition_parts_toFinset_eq ⟨π.1.2.1, hπ.1⟩
  have hs2 := overpartition_parts_toFinset_eq ⟨π.1.2.2, hπ.2⟩
  simp only [distinctOverpartitionPairsEquiv_apply_fst_fst,
    distinctOverpartitionPairsEquiv_apply_fst_snd,
    distinctOverpartitionPairsEquiv_apply_snd_fst,
    distinctOverpartitionPairsEquiv_apply_snd_snd] at hm h1 h2 h3 h4
  have hne : (π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset).Nonempty := by
    rw [hs1]; exact ⟨m + 1, Finset.mem_union_left _ (Finset.mem_union_left _ hm)⟩
  rw [smallestPart_def, dite_eq_left hne, Finset.min'_eq_iff]
  refine ⟨by rw [hs1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hm), fun a ha ↦ ?_⟩
  rw [Finset.mem_union, hs1, hs2, Finset.mem_union, Finset.mem_union] at ha
  rcases ha with (ha | ha) | (ha | ha)
  · exact h1 a ha
  · exact h2 a ha
  · exact h3 a ha
  · exact h4 a ha

private theorem mem_pair_le_of_smallestPart {n : ℕ} (π : DistinctOverpartitionPair n) (s : ℕ)
    (hs : smallestPart π = s)
    (hne : (π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset).Nonempty) :
    (∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.1.1, s ≤ a) ∧
    (∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.1.2, s ≤ a) ∧
    (∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.2.1, s ≤ a) ∧
    (∀ a ∈ (distinctOverpartitionPairsEquiv n π).1.2.2, s ≤ a) := by
  have hπ := mem_distinctOverpartitionPairs.mp π.2
  have hs1 := overpartition_parts_toFinset_eq ⟨π.1.2.1, hπ.1⟩
  have hs2 := overpartition_parts_toFinset_eq ⟨π.1.2.2, hπ.2⟩
  have hmin : ∀ a ∈ π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset, s ≤ a := fun a ha ↦ by
    rw [← hs, smallestPart_def, dite_eq_left hne]
    exact Finset.min'_le _ a ha
  simp only [distinctOverpartitionPairsEquiv_apply_fst_fst,
    distinctOverpartitionPairsEquiv_apply_fst_snd,
    distinctOverpartitionPairsEquiv_apply_snd_fst,
    distinctOverpartitionPairsEquiv_apply_snd_snd]
  refine ⟨fun a ha ↦ hmin a ?_, fun a ha ↦ hmin a ?_, fun a ha ↦ hmin a ?_,
    fun a ha ↦ hmin a ?_⟩
  · rw [Finset.mem_union, hs1]; exact Or.inl (Finset.mem_union_left _ ha)
  · rw [Finset.mem_union, hs1]; exact Or.inl (Finset.mem_union_right _ ha)
  · rw [Finset.mem_union, hs2]; exact Or.inr (Finset.mem_union_left _ ha)
  · rw [Finset.mem_union, hs2]; exact Or.inr (Finset.mem_union_right _ ha)

private theorem card_filter_eq_of_bij {α β : Type*} {S : Finset α} {T : Finset β}
    (toFun : α → β) (invFun : (b : β) → b ∈ T → α)
    (hmap : ∀ a ∈ S, toFun a ∈ T)
    (hinv_mem : ∀ b (hb : b ∈ T), invFun b hb ∈ S)
    (hleft : ∀ a (ha : a ∈ S), invFun (toFun a) (hmap a ha) = a)
    (hright : ∀ b (hb : b ∈ T), toFun (invFun b hb) = b)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a ∈ S, P a ↔ Q (toFun a)) :
    (S.filter P).card = (T.filter Q).card := by
  refine Finset.card_bij (fun a _ ↦ toFun a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hmap a ha.1, (hPQ a ha.1).mp ha.2⟩
  · intro a₁ ha₁ a₂ ha₂ h
    have h1 := (Finset.mem_filter.mp ha₁).1
    have h2 := (Finset.mem_filter.mp ha₂).1
    rw [← hleft a₁ h1]
    simp_rw [h]
    exact hleft a₂ h2
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨invFun b hb.1, Finset.mem_filter.mpr ⟨hinv_mem b hb.1, ?_⟩, hright b hb.1⟩
    rw [hPQ (invFun b hb.1) (hinv_mem b hb.1), hright b hb.1]
    exact hb.2

private theorem card_eq_of_bij {α β : Type*} {S : Finset α} {T : Finset β}
    (toFun : α → β) (invFun : (b : β) → b ∈ T → α)
    (hmap : ∀ a ∈ S, toFun a ∈ T)
    (hinv_mem : ∀ b (hb : b ∈ T), invFun b hb ∈ S)
    (hleft : ∀ a (ha : a ∈ S), invFun (toFun a) (hmap a ha) = a)
    (hright : ∀ b (hb : b ∈ T), toFun (invFun b hb) = b) :
    S.card = T.card := by
  classical
  simpa using card_filter_eq_of_bij toFun invFun hmap hinv_mem hleft hright
    (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)

/-- Pair of `FactorSpec` descriptors for the overlined and non-overlined parts of `FSet` with
smallest part `m + 1`. -/
def FSpecs (negO negN : Bool) (m : ℕ) : FactorSpec × FactorSpec :=
  (FactorSpec.inf (m + 2) (by omega) negO, FactorSpec.fin (m + 1) (m + 1) (by omega) negN)

theorem FSpecs_def (negO negN : Bool) (m : ℕ) :
    FSpecs negO negN m =
      (FactorSpec.inf (m + 2) (by omega) negO,
        FactorSpec.fin (m + 1) (m + 1) (by omega) negN) := rfl

/-- Finite set of subset pairs `(m, (O', N))` in bijection with `FSet n`. -/
def FTupleSet (n : ℕ) : Finset (ℕ × (Finset ℕ × Finset ℕ)) :=
  TupleFinset2 (fun m ↦ m + 1) (fun m ↦ (FSpecs true true m).1)
    (fun m ↦ (FSpecs true true m).2) n

theorem FTupleSet_def (n : ℕ) :
    FTupleSet n = TupleFinset2 (fun m ↦ m + 1) (fun m ↦ (FSpecs true true m).1)
      (fun m ↦ (FSpecs true true m).2) n := rfl

private def FToTuple {n : ℕ} (x : Nat.Partition n × Finset ℕ) : ℕ × (Finset ℕ × Finset ℕ) :=
  let m := overpartitionSmallestPart x - 1
  (m, (x.2.erase (m + 1), (x.1.parts - x.2.val).toFinset))

private def FOfTuple {n : ℕ} (t : ℕ × (Finset ℕ × Finset ℕ)) (ht : t ∈ FTupleSet n) :
    Nat.Partition n × Finset ℕ :=
  let m := t.1
  let O := insert (m + 1) t.2.1
  let N := t.2.2
  ⟨⟨O.val + N.val,
    fun ha ↦ by
      simp only [FTupleSet_def, TupleFinset2_def, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_map, Finset.mem_filter, Finset.mem_product] at ht
      obtain ⟨m', _, ⟨O', N'⟩, ⟨⟨hO', hN'⟩, hsum⟩, hmk⟩ := ht
      have hmk1 := Prod.mk.inj hmk; obtain rfl := hmk1.1
      have hmk2 := Prod.mk.inj hmk1.2; obtain rfl := hmk2.1; obtain rfl := hmk2.2
      have hO'_p := (mem_factorSpec_finset_of_sum_le (by omega)).mp hO'
      have hN'_p := (mem_factorSpec_finset_of_sum_le (by omega)).mp hN'
      rcases Multiset.mem_add.mp ha with ha | ha
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · omega
        · have := hO'_p _ ha; omega
      · have := (hN'_p _ ha).1; omega,
    by
      simp only [FTupleSet_def, TupleFinset2_def, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_map, Finset.mem_filter, Finset.mem_product] at ht
      obtain ⟨m', _, ⟨O', N'⟩, ⟨⟨hO', _⟩, hsum⟩, hmk⟩ := ht
      have hmk1 := Prod.mk.inj hmk; obtain rfl := hmk1.1
      have hmk2 := Prod.mk.inj hmk1.2; obtain rfl := hmk2.1; obtain rfl := hmk2.2
      have hO'_p := (mem_factorSpec_finset_of_sum_le (by omega)).mp hO'
      have hnot : t.1 + 1 ∉ t.2.1 := fun h ↦ by have := hO'_p _ h; omega
      have hsum' : O.sum id + N.sum id = n := by
        rw [Finset.sum_insert hnot]; simp only [id_eq] at hsum ⊢; omega
      rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum] at hsum'
      simpa only [Multiset.map_id, Multiset.sum_add] using hsum'⟩, O⟩

private theorem FSet_card_filter_eq (n : ℕ)
    (P : Nat.Partition n × Finset ℕ → Prop) (Q : ℕ × (Finset ℕ × Finset ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x ∈ FSet n, P x ↔ Q (FToTuple x)) :
    ((FSet n).filter P).card = ((FTupleSet n).filter Q).card := by
  have hmap : ∀ x ∈ FSet n, FToTuple x ∈ FTupleSet n := fun x hx ↦ by
    rw [mem_FSet] at hx
    have hdx := mem_distinctOverpartitions.mp hx.1
    have hpos : 0 < overpartitionSmallestPart x :=
      x.1.parts_pos (Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx.1) hx.2.1))
    set m := overpartitionSmallestPart x - 1
    have hm_eq : m + 1 = overpartitionSmallestPart x := Nat.sub_add_cancel hpos
    have hset := overpartition_parts_toFinset_eq ⟨x, hx.1⟩
    have hne : x.1.parts.toFinset.Nonempty := ⟨m + 1,
      hm_eq ▸ (isOverpartition_iff.mp hdx.1) hx.2.1⟩
    have hle_all : ∀ a ∈ x.1.parts.toFinset, m + 1 ≤ a := fun a ha ↦ by
      rw [hm_eq, overpartitionSmallestPart_def, dite_eq_left hne]
      exact Finset.min'_le _ a ha
    have hO' : ∀ a ∈ x.2.erase (m + 1), m + 2 ≤ a := fun a ha ↦ by
      have hle := hle_all a
        (by rw [hset]; exact Finset.mem_union_left _ (Finset.mem_of_mem_erase ha))
      have hne1 := Finset.ne_of_mem_erase ha
      omega
    have hN : ∀ a ∈ (x.1.parts - x.2.val).toFinset, m + 1 ≤ a ∧ a < (m + 1) + (m + 1) :=
      fun a ha ↦ by have := hx.2.2 a (Multiset.mem_toFinset.mp ha); omega
    have hsum : (m + 1) + (x.2.erase (m + 1)).sum id +
        (x.1.parts - x.2.val).toFinset.sum id = n := by
      have hmem : m + 1 ∈ x.2 := by rw [hm_eq]; exact hx.2.1
      have hadd := Finset.add_sum_erase x.2 id hmem
      have hy := (distinctOverpartitionsEquiv n ⟨x, hx.1⟩).2.2.2
      rw [distinctOverpartitionsEquiv_apply_fst, distinctOverpartitionsEquiv_apply_snd] at hy
      simp only [id_eq] at hadd hy ⊢
      omega
    have hO_le : (x.2.erase (m + 1)).sum id ≤ n - (m + 1) := by omega
    have hN_le : (x.1.parts - x.2.val).toFinset.sum id ≤ n - (m + 1) := by omega
    simp only [FTupleSet_def, TupleFinset2_def, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_map, Finset.mem_filter, Finset.mem_product, FToTuple]
    refine ⟨m, by omega, (x.2.erase (m + 1), (x.1.parts - x.2.val).toFinset),
      ⟨⟨?_, ?_⟩, hsum⟩, rfl⟩
    · rw [mem_factorSpec_finset_of_sum_le hO_le]; exact hO'
    · rw [mem_factorSpec_finset_of_sum_le hN_le]; exact hN
  have hinv_mem : ∀ t (ht : t ∈ FTupleSet n), FOfTuple t ht ∈ FSet n := by
    rintro ⟨m0, O0, N0⟩ ht
    have ht' := ht
    simp only [FTupleSet_def, TupleFinset2_def, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_map, Finset.mem_filter, Finset.mem_product] at ht'
    obtain ⟨m, _, ⟨O', N⟩, ⟨⟨hO', hN⟩, hsum⟩, hmk⟩ := ht'
    have hmk1 := Prod.mk.inj hmk; obtain rfl := hmk1.1
    have hmk2 := Prod.mk.inj hmk1.2; obtain rfl := hmk2.1; obtain rfl := hmk2.2
    have hO'_p := (mem_factorSpec_finset_of_sum_le (by omega)).mp hO'
    have hN_p := (mem_factorSpec_finset_of_sum_le (by omega)).mp hN
    have hdx : FOfTuple (m, (O', N)) ht ∈ distinctOverpartitions n := by
      rw [mem_distinctOverpartitions, isOverpartition_iff]
      refine ⟨fun a ha ↦ Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha)), ?_⟩
      dsimp only [FOfTuple]
      rw [add_tsub_cancel_left]
      exact N.nodup
    have hset := overpartition_parts_toFinset_eq ⟨FOfTuple (m, (O', N)) ht, hdx⟩
    have hne : (FOfTuple (m, (O', N)) ht).1.parts.toFinset.Nonempty := by
      rw [hset]; exact ⟨m + 1, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
    have hs : overpartitionSmallestPart (FOfTuple (m, (O', N)) ht) = m + 1 := by
      rw [overpartitionSmallestPart_def, dite_eq_left hne, Finset.min'_eq_iff]
      refine ⟨by rw [hset]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        fun a ha ↦ ?_⟩
      rw [hset, Finset.mem_union] at ha
      rcases ha with ha | ha
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_rfl
        · have := hO'_p a ha; omega
      · exact (hN_p a (by simpa [FOfTuple] using ha)).1
    rw [mem_FSet]
    refine ⟨hdx, by rw [hs]; exact Finset.mem_insert_self _ _, fun a ha ↦ ?_⟩
    have ha' : a ∈ N := by simpa [FOfTuple, nonOverlinedParts_def] using ha
    have := hN_p a ha'
    omega
  have hleft : ∀ x (hx : x ∈ FSet n), FOfTuple (FToTuple x) (hmap x hx) = x := fun x hx ↦ by
    rw [mem_FSet] at hx
    have hdx := mem_distinctOverpartitions.mp hx.1
    have hle : x.2.val ≤ x.1.parts :=
      (Multiset.le_iff_subset x.2.nodup).mpr fun _ ha ↦
        Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx.1) ha)
    have hpos : 0 < overpartitionSmallestPart x :=
      x.1.parts_pos (Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx.1) hx.2.1))
    have hS : insert (overpartitionSmallestPart x - 1 + 1)
        (x.2.erase (overpartitionSmallestPart x - 1 + 1)) = x.2 := by
      rw [Nat.sub_add_cancel hpos]; exact Finset.insert_erase hx.2.1
    have hdedup : (x.1.parts - x.2.val).toFinset.val = x.1.parts - x.2.val :=
      Multiset.dedup_eq_self.mpr hdx.2
    ext1
    · refine Nat.Partition.ext ?_
      dsimp only [FOfTuple, FToTuple]
      rw [hS, hdedup, add_comm, Multiset.sub_add_cancel hle]
    · exact hS
  have hright : ∀ t (ht : t ∈ FTupleSet n), FToTuple (FOfTuple t ht) = t := by
    rintro ⟨m0, O0, N0⟩ ht
    have ht' := ht
    simp only [FTupleSet_def, TupleFinset2_def, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_map, Finset.mem_filter, Finset.mem_product] at ht'
    obtain ⟨m, _, ⟨O', N⟩, ⟨⟨hO', hN⟩, hsum⟩, hmk⟩ := ht'
    have hmk1 := Prod.mk.inj hmk; obtain rfl := hmk1.1
    have hmk2 := Prod.mk.inj hmk1.2; obtain rfl := hmk2.1; obtain rfl := hmk2.2
    have hO'_p := (mem_factorSpec_finset_of_sum_le (by omega)).mp hO'
    have hN_p := (mem_factorSpec_finset_of_sum_le (by omega)).mp hN
    have hnot : m + 1 ∉ O' := fun h ↦ by have := hO'_p _ h; omega
    have hs : overpartitionSmallestPart (FOfTuple (m, (O', N)) ht) = m + 1 := by
      have hset := overpartition_parts_toFinset_eq
        ⟨FOfTuple (m, (O', N)) ht, (mem_FSet.mp (hinv_mem _ ht)).1⟩
      have hne : (FOfTuple (m, (O', N)) ht).1.parts.toFinset.Nonempty := by
        rw [hset]; exact ⟨m + 1, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
      rw [overpartitionSmallestPart_def, dite_eq_left hne, Finset.min'_eq_iff]
      refine ⟨by rw [hset]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        fun a ha ↦ ?_⟩
      rw [hset, Finset.mem_union] at ha
      rcases ha with ha | ha
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_rfl
        · have := hO'_p a ha; omega
      · exact (hN_p a (by simpa [FOfTuple] using ha)).1
    ext1
    · change overpartitionSmallestPart (FOfTuple (m, (O', N)) ht) - 1 = m
      rw [hs, Nat.add_sub_cancel]
    · ext1
      · change (insert (m + 1) O').erase
          (overpartitionSmallestPart (FOfTuple (m, (O', N)) ht) - 1 + 1) = O'
        rw [hs, Nat.add_sub_cancel]; exact Finset.erase_insert hnot
      · ext a; simp [FToTuple, FOfTuple]
  exact card_filter_eq_of_bij FToTuple FOfTuple hmap hinv_mem hleft hright P Q hPQ

private theorem FSet_part_counts {n : ℕ} {x : Nat.Partition n × Finset ℕ} (hx : x ∈ FSet n) :
    x.1.parts.card = (FToTuple x).2.1.card + (FToTuple x).2.2.card + 1 ∧
    x.2.card = (FToTuple x).2.1.card + 1 := by
  rw [mem_FSet] at hx
  have hdx := mem_distinctOverpartitions.mp hx.1
  have hle : x.2.val ≤ x.1.parts :=
    (Multiset.le_iff_subset x.2.nodup).mpr fun _ ha ↦
      Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx.1) ha)
  have hdedup : (x.1.parts - x.2.val).toFinset.card = (x.1.parts - x.2.val).card :=
    congrArg Multiset.card (Multiset.dedup_eq_self.mpr hdx.2)
  have hcard_add : (x.1.parts - x.2.val).card + x.2.card = x.1.parts.card :=
    (Multiset.card_add _ _).symm.trans (congrArg Multiset.card (Multiset.sub_add_cancel hle))
  have herase := Finset.card_erase_add_one hx.2.1
  have hpos : 0 < overpartitionSmallestPart x :=
    x.1.parts_pos (Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx.1) hx.2.1))
  dsimp only [FToTuple]
  rw [Nat.sub_add_cancel hpos, hdedup]
  omega

private theorem F_eq_card_tuple (n : ℕ) : F n = (FTupleSet n).card := by
  classical
  simpa [F_def] using FSet_card_filter_eq n (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)

private theorem F₀_eq_card_tuple (n : ℕ) :
    F₀ n = ((FTupleSet n).filter fun t ↦ Even (t.2.1.card + t.2.2.card + 1)).card :=
  FSet_card_filter_eq n _ _ fun x hx ↦ by rw [(FSet_part_counts hx).1]

private theorem F₁_eq_card_tuple (n : ℕ) :
    F₁ n = ((FTupleSet n).filter fun t ↦ Odd (t.2.1.card + t.2.2.card + 1)).card :=
  FSet_card_filter_eq n _ _ fun x hx ↦ by rw [(FSet_part_counts hx).1]

private theorem G₀_eq_card_tuple (n : ℕ) :
    G₀ n = ((FTupleSet n).filter fun t ↦ Even (t.2.1.card + 1)).card :=
  FSet_card_filter_eq n _ _ fun x hx ↦ by rw [(FSet_part_counts hx).2]

private theorem G₁_eq_card_tuple (n : ℕ) :
    G₁ n = ((FTupleSet n).filter fun t ↦ Odd (t.2.1.card + 1)).card :=
  FSet_card_filter_eq n _ _ fun x hx ↦ by rw [(FSet_part_counts hx).2]

theorem F'_eq_sum_tuple (n : ℕ) :
    F' n = ∑ t ∈ FTupleSet n,
      (FSpecs true true t.1).1.weight t.2.1 * (FSpecs true true t.1).2.weight t.2.2 := by
  rw [F'_def, F₁_eq_card_tuple, F₀_eq_card_tuple,
    ← sum_negOnePow_succ_filter_even_odd (FTupleSet n) fun t ↦ t.2.1.card + t.2.2.card]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [FSpecs_def, FactorSpec.weight_def, FactorSpec.neg_inf, FactorSpec.neg_fin,
    FactorSpec.sign_true, pow_add]

theorem G'_eq_sum_tuple (n : ℕ) :
    G' n = ∑ t ∈ FTupleSet n,
      (FSpecs true false t.1).1.weight t.2.1 * (FSpecs true false t.1).2.weight t.2.2 := by
  rw [G'_def, G₁_eq_card_tuple, G₀_eq_card_tuple,
    ← sum_negOnePow_succ_filter_even_odd (FTupleSet n) fun t ↦ t.2.1.card]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [FSpecs_def, FactorSpec.weight_def, FactorSpec.neg_inf, FactorSpec.neg_fin,
    FactorSpec.sign_true, FactorSpec.sign_false, one_pow, mul_one]

private theorem pair_part_counts {n : ℕ} (π : DistinctOverpartitionPair n) :
    let q := (distinctOverpartitionPairsEquiv n π).1
    totalParts π = q.1.1.card + q.1.2.card + q.2.1.card + q.2.2.card ∧
    nonOverlinedPartsCount π = q.1.2.card + q.2.2.card := by
  have hπ := mem_distinctOverpartitionPairs.mp π.2
  have hcard : ∀ {k : ℕ} (x : {x // x ∈ distinctOverpartitions k}),
      x.1.1.parts.card =
        (distinctOverpartitionsEquiv k x).1.1.card + (distinctOverpartitionsEquiv k x).1.2.card ∧
      (nonOverlinedParts x.1).card = (distinctOverpartitionsEquiv k x).1.2.card := by
    intro k x
    have hx := mem_distinctOverpartitions.mp x.2
    have hle : x.1.2.val ≤ x.1.1.parts :=
      (Multiset.le_iff_subset x.1.2.nodup).mpr fun _ ha ↦
        Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hx.1) ha)
    have hdedup : (x.1.1.parts - x.1.2.val).toFinset.card = (x.1.1.parts - x.1.2.val).card :=
      congrArg Multiset.card (Multiset.dedup_eq_self.mpr hx.2)
    have hadd : (x.1.1.parts - x.1.2.val).card + x.1.2.card = x.1.1.parts.card :=
      (Multiset.card_add _ _).symm.trans (congrArg Multiset.card (Multiset.sub_add_cancel hle))
    refine ⟨?_, ?_⟩
    · simp only [distinctOverpartitionsEquiv_apply_fst, distinctOverpartitionsEquiv_apply_snd,
        hdedup]
      omega
    · simp only [distinctOverpartitionsEquiv_apply_snd, nonOverlinedParts_def, hdedup]
  have c1 := hcard ⟨π.1.2.1, hπ.1⟩
  have c2 := hcard ⟨π.1.2.2, hπ.2⟩
  refine ⟨?_, ?_⟩
  · rw [totalParts_def, c1.1, c2.1]
    change (distinctOverpartitionPairsEquiv n π).1.1.1.card +
      (distinctOverpartitionPairsEquiv n π).1.1.2.card +
      ((distinctOverpartitionPairsEquiv n π).1.2.1.card +
        (distinctOverpartitionPairsEquiv n π).1.2.2.card) = _
    omega
  · rw [nonOverlinedPartsCount_def, c1.2, c2.2]; rfl

private noncomputable def pairToTuple {n : ℕ} (doubleO₂ : Bool)
    (π : DistinctOverpartitionPair n) :
    ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) :=
  let m := smallestPart π - 1
  let q := (distinctOverpartitionPairsEquiv n π).1
  (m, (q.1.1.erase (m + 1), q.1.2, if doubleO₂ then q.2.1.erase (m + 1) else q.2.1, q.2.2))

private lemma mem_factorSpec_finset_mono {k M : ℕ} {sp : FactorSpec} {S : Finset ℕ}
    (hkM : k ≤ M) (hS : S ∈ sp.finset k) : S ∈ sp.finset M := by
  rw [mem_factorSpec_finset_iff] at hS ⊢
  exact ⟨hS.1, fun x hx ↦ (hS.2 x hx).trans hkM⟩

private theorem pair_card_filter_eq (n : ℕ) (S : Finset (DistinctOverpartitionPair n))
    (doubleO₂ : Bool) (s : ℕ → Fin 4 → FactorSpec)
    (hs_pos : ∀ m i T, T ∈ (s m i).finset n → ∀ a ∈ T, m + 1 ≤ a)
    (hs0 : ∀ m T, T ∈ (s m 0).finset n → ∀ a ∈ T, m + 2 ≤ a)
    (hs2 : doubleO₂ = true → ∀ m T, T ∈ (s m 2).finset n → ∀ a ∈ T, m + 2 ≤ a)
    (hiff : ∀ π : DistinctOverpartitionPair n,
      let q := (distinctOverpartitionPairsEquiv n π).1
      π ∈ S ↔ ∃ m : ℕ, smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
        (doubleO₂ = true → m + 1 ∈ q.2.1) ∧
        (s m 0).memPred (q.1.1.erase (m + 1)) ∧ (s m 1).memPred q.1.2 ∧
        (s m 2).memPred (if doubleO₂ then q.2.1.erase (m + 1) else q.2.1) ∧
        (s m 3).memPred q.2.2)
    (P : DistinctOverpartitionPair n → Prop)
    (Q : ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ π ∈ S, P π ↔ Q (pairToTuple doubleO₂ π)) :
    (S.filter P).card =
      ((TupleFinset4 (fun m ↦ (if doubleO₂ then 2 else 1) * (m + 1)) s n).filter Q).card := by
  let T := TupleFinset4 (fun m ↦ (if doubleO₂ then 2 else 1) * (m + 1)) s n
  have hmap : ∀ π ∈ S, pairToTuple doubleO₂ π ∈ T := fun π hπ ↦ by
    obtain ⟨m', hm_sp, hm1, hm2, h0, h1, h2, h3⟩ := (hiff π).mp hπ
    have hm_eq : smallestPart π - 1 = m' := by omega
    let q := (distinctOverpartitionPairsEquiv n π).1
    have hq := (distinctOverpartitionPairsEquiv n π).2
    have hsum : (if doubleO₂ then 2 else 1) * (m' + 1) +
        (q.1.1.erase (m' + 1)).sum id + q.1.2.sum id +
        (if doubleO₂ then q.2.1.erase (m' + 1) else q.2.1).sum id + q.2.2.sum id = n := by
      have hadd1 := Finset.add_sum_erase q.1.1 id hm1
      have htot := hq.2.2
      dsimp only [q] at hadd1 htot ⊢
      cases hd : doubleO₂
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, id_eq] at hadd1 htot ⊢; omega
      · have hadd2 := Finset.add_sum_erase (distinctOverpartitionPairsEquiv n π).1.2.1 id (hm2 hd)
        simp only [↓reduceIte, two_mul, id_eq] at hadd1 hadd2 htot ⊢; omega
    have hm_lt : m' < n := by cases doubleO₂ <;> simp at hsum ⊢ <;> omega
    have hle0 : (q.1.1.erase (m' + 1)).sum id ≤ n - (if doubleO₂ then 2 else 1) * (m' + 1) := by
      omega
    have hle1 : q.1.2.sum id ≤ n - (if doubleO₂ then 2 else 1) * (m' + 1) := by omega
    have hle2 : (if doubleO₂ then q.2.1.erase (m' + 1) else q.2.1).sum id ≤
        n - (if doubleO₂ then 2 else 1) * (m' + 1) := by omega
    have hle3 : q.2.2.sum id ≤ n - (if doubleO₂ then 2 else 1) * (m' + 1) := by omega
    simp only [T, TupleFinset4_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Finset.mem_filter, Finset.mem_product, pairToTuple, hm_eq]
    refine ⟨m', hm_lt,
      (q.1.1.erase (m' + 1), q.1.2, if doubleO₂ then q.2.1.erase (m' + 1) else q.2.1, q.2.2),
      ⟨⟨?_, ?_, ?_, ?_⟩, hsum⟩, rfl⟩
    · rw [mem_factorSpec_finset_of_sum_le hle0]; exact h0
    · rw [mem_factorSpec_finset_of_sum_le hle1]; exact h1
    · rw [mem_factorSpec_finset_of_sum_le hle2]; exact h2
    · rw [mem_factorSpec_finset_of_sum_le hle3]; exact h3
  let invFun : (t : ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ)) →
      t ∈ T → DistinctOverpartitionPair n := fun ⟨m, O₁', N₁', O₂', N₂'⟩ ht ↦
    let O₁ := insert (m + 1) O₁'
    let O₂ := if doubleO₂ then insert (m + 1) O₂' else O₂'
    (distinctOverpartitionPairsEquiv n).symm ⟨((O₁, N₁'), (O₂, N₂')), by
      have ht' := ht
      simp only [T, TupleFinset4_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
        Finset.mem_filter, Finset.mem_product] at ht'
      obtain ⟨m', _, ⟨O₁'', N₁'', O₂'', N₂''⟩, ⟨⟨h0, h1, h2, h3⟩, hsum⟩, hmk⟩ := ht'
      have hmk1 := Prod.mk.inj hmk
      have hmk2 := Prod.mk.inj hmk1.2
      have hmk3 := Prod.mk.inj hmk2.2
      have hmk4 := Prod.mk.inj hmk3.2
      rw [hmk1.1, hmk2.1, hmk3.1, hmk4.1, hmk4.2] at h0 h1 h2 h3 hsum
      have h0n : O₁' ∈ (s m 0).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h0
      have h1n : N₁' ∈ (s m 1).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h1
      have h2n : O₂' ∈ (s m 2).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h2
      have h3n : N₂' ∈ (s m 3).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h3
      have hnot1 : m + 1 ∉ O₁' := fun h ↦ by have := hs0 m _ h0n _ h; omega
      refine ⟨⟨fun a ha ↦ ?_, fun a ha ↦ by have := hs_pos m 1 _ h1n a ha; omega⟩,
        ⟨fun a ha ↦ ?_, fun a ha ↦ by have := hs_pos m 3 _ h3n a ha; omega⟩, ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha <;>
          [omega; exact by have := hs_pos m 0 _ h0n a ha; omega]
      · cases hd : doubleO₂
        · simp only [O₂, hd, Bool.false_eq_true, ↓reduceIte] at ha
          have := hs_pos m 2 _ h2n a ha; omega
        · simp only [O₂, hd, ↓reduceIte, Finset.mem_insert] at ha
          rcases ha with rfl | ha <;> [omega; exact by have := hs_pos m 2 _ h2n a ha; omega]
      · cases hd : doubleO₂
        · simp only [O₁, O₂, hd, Bool.false_eq_true, ↓reduceIte, Finset.sum_insert hnot1,
            one_mul, id_eq] at hsum ⊢
          omega
        · have hnot2 : m + 1 ∉ O₂' := fun h ↦ by have := hs2 hd m _ h2n _ h; omega
          simp only [O₁, O₂, hd, ↓reduceIte, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
            two_mul, id_eq] at hsum ⊢
          omega⟩
  have hinv_props : ∀ t (ht : t ∈ T), invFun t ht ∈ S ∧ pairToTuple doubleO₂ (invFun t ht) = t := by
    rintro ⟨m, O₁', N₁, O₂', N₂⟩ ht
    have ht' := ht
    simp only [T, TupleFinset4_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Finset.mem_filter, Finset.mem_product] at ht'
    obtain ⟨m', _, ⟨O₁'', N₁'', O₂'', N₂''⟩, ⟨⟨h0, h1, h2, h3⟩, _⟩, hmk⟩ := ht'
    have hmk1 := Prod.mk.inj hmk
    have hmk2 := Prod.mk.inj hmk1.2
    have hmk3 := Prod.mk.inj hmk2.2
    have hmk4 := Prod.mk.inj hmk3.2
    rw [hmk1.1, hmk2.1, hmk3.1, hmk4.1, hmk4.2] at h0 h1 h2 h3
    have h0n : O₁' ∈ (s m 0).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h0
    have h1n : N₁ ∈ (s m 1).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h1
    have h2n : O₂' ∈ (s m 2).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h2
    have h3n : N₂ ∈ (s m 3).finset n := mem_factorSpec_finset_mono (Nat.sub_le _ _) h3
    have h0p : (s m 0).memPred O₁' := (mem_factorSpec_finset_iff.mp h0n).1
    have h1p : (s m 1).memPred N₁ := (mem_factorSpec_finset_iff.mp h1n).1
    have h2p : (s m 2).memPred O₂' := (mem_factorSpec_finset_iff.mp h2n).1
    have h3p : (s m 3).memPred N₂ := (mem_factorSpec_finset_iff.mp h3n).1
    have hnot1 : m + 1 ∉ O₁' := fun h ↦ by have := hs0 m _ h0n _ h; omega
    let O₁ := insert (m + 1) O₁'
    let O₂ := if doubleO₂ then insert (m + 1) O₂' else O₂'
    have hO₁_le : ∀ a ∈ O₁, m + 1 ≤ a := fun a ha ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · exact hs_pos m 0 _ h0n a ha
    have hO₂_le : ∀ a ∈ O₂, m + 1 ≤ a := fun a ha ↦ by
      cases hd : doubleO₂
      · simp only [O₂, hd, Bool.false_eq_true, ↓reduceIte] at ha
        exact hs_pos m 2 _ h2n a ha
      · simp only [O₂, hd, ↓reduceIte, Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact le_rfl
        · exact hs_pos m 2 _ h2n a ha
    have hq_eq : (distinctOverpartitionPairsEquiv n (invFun (m, (O₁', N₁, O₂', N₂)) ht)).1 =
        ((O₁, N₁), (O₂, N₂)) :=
      congrArg Subtype.val ((distinctOverpartitionPairsEquiv n).apply_symm_apply _)
    have hsp : smallestPart (invFun (m, (O₁', N₁, O₂', N₂)) ht) = m + 1 :=
      smallestPart_eq_of_mem _ m (by rw [hq_eq]; exact Finset.mem_insert_self _ _)
        (fun a ha ↦ by rw [hq_eq] at ha; exact hO₁_le a ha)
        (fun a ha ↦ by rw [hq_eq] at ha; exact hs_pos m 1 _ h1n a ha)
        (fun a ha ↦ by rw [hq_eq] at ha; exact hO₂_le a ha)
        (fun a ha ↦ by rw [hq_eq] at ha; exact hs_pos m 3 _ h3n a ha)
    refine ⟨(hiff _).mpr ⟨m, hsp, by rw [hq_eq]; exact Finset.mem_insert_self _ _,
      fun hd ↦ by rw [hq_eq]; simp [O₂, hd], ?_⟩, ?_⟩
    · rw [hq_eq]; dsimp only; rw [Finset.erase_insert hnot1]
      refine ⟨h0p, h1p, ?_, h3p⟩
      cases hd : doubleO₂
      · simp [O₂, hd, h2p]
      · have hnot2 : m + 1 ∉ O₂' := fun h ↦ by have := hs2 hd m _ h2n _ h; omega
        simp [O₂, hd, Finset.erase_insert hnot2, h2p]
    · simp only [pairToTuple, hsp, Nat.add_sub_cancel, hq_eq]
      dsimp only [O₁]
      rw [Finset.erase_insert hnot1]
      cases hd : doubleO₂
      · simp only [O₂, hd, Bool.false_eq_true, ↓reduceIte]
      · have hnot2 : m + 1 ∉ O₂' := fun h ↦ by have := hs2 hd m _ h2n _ h; omega
        simp only [O₂, hd, ↓reduceIte, Finset.erase_insert hnot2]
  have hleft : ∀ π (hπ : π ∈ S), invFun (pairToTuple doubleO₂ π) (hmap π hπ) = π := fun π hπ ↦ by
    obtain ⟨m', hm_sp, hm1, hm2, _⟩ := (hiff π).mp hπ
    have hm_eq : smallestPart π - 1 = m' := by omega
    have h_eq1 : insert (smallestPart π - 1 + 1)
        ((distinctOverpartitionPairsEquiv n π).1.1.1.erase (smallestPart π - 1 + 1)) =
        (distinctOverpartitionPairsEquiv n π).1.1.1 := by
      rw [hm_eq]; exact Finset.insert_erase hm1
    have h_eq2 : (if doubleO₂ then insert (smallestPart π - 1 + 1)
        (if doubleO₂ then (distinctOverpartitionPairsEquiv n π).1.2.1.erase (smallestPart π - 1 + 1)
          else (distinctOverpartitionPairsEquiv n π).1.2.1)
        else (if doubleO₂ then
          (distinctOverpartitionPairsEquiv n π).1.2.1.erase (smallestPart π - 1 + 1)
          else (distinctOverpartitionPairsEquiv n π).1.2.1)) =
        (distinctOverpartitionPairsEquiv n π).1.2.1 := by
      cases hd : doubleO₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, hm_eq]; exact Finset.insert_erase (hm2 hd)
    dsimp only [invFun, pairToTuple]
    refine Eq.trans ?_ ((distinctOverpartitionPairsEquiv n).symm_apply_apply π)
    congr 1
    ext1
    exact Prod.ext (Prod.ext h_eq1 rfl) (Prod.ext h_eq2 rfl)
  exact card_filter_eq_of_bij (pairToTuple doubleO₂) invFun hmap
    (fun t ht ↦ (hinv_props t ht).1) hleft (fun t ht ↦ (hinv_props t ht).2) P Q hPQ

private theorem pair_part_counts_tuple {n : ℕ} {S : Finset (DistinctOverpartitionPair n)}
    {doubleO₂ : Bool} {s : ℕ → Fin 4 → FactorSpec}
    (hiff : ∀ π : DistinctOverpartitionPair n,
      let q := (distinctOverpartitionPairsEquiv n π).1
      π ∈ S ↔ ∃ m : ℕ, smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
        (doubleO₂ = true → m + 1 ∈ q.2.1) ∧
        (s m 0).memPred (q.1.1.erase (m + 1)) ∧ (s m 1).memPred q.1.2 ∧
        (s m 2).memPred (if doubleO₂ then q.2.1.erase (m + 1) else q.2.1) ∧
        (s m 3).memPred q.2.2)
    {π : DistinctOverpartitionPair n} (hπ : π ∈ S) :
    let t := pairToTuple doubleO₂ π
    totalParts π = t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card +
      (if doubleO₂ then 2 else 1) ∧
    nonOverlinedPartsCount π = t.2.2.1.card + t.2.2.2.2.card := by
  obtain ⟨htot, hnon⟩ := pair_part_counts π
  obtain ⟨m, hm_sp, hm1, hm2, _⟩ := (hiff π).mp hπ
  have hm_eq : smallestPart π - 1 = m := by omega
  have he1 := Finset.card_erase_add_one hm1
  dsimp only [pairToTuple]
  rw [hm_eq]
  cases hd : doubleO₂
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have he2 := Finset.card_erase_add_one (hm2 hd)
    simp only [↓reduceIte]; omega

/-- Four-factor `FactorSpec` family for `ASet` and `DSet` with smallest part `m + 1`. -/
def specsA (negO negN : Bool) (m : ℕ) : Fin 4 → FactorSpec
  | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) negO
  | ⟨1, _⟩ => FactorSpec.inf (m + 2) (by omega) negN
  | ⟨2, _⟩ => FactorSpec.inf (m + 2) (by omega) negO
  | ⟨3, _⟩ => FactorSpec.fin (m + 1) (m + 1) (by omega) negN

theorem specsA_def (negO negN : Bool) (m : ℕ) :
    specsA negO negN m = fun
      | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) negO
      | ⟨1, _⟩ => FactorSpec.inf (m + 2) (by omega) negN
      | ⟨2, _⟩ => FactorSpec.inf (m + 2) (by omega) negO
      | ⟨3, _⟩ => FactorSpec.fin (m + 1) (m + 1) (by omega) negN := rfl

/-- Four-factor `FactorSpec` family for the literal-prose variant `AProseSet` with smallest part
`m + 1`. -/
def specsAProse (negO negN : Bool) (m : ℕ) : Fin 4 → FactorSpec
  | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) negO
  | ⟨1, _⟩ => FactorSpec.inf (m + 2) (by omega) negN
  | ⟨2, _⟩ => FactorSpec.inf (m + 1) (by omega) negO
  | ⟨3, _⟩ => FactorSpec.fin (m + 1) (m + 1) (by omega) negN

theorem specsAProse_def (negO negN : Bool) (m : ℕ) :
    specsAProse negO negN m = fun
      | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) negO
      | ⟨1, _⟩ => FactorSpec.inf (m + 2) (by omega) negN
      | ⟨2, _⟩ => FactorSpec.inf (m + 1) (by omega) negO
      | ⟨3, _⟩ => FactorSpec.fin (m + 1) (m + 1) (by omega) negN := rfl

/-- Four-factor `FactorSpec` family for `BSet` with smallest part `m + 1`. -/
def specsB (m : ℕ) : Fin 4 → FactorSpec
  | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) false
  | ⟨1, _⟩ => FactorSpec.inf (m + 2) (by omega) true
  | ⟨2, _⟩ => FactorSpec.inf (m + 2) (by omega) false
  | ⟨3, _⟩ => FactorSpec.fin (m + 2) (m + 1) (by omega) true

theorem specsB_def (m : ℕ) :
    specsB m = fun
      | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) false
      | ⟨1, _⟩ => FactorSpec.inf (m + 2) (by omega) true
      | ⟨2, _⟩ => FactorSpec.inf (m + 2) (by omega) false
      | ⟨3, _⟩ => FactorSpec.fin (m + 2) (m + 1) (by omega) true := rfl

/-- Four-factor `FactorSpec` family for `CSet` with smallest part `m + 1`. -/
def specsC (m : ℕ) : Fin 4 → FactorSpec
  | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) true
  | ⟨1, _⟩ => FactorSpec.inf (m + 1) (by omega) true
  | ⟨2, _⟩ => FactorSpec.inf (m + 2) (by omega) true
  | ⟨3, _⟩ => FactorSpec.fin (m + 1) (m + 1) (by omega) true

theorem specsC_def (m : ℕ) :
    specsC m = fun
      | ⟨0, _⟩ => FactorSpec.inf (m + 2) (by omega) true
      | ⟨1, _⟩ => FactorSpec.inf (m + 1) (by omega) true
      | ⟨2, _⟩ => FactorSpec.inf (m + 2) (by omega) true
      | ⟨3, _⟩ => FactorSpec.fin (m + 1) (m + 1) (by omega) true := rfl

private theorem pair_smallest_elim {n : ℕ} (π : DistinctOverpartitionPair n)
    (h2 : smallestPart π ∈ π.1.2.1.2) :
    let q := (distinctOverpartitionPairsEquiv n π).1
    let m := smallestPart π - 1
    smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
      (∀ a ∈ q.1.1.erase (m + 1), m + 2 ≤ a) ∧
      (∀ a ∈ q.1.2, m + 1 ≤ a) ∧ (∀ a ∈ q.2.1, m + 1 ≤ a) ∧ (∀ a ∈ q.2.2, m + 1 ≤ a) := by
  have hπ := mem_distinctOverpartitionPairs.mp π.2
  have hpos : 0 < smallestPart π :=
    (distinctOverpartitionsEquiv π.1.1.1 ⟨π.1.2.1, hπ.1⟩).2.1 _ h2
  have hm : smallestPart π = smallestPart π - 1 + 1 := (Nat.sub_add_cancel hpos).symm
  have hne : (π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset).Nonempty := by
    rw [overpartition_parts_toFinset_eq ⟨π.1.2.1, hπ.1⟩]
    exact ⟨smallestPart π, Finset.mem_union_left _ (Finset.mem_union_left _ h2)⟩
  obtain ⟨ha1, ha2, ha3, ha4⟩ := mem_pair_le_of_smallestPart π _ hm hne
  refine ⟨hm, by rw [← hm]; exact h2, fun a ha ↦ ?_, ha2, ha3, ha4⟩
  have hne1 := Finset.ne_of_mem_erase ha
  have hle1 := ha1 a (Finset.mem_of_mem_erase ha)
  omega

private theorem pair_smallest_intro {n : ℕ} (π : DistinctOverpartitionPair n) (m : ℕ)
    (hsp : smallestPart π = m + 1)
    (hm : m + 1 ∈ (distinctOverpartitionPairsEquiv n π).1.1.1) :
    smallestPart π = overpartitionSmallestPart π.1.2.1 ∧ smallestPart π ∈ π.1.2.1.2 := by
  have hπ := mem_distinctOverpartitionPairs.mp π.2
  have hne : (π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset).Nonempty := by
    rw [overpartition_parts_toFinset_eq ⟨π.1.2.1, hπ.1⟩]
    exact ⟨m + 1, Finset.mem_union_left _ (Finset.mem_union_left _ hm)⟩
  obtain ⟨ha1, ha2, _, _⟩ := mem_pair_le_of_smallestPart π (m + 1) hsp hne
  have hs1 : overpartitionSmallestPart π.1.2.1 = m + 1 :=
    overpartitionSmallestPart_eq_of_mem ⟨π.1.2.1, hπ.1⟩ m hm ha1 ha2
  exact ⟨hsp.trans hs1.symm, by rw [hsp]; exact hm⟩

private theorem ASet_iff_tuple (n : ℕ) (π : DistinctOverpartitionPair n) :
    let q := (distinctOverpartitionPairsEquiv n π).1
    π ∈ ASet n ↔ ∃ m : ℕ, smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
      (false = true → m + 1 ∈ q.2.1) ∧
      (specsA true true m 0).memPred (q.1.1.erase (m + 1)) ∧
      (specsA true true m 1).memPred q.1.2 ∧
      (specsA true true m 2).memPred (if false then q.2.1.erase (m + 1) else q.2.1) ∧
      (specsA true true m 3).memPred q.2.2 := by
  rw [mem_ASet]
  constructor
  · rintro ⟨_, h2, h3, h4, h5⟩
    obtain ⟨hm, hm1, hO1, _, _, _⟩ := pair_smallest_elim π h2
    refine ⟨smallestPart π - 1, hm, hm1, fun h ↦ Bool.noConfusion h, hO1, fun a ha ↦ ?_,
      fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have := h3 a (Multiset.mem_toFinset.mp ha); omega
    · have := h4 a ha; omega
    · have := h5 a (Multiset.mem_toFinset.mp ha); omega
  · rintro ⟨m, hsp, hm, _, _, h1, h2, h3⟩
    obtain ⟨hs1, hs2⟩ := pair_smallest_intro π m hsp hm
    refine ⟨hs1, hs2, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have := h1 a (Multiset.mem_toFinset.mpr ha); omega
    · have := h2 a ha; omega
    · have := h3 a (Multiset.mem_toFinset.mpr ha); omega

private theorem ASet_card_filter_eq (n : ℕ)
    (P : DistinctOverpartitionPair n → Prop)
    (Q : ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ π ∈ ASet n, P π ↔ Q (pairToTuple false π)) :
    ((ASet n).filter P).card =
      ((TupleFinset4 (fun m ↦ m + 1) (specsA true true) n).filter Q).card := by
  simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
    pair_card_filter_eq n (ASet n) false (specsA true true)
      (fun m i T hT a ha ↦ by
        fin_cases i <;> simp only [specsA_def, FactorSpec.finset_inf, FactorSpec.finset_fin,
          Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc, le_min_iff] at hT <;>
          have := hT ha <;> omega)
      (fun m T hT a ha ↦ by
        simp only [specsA_def, FactorSpec.finset_inf, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at hT
        have := hT ha; omega)
      (fun h ↦ Bool.noConfusion h) (ASet_iff_tuple n) P Q hPQ

private theorem AProseSet_iff_tuple (n : ℕ) (π : DistinctOverpartitionPair n) :
    let q := (distinctOverpartitionPairsEquiv n π).1
    π ∈ AProseSet n ↔ ∃ m : ℕ, smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
      (false = true → m + 1 ∈ q.2.1) ∧
      (specsAProse true true m 0).memPred (q.1.1.erase (m + 1)) ∧
      (specsAProse true true m 1).memPred q.1.2 ∧
      (specsAProse true true m 2).memPred (if false then q.2.1.erase (m + 1) else q.2.1) ∧
      (specsAProse true true m 3).memPred q.2.2 := by
  rw [mem_AProseSet]
  constructor
  · rintro ⟨_, h2, h3, h4⟩
    obtain ⟨hm, hm1, hO1, _, ha3, _⟩ := pair_smallest_elim π h2
    refine ⟨smallestPart π - 1, hm, hm1, fun h ↦ Bool.noConfusion h, hO1, fun a ha ↦ ?_,
      ha3, fun a ha ↦ ?_⟩
    · have := h3 a (Multiset.mem_toFinset.mp ha); omega
    · have := h4 a (Multiset.mem_toFinset.mp ha); omega
  · rintro ⟨m, hsp, hm, _, _, h1, _, h3⟩
    obtain ⟨hs1, hs2⟩ := pair_smallest_intro π m hsp hm
    refine ⟨hs1, hs2, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have := h1 a (Multiset.mem_toFinset.mpr ha); omega
    · have := h3 a (Multiset.mem_toFinset.mpr ha); omega

private theorem AProseSet_card_filter_eq (n : ℕ)
    (P : DistinctOverpartitionPair n → Prop)
    (Q : ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ π ∈ AProseSet n, P π ↔ Q (pairToTuple false π)) :
    ((AProseSet n).filter P).card =
      ((TupleFinset4 (fun m ↦ m + 1) (specsAProse true true) n).filter Q).card := by
  simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
    pair_card_filter_eq n (AProseSet n) false (specsAProse true true)
      (fun m i T hT a ha ↦ by
        fin_cases i <;> simp only [specsAProse_def, FactorSpec.finset_inf,
          FactorSpec.finset_fin, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc,
          le_min_iff] at hT <;> have := hT ha <;> omega)
      (fun m T hT a ha ↦ by
        simp only [specsAProse_def, FactorSpec.finset_inf, Finset.mem_powerset,
          Finset.subset_iff, Finset.mem_Icc] at hT
        have := hT ha; omega)
      (fun h ↦ Bool.noConfusion h) (AProseSet_iff_tuple n) P Q hPQ

private theorem BSet_iff_tuple (n : ℕ) (π : DistinctOverpartitionPair n) :
    let q := (distinctOverpartitionPairsEquiv n π).1
    π ∈ BSet n ↔ ∃ m : ℕ, smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
      (false = true → m + 1 ∈ q.2.1) ∧
      (specsB m 0).memPred (q.1.1.erase (m + 1)) ∧
      (specsB m 1).memPred q.1.2 ∧
      (specsB m 2).memPred (if false then q.2.1.erase (m + 1) else q.2.1) ∧
      (specsB m 3).memPred q.2.2 := by
  have hπ := mem_distinctOverpartitionPairs.mp π.2
  have hdx1 := mem_distinctOverpartitions.mp hπ.1
  have hdx2 := mem_distinctOverpartitions.mp hπ.2
  have hle1 : π.1.2.1.2.val ≤ π.1.2.1.1.parts :=
    (Multiset.le_iff_subset π.1.2.1.2.nodup).mpr fun _ ha ↦
      Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx1.1) ha)
  have hle2 : π.1.2.2.2.val ≤ π.1.2.2.1.parts :=
    (Multiset.le_iff_subset π.1.2.2.2.nodup).mpr fun _ ha ↦
      Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx2.1) ha)
  have hded1 : (π.1.2.1.1.parts - π.1.2.1.2.val).toFinset.val =
      π.1.2.1.1.parts - π.1.2.1.2.val :=
    Multiset.dedup_eq_self.mpr hdx1.2
  have hded2 : (π.1.2.2.1.parts - π.1.2.2.2.val).toFinset.val =
      π.1.2.2.1.parts - π.1.2.2.2.val :=
    Multiset.dedup_eq_self.mpr hdx2.2
  have hp1 : π.1.2.1.1.parts = (distinctOverpartitionPairsEquiv n π).1.1.1.val +
      (distinctOverpartitionPairsEquiv n π).1.1.2.val := by
    change π.1.2.1.1.parts = π.1.2.1.2.val + (π.1.2.1.1.parts - π.1.2.1.2.val).toFinset.val
    rw [hded1]
    exact (Multiset.sub_add_cancel hle1).symm.trans (add_comm _ _)
  have hp2 : π.1.2.2.1.parts = (distinctOverpartitionPairsEquiv n π).1.2.1.val +
      (distinctOverpartitionPairsEquiv n π).1.2.2.val := by
    change π.1.2.2.1.parts = π.1.2.2.2.val + (π.1.2.2.1.parts - π.1.2.2.2.val).toFinset.val
    rw [hded2]
    exact (Multiset.sub_add_cancel hle2).symm.trans (add_comm _ _)
  rw [mem_BSet]
  constructor
  · rintro ⟨_, h2, hcnt, h4⟩
    obtain ⟨hm, hm1, hO1, ha2, ha3, ha4⟩ := pair_smallest_elim π h2
    set m := smallestPart π - 1
    have hcnt' : (distinctOverpartitionPairsEquiv n π).1.1.1.val.count (m + 1) +
        (distinctOverpartitionPairsEquiv n π).1.1.2.val.count (m + 1) +
        (distinctOverpartitionPairsEquiv n π).1.2.1.val.count (m + 1) +
        (distinctOverpartitionPairsEquiv n π).1.2.2.val.count (m + 1) = 1 := by
      rw [hp1, hp2, hm] at hcnt
      simp only [Multiset.count_add] at hcnt
      omega
    have hc1 : (distinctOverpartitionPairsEquiv n π).1.1.1.val.count (m + 1) = 1 :=
      Multiset.count_eq_one_of_mem (distinctOverpartitionPairsEquiv n π).1.1.1.nodup hm1
    have hn2 : m + 1 ∉ (distinctOverpartitionPairsEquiv n π).1.1.2 := fun h ↦ by
      have := Multiset.count_pos.mpr h; omega
    have hn3 : m + 1 ∉ (distinctOverpartitionPairsEquiv n π).1.2.1 := fun h ↦ by
      have := Multiset.count_pos.mpr h; omega
    have hn4 : m + 1 ∉ (distinctOverpartitionPairsEquiv n π).1.2.2 := fun h ↦ by
      have := Multiset.count_pos.mpr h; omega
    refine ⟨m, hm, hm1, fun h ↦ Bool.noConfusion h, hO1,
      fun a ha ↦ by have := ha2 a ha; have : a ≠ m + 1 := fun e ↦ hn2 (e ▸ ha); omega,
      fun a ha ↦ by have := ha3 a ha; have : a ≠ m + 1 := fun e ↦ hn3 (e ▸ ha); omega,
      fun a ha ↦ by
        have := ha4 a ha
        have hle := h4 a (Multiset.mem_toFinset.mp ha)
        have : a ≠ m + 1 := fun e ↦ hn4 (e ▸ ha)
        omega⟩
  · rintro ⟨m, hsp, hm, _, _, h1, h2, h3⟩
    obtain ⟨hs1, hs2⟩ := pair_smallest_intro π m hsp hm
    have hc1 : (distinctOverpartitionPairsEquiv n π).1.1.1.val.count (m + 1) = 1 :=
      Multiset.count_eq_one_of_mem (distinctOverpartitionPairsEquiv n π).1.1.1.nodup hm
    have hc2 : (distinctOverpartitionPairsEquiv n π).1.1.2.val.count (m + 1) = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ by have := h1 _ h; omega
    have hc3 : (distinctOverpartitionPairsEquiv n π).1.2.1.val.count (m + 1) = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ by have := h2 _ h; omega
    have hc4 : (distinctOverpartitionPairsEquiv n π).1.2.2.val.count (m + 1) = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ by have := (h3 _ h).1; omega
    refine ⟨hs1, hs2, ?_, fun a ha ↦ ?_⟩
    · rw [hp1, hp2, hsp]
      simp only [Multiset.count_add, hc1, hc2, hc3, hc4]
    · have := (h3 a (Multiset.mem_toFinset.mpr ha)).2; omega

private theorem BSet_card_filter_eq (n : ℕ)
    (P : DistinctOverpartitionPair n → Prop)
    (Q : ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ π ∈ BSet n, P π ↔ Q (pairToTuple false π)) :
    ((BSet n).filter P).card =
      ((TupleFinset4 (fun m ↦ m + 1) specsB n).filter Q).card := by
  simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
    pair_card_filter_eq n (BSet n) false specsB
      (fun m i T hT a ha ↦ by
        fin_cases i <;> simp only [specsB_def, FactorSpec.finset_inf, FactorSpec.finset_fin,
          Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc, le_min_iff] at hT <;>
          have := hT ha <;> omega)
      (fun m T hT a ha ↦ by
        simp only [specsB_def, FactorSpec.finset_inf, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at hT
        have := hT ha; omega)
      (fun h ↦ Bool.noConfusion h) (BSet_iff_tuple n) P Q hPQ

private theorem CSet_iff_tuple (n : ℕ) (π : DistinctOverpartitionPair n) :
    let q := (distinctOverpartitionPairsEquiv n π).1
    π ∈ CSet n ↔ ∃ m : ℕ, smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
      (false = true → m + 1 ∈ q.2.1) ∧
      (specsC m 0).memPred (q.1.1.erase (m + 1)) ∧
      (specsC m 1).memPred q.1.2 ∧
      (specsC m 2).memPred (if false then q.2.1.erase (m + 1) else q.2.1) ∧
      (specsC m 3).memPred q.2.2 := by
  rw [mem_CSet]
  constructor
  · rintro ⟨_, h2, h3, h4⟩
    obtain ⟨hm, hm1, hO1, ha2, _, ha4⟩ := pair_smallest_elim π h2
    refine ⟨smallestPart π - 1, hm, hm1, fun h ↦ Bool.noConfusion h, hO1, ha2,
      fun a ha ↦ by have := h3 a ha; omega,
      fun a ha ↦ by have := ha4 a ha; have := h4 a (Multiset.mem_toFinset.mp ha); omega⟩
  · rintro ⟨m, hsp, hm, _, _, _, h2, h3⟩
    obtain ⟨hs1, hs2⟩ := pair_smallest_intro π m hsp hm
    refine ⟨hs1, hs2, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have := h2 a ha; omega
    · have := (h3 a (Multiset.mem_toFinset.mpr ha)).2; omega

private theorem CSet_card_filter_eq (n : ℕ)
    (P : DistinctOverpartitionPair n → Prop)
    (Q : ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ π ∈ CSet n, P π ↔ Q (pairToTuple false π)) :
    ((CSet n).filter P).card =
      ((TupleFinset4 (fun m ↦ m + 1) specsC n).filter Q).card := by
  simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
    pair_card_filter_eq n (CSet n) false specsC
      (fun m i T hT a ha ↦ by
        fin_cases i <;> simp only [specsC_def, FactorSpec.finset_inf, FactorSpec.finset_fin,
          Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc, le_min_iff] at hT <;>
          have := hT ha <;> omega)
      (fun m T hT a ha ↦ by
        simp only [specsC_def, FactorSpec.finset_inf, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at hT
        have := hT ha; omega)
      (fun h ↦ Bool.noConfusion h) (CSet_iff_tuple n) P Q hPQ

private theorem DSet_iff_tuple (n : ℕ) (π : DistinctOverpartitionPair n) :
    let q := (distinctOverpartitionPairsEquiv n π).1
    π ∈ DSet n ↔ ∃ m : ℕ, smallestPart π = m + 1 ∧ m + 1 ∈ q.1.1 ∧
      (true = true → m + 1 ∈ q.2.1) ∧
      (specsA true true m 0).memPred (q.1.1.erase (m + 1)) ∧
      (specsA true true m 1).memPred q.1.2 ∧
      (specsA true true m 2).memPred (if true then q.2.1.erase (m + 1) else q.2.1) ∧
      (specsA true true m 3).memPred q.2.2 := by
  rw [mem_DSet]
  constructor
  · rintro ⟨_, _, h3, h4, h5, h6⟩
    obtain ⟨hm, hm1, hO1, _, ha3, _⟩ := pair_smallest_elim π h3
    set m := smallestPart π - 1
    refine ⟨m, hm, hm1, fun _ ↦ by rw [← hm]; exact h4, hO1,
      fun a ha ↦ by have := h5 a (Multiset.mem_toFinset.mp ha); omega,
      fun a ha ↦ ?_,
      fun a ha ↦ by have := h6 a (Multiset.mem_toFinset.mp ha); omega⟩
    have hne1 := Finset.ne_of_mem_erase ha
    have hle1 := ha3 a (Finset.mem_of_mem_erase ha)
    omega
  · rintro ⟨m, hsp, hm1, hm2, _, h1, _, h3⟩
    have hm2' := hm2 rfl
    obtain ⟨hs1, hs3⟩ := pair_smallest_intro π m hsp hm1
    have hπ := mem_distinctOverpartitionPairs.mp π.2
    have hne : (π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset).Nonempty := by
      rw [overpartition_parts_toFinset_eq ⟨π.1.2.1, hπ.1⟩]
      exact ⟨m + 1, Finset.mem_union_left _ (Finset.mem_union_left _ hm1)⟩
    obtain ⟨_, _, ha3, ha4⟩ := mem_pair_le_of_smallestPart π (m + 1) hsp hne
    have hs2 : overpartitionSmallestPart π.1.2.2 = m + 1 :=
      overpartitionSmallestPart_eq_of_mem ⟨π.1.2.2, hπ.2⟩ m hm2' ha3 ha4
    refine ⟨hs1, hsp.trans hs2.symm, hs3, by rw [hsp]; exact hm2',
      fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have := h1 a (Multiset.mem_toFinset.mpr ha); omega
    · have := h3 a (Multiset.mem_toFinset.mpr ha); omega

private theorem DSet_card_filter_eq (n : ℕ)
    (P : DistinctOverpartitionPair n → Prop)
    (Q : ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ π ∈ DSet n, P π ↔ Q (pairToTuple true π)) :
    ((DSet n).filter P).card =
      ((TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) n).filter Q).card := by
  simpa only [↓reduceIte] using
    pair_card_filter_eq n (DSet n) true (specsA true true)
      (fun m i T hT a ha ↦ by
        fin_cases i <;> simp only [specsA_def, FactorSpec.finset_inf, FactorSpec.finset_fin,
          Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc, le_min_iff] at hT <;>
          have := hT ha <;> omega)
      (fun m T hT a ha ↦ by
        simp only [specsA_def, FactorSpec.finset_inf, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at hT
        have := hT ha; omega)
      (fun _ m T hT a ha ↦ by
        simp only [specsA_def, FactorSpec.finset_inf, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at hT
        have := hT ha; omega)
      (DSet_iff_tuple n) P Q hPQ

theorem A'_eq_sum_tuple (n : ℕ) :
    A' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) (specsA true true) n,
      (specsA true true t.1 0).weight t.2.1 * (specsA true true t.1 1).weight t.2.2.1 *
        (specsA true true t.1 2).weight t.2.2.2.1 * (specsA true true t.1 3).weight t.2.2.2.2 := by
  have h1 := ASet_card_filter_eq n (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (ASet_iff_tuple n) h).1
  have h0 := ASet_card_filter_eq n (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (ASet_iff_tuple n) h).1
  have hsum := sum_negOnePow_succ_filter_even_odd
    (TupleFinset4 (fun m ↦ m + 1) (specsA true true) n)
    fun t ↦ t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card
  rw [A'_def, A₁_def, A₀_def, h1, h0]
  have h1c : {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA true true) n |
      Odd (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA true true) n |
      Odd (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h0c : {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA true true) n |
      Even (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA true true) n |
      Even (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [h1c, h0c, ← hsum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [specsA_def, FactorSpec.weight_def, FactorSpec.neg_inf, FactorSpec.neg_fin,
    FactorSpec.sign_true, pow_add]

theorem A''_eq_sum_tuple (n : ℕ) :
    A'' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) (specsA false true) n,
      (specsA false true t.1 0).weight t.2.1 * (specsA false true t.1 1).weight t.2.2.1 *
        (specsA false true t.1 2).weight t.2.2.2.1 *
          (specsA false true t.1 3).weight t.2.2.2.2 := by
  have hT : TupleFinset4 (fun m ↦ m + 1) (specsA false true) n =
      TupleFinset4 (fun m ↦ m + 1) (specsA true true) n := rfl
  have h2 : A₂ n = ((TupleFinset4 (fun m ↦ m + 1) (specsA false true) n).filter
      fun t ↦ Even (t.2.2.1.card + t.2.2.2.2.card)).card := by
    rw [hT]
    exact ASet_card_filter_eq n _ _ fun _ h ↦ by
      rw [(pair_part_counts_tuple (ASet_iff_tuple n) h).2]
  have h3 : A₃ n = ((TupleFinset4 (fun m ↦ m + 1) (specsA false true) n).filter
      fun t ↦ Odd (t.2.2.1.card + t.2.2.2.2.card)).card := by
    rw [hT]
    exact ASet_card_filter_eq n _ _ fun _ h ↦ by
      rw [(pair_part_counts_tuple (ASet_iff_tuple n) h).2]
  have hsum := sum_negOnePow_filter_even_odd
    (TupleFinset4 (fun m ↦ m + 1) (specsA false true) n)
    fun t ↦ t.2.2.1.card + t.2.2.2.2.card
  rw [A''_def, h2, h3]
  have h2c : {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA false true) n |
      Even (x.2.2.1.card + x.2.2.2.2.card)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA false true) n |
      Even (x.2.2.1.card + x.2.2.2.2.card)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h3c : {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA false true) n |
      Odd (x.2.2.1.card + x.2.2.2.2.card)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) (specsA false true) n |
      Odd (x.2.2.1.card + x.2.2.2.2.card)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [h2c, h3c, ← hsum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [specsA_def, FactorSpec.weight_def, FactorSpec.neg_inf, FactorSpec.neg_fin,
    FactorSpec.sign_true, FactorSpec.sign_false, one_pow, one_mul, mul_one, pow_add]

theorem B'_eq_sum_tuple (n : ℕ) :
    B' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) specsB n,
      (specsB t.1 0).weight t.2.1 * (specsB t.1 1).weight t.2.2.1 *
        (specsB t.1 2).weight t.2.2.2.1 * (specsB t.1 3).weight t.2.2.2.2 := by
  have h0 := BSet_card_filter_eq n (fun π ↦ Even (nonOverlinedPartsCount π))
    (fun t ↦ Even (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (BSet_iff_tuple n) h).2]
  have h1 := BSet_card_filter_eq n (fun π ↦ Odd (nonOverlinedPartsCount π))
    (fun t ↦ Odd (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (BSet_iff_tuple n) h).2]
  have hsum := sum_negOnePow_filter_even_odd (TupleFinset4 (fun m ↦ m + 1) specsB n)
    fun t ↦ t.2.2.1.card + t.2.2.2.2.card
  rw [B'_def, B₀_def, B₁_def, h0, h1]
  have h0c : {x ∈ TupleFinset4 (fun m ↦ m + 1) specsB n |
      Even (x.2.2.1.card + x.2.2.2.2.card)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) specsB n |
      Even (x.2.2.1.card + x.2.2.2.2.card)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h1c : {x ∈ TupleFinset4 (fun m ↦ m + 1) specsB n |
      Odd (x.2.2.1.card + x.2.2.2.2.card)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) specsB n |
      Odd (x.2.2.1.card + x.2.2.2.2.card)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [h0c, h1c, ← hsum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [specsB_def, FactorSpec.weight_def, FactorSpec.neg_inf, FactorSpec.neg_fin,
    FactorSpec.sign_true, FactorSpec.sign_false, one_pow, one_mul, mul_one, pow_add]

theorem C'_eq_sum_tuple (n : ℕ) :
    C' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) specsC n,
      (specsC t.1 0).weight t.2.1 * (specsC t.1 1).weight t.2.2.1 *
        (specsC t.1 2).weight t.2.2.2.1 * (specsC t.1 3).weight t.2.2.2.2 := by
  have h1 := CSet_card_filter_eq n (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (CSet_iff_tuple n) h).1
  have h0 := CSet_card_filter_eq n (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (CSet_iff_tuple n) h).1
  have hsum := sum_negOnePow_succ_filter_even_odd (TupleFinset4 (fun m ↦ m + 1) specsC n)
    fun t ↦ t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card
  rw [C'_def, C₁_def, C₀_def, h1, h0]
  have h1c : {x ∈ TupleFinset4 (fun m ↦ m + 1) specsC n |
      Odd (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) specsC n |
      Odd (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h0c : {x ∈ TupleFinset4 (fun m ↦ m + 1) specsC n |
      Even (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} =
      {x ∈ TupleFinset4 (fun m ↦ m + 1) specsC n |
      Even (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card + 1)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [h1c, h0c, ← hsum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [specsC_def, FactorSpec.weight_def, FactorSpec.neg_inf, FactorSpec.neg_fin,
    FactorSpec.sign_true, pow_add]

theorem D'_eq_sum_tuple (n : ℕ) :
    D' n = ∑ t ∈ TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) n,
      (specsA true true t.1 0).weight t.2.1 * (specsA true true t.1 1).weight t.2.2.1 *
        (specsA true true t.1 2).weight t.2.2.2.1 * (specsA true true t.1 3).weight t.2.2.2.2 := by
  have h0 := DSet_card_filter_eq n (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by
      have hc := (pair_part_counts_tuple (DSet_iff_tuple n) h).1
      simp only [↓reduceIte] at hc
      rw [hc, Nat.even_add]
      simp
  have h1 := DSet_card_filter_eq n (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by
      have hc := (pair_part_counts_tuple (DSet_iff_tuple n) h).1
      simp only [↓reduceIte] at hc
      rw [hc, Nat.odd_add]
      simp
  have hsum := sum_negOnePow_filter_even_odd
    (TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) n)
    fun t ↦ t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card
  rw [D'_def, D₀_def, D₁_def, h0, h1]
  have h0c : {x ∈ TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) n |
      Even (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card)} =
      {x ∈ TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) n |
      Even (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h1c : {x ∈ TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) n |
      Odd (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card)} =
      {x ∈ TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) n |
      Odd (x.2.1.card + x.2.2.1.card + x.2.2.2.1.card + x.2.2.2.2.card)} :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [h0c, h1c, ← hsum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [specsA_def, FactorSpec.weight_def, FactorSpec.neg_inf, FactorSpec.neg_fin,
    FactorSpec.sign_true, pow_add]

/-! ### Concrete Paper Examples and Erratum Witness -/

/-- Concrete evaluation at `n = 4` for `F`, `F₀`, `F₁`, `F'`, `G₀`, `G₁`, and `G'`. -/
theorem F_G_four_examples :
    F 4 = 4 ∧ F₀ 4 = 2 ∧ F₁ 4 = 2 ∧ F' 4 = 0 ∧ G₀ 4 = 2 ∧ G₁ 4 = 2 ∧ G' 4 = 0 := by
  rw [F_eq_card_tuple, F₀_eq_card_tuple, F₁_eq_card_tuple, F'_def, F₁_eq_card_tuple,
    F₀_eq_card_tuple, G₀_eq_card_tuple, G₁_eq_card_tuple, G'_def, G₁_eq_card_tuple,
    G₀_eq_card_tuple]
  decide

/-- Concrete evaluation at `n = 3` for `A`, `A₀`, `A₁`, `A'`, `A₂`, `A₃`, and `A''`. -/
theorem A_three_examples :
    A 3 = 4 ∧ A₀ 3 = 3 ∧ A₁ 3 = 1 ∧ A' 3 = -2 ∧ A₂ 3 = 3 ∧ A₃ 3 = 1 ∧ A'' 3 = 2 := by
  have hA : A 3 = (TupleFinset4 (fun m ↦ m + 1) (specsA true true) 3).card := by
    simpa [A_def] using ASet_card_filter_eq 3 (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have h0 := ASet_card_filter_eq 3 (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (ASet_iff_tuple 3) h).1
  have h1 := ASet_card_filter_eq 3 (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (ASet_iff_tuple 3) h).1
  have h2 := ASet_card_filter_eq 3 (fun π ↦ Even (nonOverlinedPartsCount π))
    (fun t ↦ Even (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (ASet_iff_tuple 3) h).2]
  have h3 := ASet_card_filter_eq 3 (fun π ↦ Odd (nonOverlinedPartsCount π))
    (fun t ↦ Odd (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (ASet_iff_tuple 3) h).2]
  rw [hA, A'_def, A''_def, A₀_def, A₁_def, A₂_def, A₃_def, h0, h1, h2, h3]
  decide

/-- Concrete evaluation at `n = 3` for `B`, `B₀`, `B₁`, and `B'`. -/
theorem B_three_examples : B 3 = 5 ∧ B₀ 3 = 3 ∧ B₁ 3 = 2 ∧ B' 3 = 1 := by
  have hB : B 3 = (TupleFinset4 (fun m ↦ m + 1) specsB 3).card := by
    simpa [B_def] using BSet_card_filter_eq 3 (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have h0 := BSet_card_filter_eq 3 (fun π ↦ Even (nonOverlinedPartsCount π))
    (fun t ↦ Even (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (BSet_iff_tuple 3) h).2]
  have h1 := BSet_card_filter_eq 3 (fun π ↦ Odd (nonOverlinedPartsCount π))
    (fun t ↦ Odd (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (BSet_iff_tuple 3) h).2]
  rw [hB, B'_def, B₀_def, B₁_def, h0, h1]
  decide

/-- Concrete evaluation at `n = 3` for `C`, `C₀`, `C₁`, and `C'`. -/
theorem C_three_examples : C 3 = 5 ∧ C₀ 3 = 3 ∧ C₁ 3 = 2 ∧ C' 3 = -1 := by
  have hC : C 3 = (TupleFinset4 (fun m ↦ m + 1) specsC 3).card := by
    simpa [C_def] using CSet_card_filter_eq 3 (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have h0 := CSet_card_filter_eq 3 (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (CSet_iff_tuple 3) h).1
  have h1 := CSet_card_filter_eq 3 (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (CSet_iff_tuple 3) h).1
  rw [hC, C'_def, C₀_def, C₁_def, h0, h1]
  decide

/-- Concrete evaluation at `n = 4` for `D`, `D₀`, `D₁`, and `D'`. -/
theorem D_four_examples : D 4 = 4 ∧ D₀ 4 = 1 ∧ D₁ 4 = 3 ∧ D' 4 = -2 := by
  have hD : D 4 = (TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) 4).card := by
    simpa [D_def] using DSet_card_filter_eq 4 (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have h0 := DSet_card_filter_eq 4 (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 2))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (DSet_iff_tuple 4) h).1
  have h1 := DSet_card_filter_eq 4 (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 2))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (DSet_iff_tuple 4) h).1
  rw [hD, D'_def, D₀_def, D₁_def, h0, h1]
  decide

/-- Concrete evaluation at `n = 5` for `D`, `D₀`, `D₁`, and `D'`. -/
theorem D_five_examples : D 5 = 6 ∧ D₀ 5 = 3 ∧ D₁ 5 = 3 ∧ D' 5 = 0 := by
  have hD : D 5 = (TupleFinset4 (fun m ↦ 2 * (m + 1)) (specsA true true) 5).card := by
    simpa [D_def] using DSet_card_filter_eq 5 (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have h0 := DSet_card_filter_eq 5 (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 2))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (DSet_iff_tuple 5) h).1
  have h1 := DSet_card_filter_eq 5 (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 2))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (DSet_iff_tuple 5) h).1
  rw [hD, D'_def, D₀_def, D₁_def, h0, h1]
  decide

/-- Counterexample witness at `n = 2` for the literal-prose definition `AProse` versus the
repaired definition `A`: `AProse' 2 = -1` and `AProse'' 2 = 1`, whereas `A' 2 = 0` and
`A'' 2 = 0`. -/
theorem erratum1_witness : AProse' 2 = -1 ∧ AProse'' 2 = 1 ∧ A' 2 = 0 ∧ A'' 2 = 0 := by
  have hp0 := AProseSet_card_filter_eq 2 (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (AProseSet_iff_tuple 2) h).1
  have hp1 := AProseSet_card_filter_eq 2 (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (AProseSet_iff_tuple 2) h).1
  have hp2 := AProseSet_card_filter_eq 2 (fun π ↦ Even (nonOverlinedPartsCount π))
    (fun t ↦ Even (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (AProseSet_iff_tuple 2) h).2]
  have hp3 := AProseSet_card_filter_eq 2 (fun π ↦ Odd (nonOverlinedPartsCount π))
    (fun t ↦ Odd (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (AProseSet_iff_tuple 2) h).2]
  have ha0 := ASet_card_filter_eq 2 (fun π ↦ Even (totalParts π))
    (fun t ↦ Even (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Even (pair_part_counts_tuple (ASet_iff_tuple 2) h).1
  have ha1 := ASet_card_filter_eq 2 (fun π ↦ Odd (totalParts π))
    (fun t ↦ Odd (t.2.1.card + t.2.2.1.card + t.2.2.2.1.card + t.2.2.2.2.card + 1))
    fun _ h ↦ by simpa using congrArg Odd (pair_part_counts_tuple (ASet_iff_tuple 2) h).1
  have ha2 := ASet_card_filter_eq 2 (fun π ↦ Even (nonOverlinedPartsCount π))
    (fun t ↦ Even (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (ASet_iff_tuple 2) h).2]
  have ha3 := ASet_card_filter_eq 2 (fun π ↦ Odd (nonOverlinedPartsCount π))
    (fun t ↦ Odd (t.2.2.1.card + t.2.2.2.2.card))
    fun _ h ↦ by rw [(pair_part_counts_tuple (ASet_iff_tuple 2) h).2]
  rw [AProse'_def, AProse''_def, A'_def, A''_def, AProse₀_def, AProse₁_def, AProse₂_def,
    AProse₃_def, A₀_def, A₁_def, A₂_def, A₃_def, hp0, hp1, hp2, hp3, ha0, ha1, ha2, ha3]
  decide

end Papers.arxiv_2412_11508
