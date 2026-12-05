module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter,
   "Diagonal poset Ramsey numbers", arXiv:2402.13423v1, https://arxiv.org/abs/2402.13423, DOI:
   https://doi.org/10.1016/j.disc.2025.114858. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13423.Defs

/-!
# Blob Lemma, Truncated Blob Completion Lemmas, and Truncation Counterexamples

Complete formalization of Section 2.2 (*Blob Lemmas*) of *Diagonal poset
Ramsey numbers* (`arXiv:2402.13423v1`) by Maria Axenovich and Christian Winter under standard Lean
axioms:

1. **Pairwise-disjoint subset extraction**: `exists_pairwiseDisjoint_subsets_card_eq` (variable
   block sizes) and `exists_pairwiseDisjoint_subsets_card` (uniform block sizes).
2. **Monochromatic blobs and the Blob Lemma**: `hasMonoPosetCopy_of_blob`, the unified slice-blob
   dichotomy `hasMonoPosetCopy_sliceTruncatedCube_of_add_mul_le`, and the $nm + n + m$ upper bound
   (`isPosetRamsey2On_of_mul_add_add_le_card`, `isPosetRamsey2_mul_add_add`,
   `posetRamsey2_finset_fin_le_mul_add_add`).
3. **Truncated Blob Completion Lemma**: red and blue $\mathbf{X}$-good embedding completion bounds
   (`hasMonoPosetCopy_of_red_goodEmbedding_add`, `hasMonoPosetCopy_of_red_goodEmbedding`,
   `hasMonoPosetCopy_of_blue_goodEmbedding_add`, `hasMonoPosetCopy_of_blue_goodEmbedding`),
   monochromatic $t$-truncated blob completion (`hasMonoPosetCopy_of_red_truncatedBlob_add`,
   `hasMonoPosetCopy_of_red_truncatedBlob`), and $(s, t)$-truncated Boolean lattice dichotomies
   (`hasMonoPosetCopy_sliceTruncatedCube_of_mul_le`,
   `hasMonoPosetCopy_sliceTruncatedCube_of_eq`).
4. **Truncation counterexample and positivity sharpness**:
   `exists_counterexample_literalTruncatedBlob_completion` (refuting Lemma 7(iii) under the literal
   $|Z| \le t$ formula `literalTruncatedBlob`) and `exists_counterexample_goodEmbedding_zero`
   (witnessing sharpness of `1 ≤ t`).

## Main declarations

* `Papers.«arxiv-2402.13423».exists_pairwiseDisjoint_subsets_card_eq`,
  `Papers.«arxiv-2402.13423».exists_pairwiseDisjoint_subsets_card`.
* `Papers.«arxiv-2402.13423».hasMonoPosetCopy_of_blob`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_sliceTruncatedCube_of_add_mul_le`,
  `Papers.«arxiv-2402.13423».isPosetRamsey2On_of_mul_add_add_le_card`,
  `Papers.«arxiv-2402.13423».isPosetRamsey2_mul_add_add`,
  `Papers.«arxiv-2402.13423».posetRamsey2_finset_fin_le_mul_add_add`.
* `Papers.«arxiv-2402.13423».hasMonoPosetCopy_of_red_goodEmbedding_add`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_of_red_goodEmbedding`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_of_blue_goodEmbedding_add`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_of_blue_goodEmbedding`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_of_red_truncatedBlob_add`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_of_red_truncatedBlob`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_sliceTruncatedCube_of_mul_le`,
  `Papers.«arxiv-2402.13423».hasMonoPosetCopy_sliceTruncatedCube_of_eq`.
* `Papers.«arxiv-2402.13423».exists_counterexample_literalTruncatedBlob_completion`,
  `Papers.«arxiv-2402.13423».exists_counterexample_goodEmbedding_zero`.

## Source correspondence

Corresponds to `Ramsey_Qn_Qn-preprint.tex` (`arXiv:2402.13423v1`),
Section 2.2 (lines 335–423):
* Lemma 6 (Blob Lemma, lines 339–354): `isPosetRamsey2On_of_mul_add_add_le_card`,
  `isPosetRamsey2_mul_add_add`, `posetRamsey2_finset_fin_le_mul_add_add`.
* Lemma 7(i) (Truncated Blob Lemma, lines 365–366 and 388–410):
  `hasMonoPosetCopy_of_red_goodEmbedding_add`, `hasMonoPosetCopy_of_red_goodEmbedding`.
* Lemma 7(ii) (Truncated Blob Lemma, lines 367–368 and 411):
  `hasMonoPosetCopy_of_blue_goodEmbedding_add`, `hasMonoPosetCopy_of_blue_goodEmbedding`.
* Lemma 7(iii) (Truncated Blob Lemma, lines 369 and 413):
  `hasMonoPosetCopy_of_red_truncatedBlob_add`, `hasMonoPosetCopy_of_red_truncatedBlob`.
* Lemma 7(iv) (Truncated Blob Lemma, lines 370–371 and 415–421):
  `hasMonoPosetCopy_sliceTruncatedCube_of_mul_le`, `hasMonoPosetCopy_sliceTruncatedCube_of_eq`.

## Formalization notes

* **Section 2.1, line 318 vs. Section 2.2, Lemma 7(iii) (line 369)**: under the literal $|Z| \le t$
  formula (`literalTruncatedBlob`), Lemma 7(iii) fails at positive parameters
  $N = 4, n = 2, m = 3, t = 2$ with $S = \{2, 3\}$ and $\mathbf{X} = \{0, 1\}$, as proved in
  `exists_counterexample_literalTruncatedBlob_completion`; Lemma 7(iii) holds for the relative
  variable-set truncation `truncatedBlob` (`hasMonoPosetCopy_of_red_truncatedBlob`).
-/

public section

namespace Papers.arxiv_2402_13423

open Order

/-! ### 1. Pairwise-Disjoint Subset Extraction -/

section DisjointSubsets

/-- Given a finite set `U` whose cardinality is at least `∑ i, sz i`, there exist `k` pairwise
disjoint subsets `Y i ⊆ U` of exact cardinalities `(Y i).card = sz i`. -/
theorem exists_pairwiseDisjoint_subsets_card_eq {α : Type*} {U : Finset α} {k : ℕ}
    {sz : Fin k → ℕ} (hsz : ∑ i, sz i ≤ U.card) :
    ∃ Y : Fin k → Finset α,
      (∀ i, Y i ⊆ U) ∧ (∀ i, (Y i).card = sz i) ∧
        Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) := by
  classical
  induction k generalizing U with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hsz
    have h0 : sz 0 ≤ U.card := (Nat.le_add_right _ _).trans hsz
    obtain ⟨Y₀, hY₀U, hY₀card⟩ := Finset.exists_subset_card_eq h0
    have hsdiff : ∑ i : Fin k, sz i.succ ≤ (U \ Y₀).card := by
      rw [Finset.card_sdiff_of_subset hY₀U, hY₀card]
      omega
    obtain ⟨Y', hY'sub, hY'card, hY'disj⟩ := ih hsdiff
    refine ⟨Fin.cons Y₀ Y', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hY₀U
      · intro j; exact (hY'sub j).trans Finset.sdiff_subset
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hY₀card
      · intro j; exact hY'card j
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro j' _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Disjoint.mono_right (hY'sub j') disjoint_sdiff_self_right
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          simp only [Fin.cons_succ, Fin.cons_zero]
          exact (Disjoint.mono_right (hY'sub i') disjoint_sdiff_self_right).symm
        · intro j' hij
          simp only [Fin.cons_succ]
          exact hY'disj fun h ↦ hij (congrArg Fin.succ h)

/-- Given a finite set `U` with `k * m ≤ U.card`, there exist `k` pairwise disjoint `m`-element
subsets `Y i ⊆ U`. -/
theorem exists_pairwiseDisjoint_subsets_card {α : Type*} {U : Finset α} {k m : ℕ}
    (h : k * m ≤ U.card) :
    ∃ Y : Fin k → Finset α,
      (∀ i, Y i ⊆ U) ∧ (∀ i, (Y i).card = m) ∧
        Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) :=
  exists_pairwiseDisjoint_subsets_card_eq (sz := fun _ ↦ m) (by simpa using h)

end DisjointSubsets

/-! ### 2. Monochromatic Blobs, Slice-Blob Dichotomy, and the Blob Lemma -/

section BlobLemma

/-- Any map `ψ` on a family `D` of subsets satisfying `ψ Z ∩ X = Z.1` and monotonicity is an order
embedding into `Finset α`. -/
def orderEmbeddingOfInterEq {α : Type*} [DecidableEq α] {X : Finset α}
    {D : Finset (Finset α)} (ψ : {Z // Z ∈ D} → Finset α)
    (hinter : ∀ Z, ψ Z ∩ X = Z.1)
    (hmono : ∀ Z₁ Z₂ : {Z // Z ∈ D}, Z₁.1 ⊆ Z₂.1 → ψ Z₁ ⊆ ψ Z₂) :
    {Z // Z ∈ D} ↪o Finset α :=
  OrderEmbedding.ofMapLEIff ψ fun Z₁ Z₂ ↦
    ⟨fun h ↦ by
      change Z₁.1 ⊆ Z₂.1
      rw [← hinter Z₁, ← hinter Z₂]
      exact Finset.inter_subset_inter_right h, hmono Z₁ Z₂⟩

@[simp] lemma orderEmbeddingOfInterEq_apply {α : Type*} [DecidableEq α] {X : Finset α}
    {D : Finset (Finset α)} (ψ : {Z // Z ∈ D} → Finset α)
    (hinter : ∀ Z, ψ Z ∩ X = Z.1)
    (hmono : ∀ Z₁ Z₂ : {Z // Z ∈ D}, Z₁.1 ⊆ Z₂.1 → ψ Z₁ ⊆ ψ Z₂)
    (Z : {Z // Z ∈ D}) :
    orderEmbeddingOfInterEq ψ hinter hmono Z = ψ Z := by rfl

private noncomputable def finsetFinToPowersetEmbedding {α : Type*} {X : Finset α} {n : ℕ}
    (hX : X.card = n) : Finset (Fin n) ↪o {Z // Z ∈ X.powerset} :=
  let e : Fin n ↪ α :=
    (X.equivFinOfCardEq hX).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  OrderEmbedding.ofMapLEIff
    (fun A ↦ ⟨A.map e, Finset.mem_powerset.mpr fun _ hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact ((X.equivFinOfCardEq hX).symm i).2⟩)
    fun _ _ ↦ Finset.map_subset_map

private noncomputable def sliceTruncatedCubeFinEmbedding {α : Type*} {X : Finset α} {n : ℕ}
    (hX : X.card = n) (s t : ℕ) :
    {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} ↪o
      {Z // Z ∈ sliceTruncatedCube X s t} :=
  let e : Fin n ↪ α :=
    (X.equivFinOfCardEq hX).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  OrderEmbedding.ofMapLEIff
    (fun Z ↦ ⟨Z.1.map e, mem_sliceTruncatedCube_iff.mpr ⟨fun _ hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact ((X.equivFinOfCardEq hX).symm i).2, by
      rw [Finset.card_map]
      exact (mem_sliceTruncatedCube_iff.mp Z.2).2⟩⟩)
    fun _ _ ↦ Finset.map_subset_map

/-- A monochromatic blob `blob S T` in color `c` with `Disjoint S T` and `T.card = d` yields a
monochromatic induced copy of `Finset (Fin d)` in color `c`. -/
theorem hasMonoPosetCopy_of_blob {α κ : Type*} [DecidableEq α] {S T : Finset α} {d : ℕ}
    (hST : Disjoint S T) (hT : T.card = d) {χ : Finset α → κ} {c : κ}
    (hmono : ∀ W ∈ blob S T, χ W = c) :
    HasMonoPosetCopy (Finset (Fin d)) χ c := by
  subst hT
  exact hasMonoPosetCopy_iff.mpr
    ⟨(blobOrderIsoFin hST).symm.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ blob S T)),
      fun A ↦ hmono _ ((blobOrderIsoFin hST).symm A).2⟩

/-- Two-parameter slice-blob Ramsey dichotomy: in any finite Boolean lattice `Finset α` with
`n + (t + 1 - s) * m ≤ Fintype.card α`, every blue/red coloring `χ : Finset α → Bool` contains
either a blue induced copy of `Finset (Fin m)` or a red induced copy of the `(s, t)`-truncated
Boolean lattice on `Fin n`. -/
theorem hasMonoPosetCopy_sliceTruncatedCube_of_add_mul_le {α : Type*} [Fintype α]
    {m n s t : ℕ} (hcard : n + (t + 1 - s) * m ≤ Fintype.card α) (χ : Finset α → Bool) :
    HasMonoPosetCopy (Finset (Fin m)) χ false ∨
      HasMonoPosetCopy
        {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} χ true := by
  classical
  have hn_le : n ≤ (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]; exact (Nat.le_add_right _ _).trans hcard
  obtain ⟨X, hXuniv, hXcard⟩ := Finset.exists_subset_card_eq hn_le
  have hYroom : (t + 1 - s) * m ≤ (Finset.univ \ X).card := by
    rw [Finset.card_sdiff_of_subset hXuniv, Finset.card_univ, hXcard]
    omega
  obtain ⟨Y, hYsub, hYcard, hYdisj⟩ := exists_pairwiseDisjoint_subsets_card hYroom
  have hYX : ∀ j, Disjoint (Y j) X := fun j ↦
    Disjoint.mono_left (hYsub j) disjoint_sdiff_self_left
  let S_base : {Z // Z ∈ sliceTruncatedCube X s t} → Finset α := fun Z ↦
    Z.1 ∪ (Finset.univ.filter fun j : Fin (t + 1 - s) ↦ j.1 < Z.1.card - s).biUnion Y
  let T_var : {Z // Z ∈ sliceTruncatedCube X s t} → Finset α := fun Z ↦
    have hZs := (mem_sliceTruncatedCube_iff.mp Z.2).2.1
    have hZt := (mem_sliceTruncatedCube_iff.mp Z.2).2.2
    Y ⟨Z.1.card - s, by omega⟩
  have hST_disj : ∀ Z : {Z // Z ∈ sliceTruncatedCube X s t}, Disjoint (S_base Z) (T_var Z) := by
    intro Z
    have hZX := (mem_sliceTruncatedCube_iff.mp Z.2).1
    refine Finset.disjoint_union_left.mpr ⟨Disjoint.mono_left hZX (hYX _).symm, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).mpr fun j hj ↦ hYdisj fun hjeq ↦ ?_
    have hjlt : j.1 < Z.1.card - s := (Finset.mem_filter.mp hj).2
    exact (congrArg Fin.val hjeq ▸ hjlt).false
  by_cases h_all_red :
      ∀ Z : {Z // Z ∈ sliceTruncatedCube X s t}, ∃ W ∈ blob (S_base Z) (T_var Z), χ W = true
  · choose ψ hψ_mem hψ_red using h_all_red
    have hinter : ∀ Z : {Z // Z ∈ sliceTruncatedCube X s t}, ψ Z ∩ X = Z.1 := by
      intro Z
      obtain ⟨hSZ, hZST⟩ := mem_blob_iff.mp (hψ_mem Z)
      have hZX := (mem_sliceTruncatedCube_iff.mp Z.2).1
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨hxψ, hxX⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp (hZST hxψ) with hxS | hxT
        · rcases Finset.mem_union.mp hxS with hxZ | hxU
          · exact hxZ
          · obtain ⟨j, -, hjx⟩ := Finset.mem_biUnion.mp hxU
            exact (Finset.disjoint_left.mp (hYX j) hjx hxX).elim
        · exact (Finset.disjoint_left.mp (hYX _) hxT hxX).elim
      · exact Finset.subset_inter (Finset.subset_union_left.trans hSZ) hZX
    have hmono : ∀ Z₁ Z₂ : {Z // Z ∈ sliceTruncatedCube X s t},
        Z₁.1 ⊆ Z₂.1 → ψ Z₁ ⊆ ψ Z₂ := by
      intro Z₁ Z₂ h₁₂
      rcases eq_or_ne Z₁ Z₂ with rfl | hne
      · exact Finset.Subset.refl _
      · have hssub : Z₁.1 ⊂ Z₂.1 :=
          Finset.ssubset_iff_subset_ne.mpr ⟨h₁₂, fun h ↦ hne (Subtype.ext h)⟩
        have hlt_card : Z₁.1.card < Z₂.1.card := Finset.card_lt_card hssub
        have hs₁ : s ≤ Z₁.1.card := (mem_sliceTruncatedCube_iff.mp Z₁.2).2.1
        have hlt_sub : Z₁.1.card - s < Z₂.1.card - s := by omega
        obtain ⟨_, hZ₁ST⟩ := mem_blob_iff.mp (hψ_mem Z₁)
        obtain ⟨hSZ₂, _⟩ := mem_blob_iff.mp (hψ_mem Z₂)
        refine hZ₁ST.trans (Finset.union_subset ?_ ?_)
        · refine (Finset.union_subset_union h₁₂ ?_).trans hSZ₂
          refine Finset.biUnion_subset_biUnion_of_subset_left Y fun j hj ↦ ?_
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hlt_sub⟩
        · refine (Finset.subset_biUnion_of_mem Y ?_).trans (Finset.subset_union_right.trans hSZ₂)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_sub⟩
    let emb := (sliceTruncatedCubeFinEmbedding hXcard s t).trans
      (orderEmbeddingOfInterEq ψ hinter hmono)
    exact Or.inr (hasMonoPosetCopy_iff.mpr ⟨emb, fun Z ↦ hψ_red _⟩)
  · push Not at h_all_red
    obtain ⟨Z, hZblue⟩ := h_all_red
    refine Or.inl (hasMonoPosetCopy_of_blob (hST_disj Z) (hYcard _) fun W hW ↦ ?_)
    rcases Bool.eq_false_or_eq_true (χ W) with h | h
    · exact (hZblue W hW h).elim
    · exact h

/-- Blob Lemma on an arbitrary finite Boolean lattice `Finset α`: if
`n * m + n + m ≤ Fintype.card α`, every blue/red coloring of `Finset α` yields either a blue
induced copy of `Finset (Fin m)` or a red induced copy of `Finset (Fin n)`. -/
theorem isPosetRamsey2On_of_mul_add_add_le_card {α : Type*} [Fintype α] {m n : ℕ}
    (hcard : n * m + n + m ≤ Fintype.card α) :
    IsPosetRamsey2On (Finset α) (Finset (Fin m)) (Finset (Fin n)) := by
  rw [isPosetRamsey2On_iff]
  intro χ
  have hcard' : n + (n + 1 - 0) * m ≤ Fintype.card α := by
    have heq : n + (n + 1 - 0) * m = n * m + n + m := by simp; ring
    exact heq ▸ hcard
  rcases hasMonoPosetCopy_sliceTruncatedCube_of_add_mul_le hcard' χ with hblue | hred
  · exact Or.inl hblue
  · let embFull : Finset (Fin n) ↪o
        {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) 0 n} :=
      OrderEmbedding.ofMapLEIff
        (fun A ↦ ⟨A, mem_sliceTruncatedCube_iff.mpr ⟨Finset.subset_univ A, Nat.zero_le _, by
          simpa using Finset.card_le_univ A⟩⟩)
        fun _ _ ↦ Iff.rfl
    exact Or.inr (hred.of_orderEmbedding_left embFull)

/-- Blob Lemma on `Finset (Fin (n * m + n + m))`: every blue/red coloring contains a blue induced
copy of `Finset (Fin m)` or a red induced copy of `Finset (Fin n)`. -/
theorem isPosetRamsey2_mul_add_add (m n : ℕ) :
    IsPosetRamsey2 (n * m + n + m) (Finset (Fin m)) (Finset (Fin n)) := by
  rw [isPosetRamsey2_def]
  exact isPosetRamsey2On_of_mul_add_add_le_card (by simp)

/-- Classical Blob Lemma upper bound $R(Q_m, Q_n) \le nm + n + m$ on binary off-diagonal induced
poset Ramsey numbers of Boolean lattices. -/
theorem posetRamsey2_finset_fin_le_mul_add_add (m n : ℕ) :
    posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) ≤ n * m + n + m :=
  posetRamsey2_le_iff.mpr (isPosetRamsey2_mul_add_add m n)

end BlobLemma

/-! ### 3. Truncated Blob Completion Lemmas -/

section TruncatedBlobCompletion

/-- Additive-volume completion for a red $\mathbf{X}$-good embedding: if `1 ≤ t`, `X.card = n`,
`φ` is an $\mathbf{X}$-good red order embedding of `truncatedCube X t` into `Finset (Fin N)`, and
`setFamilyVolume (Finset.univ.image φ) + (n - t) * m ≤ N`, then `χ` contains a blue induced copy
of `Finset (Fin m)` or a red induced copy of `Finset (Fin n)`. -/
theorem hasMonoPosetCopy_of_red_goodEmbedding_add {n m t N : ℕ} (ht1 : 1 ≤ t)
    {X : Finset (Fin N)} (hX : X.card = n) {χ : Finset (Fin N) → Bool}
    {φ : {Z // Z ∈ truncatedCube X t} ↪o Finset (Fin N)}
    (hgood : IsGoodEmbedding X φ) (hred : ∀ Z, χ (φ Z) = true)
    (hvol : setFamilyVolume (Finset.univ.image φ) + (n - t) * m ≤ N) :
    HasMonoPosetCopy (Finset (Fin m)) χ false ∨ HasMonoPosetCopy (Finset (Fin n)) χ true := by
  let U : Finset (Fin N) := (Finset.univ.image φ).sup id
  have hXU : X ⊆ U := subset_sup_of_isGoodEmbedding ht1 hgood
  have hφU : ∀ Z : {Z // Z ∈ truncatedCube X t}, φ Z ⊆ U := fun Z ↦
    (sup_id_subset_iff.mp Finset.Subset.rfl) (φ Z) (Finset.mem_image_of_mem φ (Finset.mem_univ Z))
  have hUcard : U.card = setFamilyVolume (Finset.univ.image φ) := (setFamilyVolume_def _).symm
  have hYroom : (n - t) * m ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
      hUcard]
    omega
  obtain ⟨Y, hYsub, hYcard, hYdisj⟩ := exists_pairwiseDisjoint_subsets_card hYroom
  have hYU : ∀ j, Disjoint (Y j) U := fun j ↦
    Disjoint.mono_left (hYsub j) disjoint_sdiff_self_left
  let S_ext : ∀ Z : Finset (Fin N), Finset (Fin N) := fun Z ↦
    Z ∪ (U \ X) ∪
      (Finset.univ.filter fun j : Fin (n - t) ↦ j.1 < Z.card - (t + 1)).biUnion Y
  let T_ext : ∀ (Z : Finset (Fin N)), Z ⊆ X → t < Z.card → Finset (Fin N) := fun Z hZX hZt ↦
    have hZle : Z.card ≤ n := hX ▸ Finset.card_le_card hZX
    Y ⟨Z.card - (t + 1), by omega⟩
  have hST_disj : ∀ (Z : Finset (Fin N)) (hZX : Z ⊆ X) (hZt : t < Z.card),
      Disjoint (S_ext Z) (T_ext Z hZX hZt) := by
    intro Z hZX hZt
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono_left (hZX.trans hXU) (hYU _).symm,
       Disjoint.mono_left Finset.sdiff_subset (hYU _).symm⟩, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).mpr fun j hj ↦ hYdisj fun hjeq ↦ ?_
    have hjlt : j.1 < Z.card - (t + 1) := (Finset.mem_filter.mp hj).2
    exact (congrArg Fin.val hjeq ▸ hjlt).false
  by_cases h_all_red : ∀ (Z : Finset (Fin N)) (hZX : Z ⊆ X) (hZt : t < Z.card),
      ∃ W ∈ blob (S_ext Z) (T_ext Z hZX hZt), χ W = true
  · choose W_red hW_mem hW_color using h_all_red
    let ψ : {Z // Z ∈ X.powerset} → Finset (Fin N) := fun Z ↦
      if hle : Z.1.card ≤ t then
        φ ⟨Z.1, mem_truncatedCube_iff.mpr ⟨Finset.mem_powerset.mp Z.2, hle⟩⟩
      else
        W_red Z.1 (Finset.mem_powerset.mp Z.2) (Nat.lt_of_not_ge hle)
    have hψ_red : ∀ Z : {Z // Z ∈ X.powerset}, χ (ψ Z) = true := by
      intro Z
      dsimp only [ψ]
      split_ifs with hle
      · exact hred _
      · exact hW_color Z.1 (Finset.mem_powerset.mp Z.2) (Nat.lt_of_not_ge hle)
    have hinter : ∀ Z : {Z // Z ∈ X.powerset}, ψ Z ∩ X = Z.1 := by
      intro Z
      dsimp only [ψ]
      split_ifs with hle
      · exact isGoodEmbedding_iff.mp hgood _
      · have hZX := Finset.mem_powerset.mp Z.2
        have hZt := Nat.lt_of_not_ge hle
        obtain ⟨hSZ, hZST⟩ := mem_blob_iff.mp (hW_mem Z.1 hZX hZt)
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨hxW, hxX⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp (hZST hxW) with hxS | hxT
          · rcases Finset.mem_union.mp hxS with hxZUX | hxY
            · rcases Finset.mem_union.mp hxZUX with hxZ | hxUX
              · exact hxZ
              · exact ((Finset.mem_sdiff.mp hxUX).2 hxX).elim
            · obtain ⟨j, -, hjx⟩ := Finset.mem_biUnion.mp hxY
              exact (Finset.disjoint_left.mp (hYU j) hjx (hXU hxX)).elim
          · exact (Finset.disjoint_left.mp (hYU _) hxT (hXU hxX)).elim
        · exact Finset.subset_inter ((Finset.subset_union_left.trans
            Finset.subset_union_left).trans hSZ) hZX
    have hmono : ∀ Z₁ Z₂ : {Z // Z ∈ X.powerset}, Z₁.1 ⊆ Z₂.1 → ψ Z₁ ⊆ ψ Z₂ := by
      intro Z₁ Z₂ h₁₂
      have hcard₁₂ : Z₁.1.card ≤ Z₂.1.card := Finset.card_le_card h₁₂
      dsimp only [ψ]
      split_ifs with h₁ h₂ h₂'
      · exact φ.monotone h₁₂
      · have hZX₂ := Finset.mem_powerset.mp Z₂.2
        have hZt₂ := Nat.lt_of_not_ge h₂
        obtain ⟨hSZ₂, _⟩ := mem_blob_iff.mp (hW_mem Z₂.1 hZX₂ hZt₂)
        let Z₁t : {Z // Z ∈ truncatedCube X t} :=
          ⟨Z₁.1, mem_truncatedCube_iff.mpr ⟨Finset.mem_powerset.mp Z₁.2, h₁⟩⟩
        have hφ₁X : φ Z₁t ∩ X = Z₁.1 := isGoodEmbedding_iff.mp hgood Z₁t
        have hφ₁U : φ Z₁t ⊆ U := hφU Z₁t
        intro x hx
        apply hSZ₂
        apply Finset.subset_union_left
        by_cases hxX : x ∈ X
        · have hxZ₁ : x ∈ Z₁.1 := hφ₁X ▸ Finset.mem_inter.mpr ⟨hx, hxX⟩
          exact Finset.mem_union_left _ (h₁₂ hxZ₁)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hφ₁U hx, hxX⟩)
      · omega
      · rcases eq_or_ne Z₁ Z₂ with rfl | hne
        · exact Finset.Subset.refl _
        · have hssub : Z₁.1 ⊂ Z₂.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨h₁₂, fun h ↦ hne (Subtype.ext h)⟩
          have hlt_card : Z₁.1.card < Z₂.1.card := Finset.card_lt_card hssub
          have hZt₁ : t < Z₁.1.card := Nat.lt_of_not_ge h₁
          have hZt₂ : t < Z₂.1.card := Nat.lt_of_not_ge h₂'
          have hlt_sub : Z₁.1.card - (t + 1) < Z₂.1.card - (t + 1) := by omega
          have hZX₁ := Finset.mem_powerset.mp Z₁.2
          have hZX₂ := Finset.mem_powerset.mp Z₂.2
          obtain ⟨_, hZ₁ST⟩ := mem_blob_iff.mp (hW_mem Z₁.1 hZX₁ hZt₁)
          obtain ⟨hSZ₂, _⟩ := mem_blob_iff.mp (hW_mem Z₂.1 hZX₂ hZt₂)
          refine hZ₁ST.trans (Finset.union_subset ?_ ?_)
          · refine (Finset.union_subset_union
              (Finset.union_subset_union_left h₁₂) ?_).trans hSZ₂
            refine Finset.biUnion_subset_biUnion_of_subset_left Y fun j hj ↦ ?_
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hlt_sub⟩
          · refine (Finset.subset_biUnion_of_mem Y ?_).trans
              (Finset.subset_union_right.trans hSZ₂)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_sub⟩
    let emb := (finsetFinToPowersetEmbedding hX).trans (orderEmbeddingOfInterEq ψ hinter hmono)
    exact Or.inr (hasMonoPosetCopy_iff.mpr ⟨emb, fun A ↦ hψ_red _⟩)
  · push Not at h_all_red
    obtain ⟨Z, hZX, hZt, hZblue⟩ := h_all_red
    refine Or.inl (hasMonoPosetCopy_of_blob (hST_disj Z hZX hZt) (hYcard _) fun W hW ↦ ?_)
    rcases Bool.eq_false_or_eq_true (χ W) with h | h
    · exact (hZblue W hW h).elim
    · exact h

/-- Completion of a red $\mathbf{X}$-good embedding: for `1 ≤ t ≤ n`, `X.card = n`, and an
$\mathbf{X}$-good red order embedding `φ` of `truncatedCube X t` into `Finset (Fin N)` with
`setFamilyVolume (Finset.univ.image φ) ≤ N - (n - t) * m`, the coloring `χ` contains either a blue
induced copy of `Finset (Fin m)` or a red induced copy of `Finset (Fin n)`. -/
theorem hasMonoPosetCopy_of_red_goodEmbedding {n m t N : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    {X : Finset (Fin N)} (hX : X.card = n) {χ : Finset (Fin N) → Bool}
    {φ : {Z // Z ∈ truncatedCube X t} ↪o Finset (Fin N)}
    (hgood : IsGoodEmbedding X φ) (hred : ∀ Z, χ (φ Z) = true)
    (hvol : setFamilyVolume (Finset.univ.image φ) ≤ N - (n - t) * m) :
    HasMonoPosetCopy (Finset (Fin m)) χ false ∨ HasMonoPosetCopy (Finset (Fin n)) χ true := by
  have hpos : 1 ≤ setFamilyVolume (Finset.univ.image φ) :=
    (ht1.trans htn).trans (hX ▸ card_le_setFamilyVolume_of_isGoodEmbedding ht1 hgood)
  exact hasMonoPosetCopy_of_red_goodEmbedding_add ht1 hX hgood hred (by omega)

/-- Additive-volume completion for a blue $\mathbf{X}$-good embedding: if `1 ≤ t`, `X.card = m`,
`φ` is an $\mathbf{X}$-good blue order embedding of `truncatedCube X t` into `Finset (Fin N)`, and
`setFamilyVolume (Finset.univ.image φ) + (m - t) * n ≤ N`, then `χ` contains a blue induced copy
of `Finset (Fin m)` or a red induced copy of `Finset (Fin n)`. -/
theorem hasMonoPosetCopy_of_blue_goodEmbedding_add {n m t N : ℕ} (ht1 : 1 ≤ t)
    {X : Finset (Fin N)} (hX : X.card = m) {χ : Finset (Fin N) → Bool}
    {φ : {Z // Z ∈ truncatedCube X t} ↪o Finset (Fin N)}
    (hgood : IsGoodEmbedding X φ) (hblue : ∀ Z, χ (φ Z) = false)
    (hvol : setFamilyVolume (Finset.univ.image φ) + (m - t) * n ≤ N) :
    HasMonoPosetCopy (Finset (Fin m)) χ false ∨ HasMonoPosetCopy (Finset (Fin n)) χ true := by
  have hflip := hasMonoPosetCopy_of_red_goodEmbedding_add (m := n) ht1 hX (χ := fun W ↦ !χ W)
    hgood (fun Z ↦ by simp [hblue Z]) hvol
  rcases hflip with h_neg_false | h_neg_true
  · obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp h_neg_false
    exact Or.inr (hasMonoPosetCopy_iff.mpr ⟨f, fun A ↦ by simpa using hf A⟩)
  · obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp h_neg_true
    exact Or.inl (hasMonoPosetCopy_iff.mpr ⟨f, fun A ↦ by simpa using hf A⟩)

/-- Completion of a blue $\mathbf{X}$-good embedding: for `1 ≤ t ≤ m`, `X.card = m`, and an
$\mathbf{X}$-good blue order embedding `φ` of `truncatedCube X t` into `Finset (Fin N)` with
`setFamilyVolume (Finset.univ.image φ) ≤ N - (m - t) * n`, the coloring `χ` contains either a blue
induced copy of `Finset (Fin m)` or a red induced copy of `Finset (Fin n)`. -/
theorem hasMonoPosetCopy_of_blue_goodEmbedding {n m t N : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    {X : Finset (Fin N)} (hX : X.card = m) {χ : Finset (Fin N) → Bool}
    {φ : {Z // Z ∈ truncatedCube X t} ↪o Finset (Fin N)}
    (hgood : IsGoodEmbedding X φ) (hblue : ∀ Z, χ (φ Z) = false)
    (hvol : setFamilyVolume (Finset.univ.image φ) ≤ N - (m - t) * n) :
    HasMonoPosetCopy (Finset (Fin m)) χ false ∨ HasMonoPosetCopy (Finset (Fin n)) χ true := by
  have hpos : 1 ≤ setFamilyVolume (Finset.univ.image φ) :=
    (ht1.trans htm).trans (hX ▸ card_le_setFamilyVolume_of_isGoodEmbedding ht1 hgood)
  exact hasMonoPosetCopy_of_blue_goodEmbedding_add ht1 hX hgood hblue (by omega)

/-- Additive-volume completion for a monochromatically red $t$-truncated blob: if `1 ≤ t`,
`X.card = n`, `Disjoint S X`, every member of `truncatedBlob S X t` is red (`true`), and
`(S ∪ X).card + (n - t) * m ≤ N`, then `χ` contains either a blue induced copy of
`Finset (Fin m)` or a red induced copy of `Finset (Fin n)`. -/
theorem hasMonoPosetCopy_of_red_truncatedBlob_add {n m t N : ℕ} (ht1 : 1 ≤ t)
    {S X : Finset (Fin N)} (hX : X.card = n) (hSX : Disjoint S X)
    {χ : Finset (Fin N) → Bool} (hred : ∀ Z ∈ truncatedBlob S X t, χ Z = true)
    (hvol : (S ∪ X).card + (n - t) * m ≤ N) :
    HasMonoPosetCopy (Finset (Fin m)) χ false ∨ HasMonoPosetCopy (Finset (Fin n)) χ true := by
  refine hasMonoPosetCopy_of_red_goodEmbedding_add ht1 hX
    (isGoodEmbedding_truncatedBlobGoodEmbedding hSX t) (fun Z ↦ hred _ ?_) ?_
  · rw [← image_truncatedBlobGoodEmbedding hSX t]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ Z)
  · rwa [image_truncatedBlobGoodEmbedding hSX t, setFamilyVolume_truncatedBlob hSX ht1]

/-- Completion of a monochromatically red $t$-truncated blob: for `1 ≤ t ≤ n`, `X.card = n`,
`Disjoint S X`, and a red `truncatedBlob S X t` with `(S ∪ X).card ≤ N - (n - t) * m`, the
coloring `χ` contains either a blue induced copy of `Finset (Fin m)` or a red induced copy of
`Finset (Fin n)`. -/
theorem hasMonoPosetCopy_of_red_truncatedBlob {n m t N : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    {S X : Finset (Fin N)} (hX : X.card = n) (hSX : Disjoint S X)
    {χ : Finset (Fin N) → Bool} (hred : ∀ Z ∈ truncatedBlob S X t, χ Z = true)
    (hvol : (S ∪ X).card ≤ N - (n - t) * m) :
    HasMonoPosetCopy (Finset (Fin m)) χ false ∨ HasMonoPosetCopy (Finset (Fin n)) χ true := by
  refine hasMonoPosetCopy_of_red_goodEmbedding ht1 htn hX
    (isGoodEmbedding_truncatedBlobGoodEmbedding hSX t) (fun Z ↦ hred _ ?_) ?_
  · rw [← image_truncatedBlobGoodEmbedding hSX t]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ Z)
  · rwa [image_truncatedBlobGoodEmbedding hSX t, setFamilyVolume_truncatedBlob hSX ht1]

/-- Diagonal slice-blob dichotomy on a finite Boolean lattice `Finset α`: for `s ≤ t` and
`(t - s + 2) * n ≤ Fintype.card α`, every blue/red coloring `χ : Finset α → Bool` contains either
a blue induced copy of `Finset (Fin n)` or a red induced copy of the `(s, t)`-truncated Boolean
lattice on `Fin n`. -/
theorem hasMonoPosetCopy_sliceTruncatedCube_of_mul_le {α : Type*} [Fintype α] {s t n : ℕ}
    (hst : s ≤ t) (hcard : (t - s + 2) * n ≤ Fintype.card α) (χ : Finset α → Bool) :
    HasMonoPosetCopy (Finset (Fin n)) χ false ∨
      HasMonoPosetCopy
        {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} χ true := by
  refine hasMonoPosetCopy_sliceTruncatedCube_of_add_mul_le ?_ χ
  have hsub : t + 1 - s = t - s + 1 := Nat.succ_sub hst
  have heq : n + (t - s + 1) * n = (t - s + 2) * n := by ring
  exact (hsub ▸ heq) ▸ hcard

/-- Diagonal slice-blob dichotomy on `Finset (Fin N)` at exact dimension `N = (t - s + 2) * n`
for `s ≤ t`: every blue/red coloring contains either a blue induced copy of `Finset (Fin n)` or a
red induced copy of `sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t`. -/
theorem hasMonoPosetCopy_sliceTruncatedCube_of_eq {s t n N : ℕ}
    (hst : s ≤ t) (hN : N = (t - s + 2) * n) (χ : Finset (Fin N) → Bool) :
    HasMonoPosetCopy (Finset (Fin n)) χ false ∨
      HasMonoPosetCopy
        {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} χ true :=
  hasMonoPosetCopy_sliceTruncatedCube_of_mul_le hst (by simp [hN]) χ

end TruncatedBlobCompletion

/-! ### 4. Truncation Counterexample and Positivity Sharpness -/

section Counterexamples

private lemma exists_strictMono_card_chain_of_hasMonoPosetCopy {d N : ℕ}
    {χ : Finset (Fin N) → Bool} {c : Bool} (h : HasMonoPosetCopy (Finset (Fin d)) χ c) :
    ∃ g : Fin (d + 1) → Fin (N + 1),
      StrictMono g ∧ ∀ i : Fin (d + 1), ∃ W : Finset (Fin N), W.card = (g i).1 ∧ χ W = c := by
  obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp h
  let cChain : Fin (d + 1) → Finset (Fin d) := fun i ↦
    Finset.univ.filter fun j : Fin d ↦ j.1 < i.1
  have hc_strict : StrictMono cChain := by
    intro i₁ i₂ hlt
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hlt⟩
    · have hi₁d : i₁.1 < d := by omega
      let j₀ : Fin d := ⟨i₁.1, hi₁d⟩
      have hmem₂ : j₀ ∈ cChain i₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlt⟩
      have hmem₁ : j₀ ∈ cChain i₁ := heq ▸ hmem₂
      exact (Nat.lt_irrefl i₁.1) (Finset.mem_filter.mp hmem₁).2
  refine ⟨fun i ↦ ⟨(f (cChain i)).card, by
    have hle := Finset.card_le_univ (f (cChain i))
    rw [Fintype.card_fin] at hle
    omega⟩, fun i₁ i₂ hlt ↦ Finset.card_lt_card (f.strictMono (hc_strict hlt)),
    fun i ↦ ⟨f (cChain i), rfl, hf (cChain i)⟩⟩

/-- At positive parameters `N = 4, n = 2, m = 3, t = 2` (`t ≤ n`), there exist disjoint nonempty
subsets `S, X ⊆ Finset.univ` (`X.card = 2`, `(S ∪ X).card ≤ 4 - (2 - 2) * 3`) and a coloring `χ`
making `literalTruncatedBlob S X 2` (`|Z| ≤ 2`) monochromatically red while avoiding both a blue
copy of `Finset (Fin 3)` and a red copy of `Finset (Fin 2)`. -/
theorem exists_counterexample_literalTruncatedBlob_completion :
    ∃ (S X : Finset (Fin 4)) (χ : Finset (Fin 4) → Bool),
      S.Nonempty ∧ X.card = 2 ∧ Disjoint S X ∧ (S ∪ X).card ≤ 4 - (2 - 2) * 3 ∧
        (∀ Z ∈ literalTruncatedBlob S X 2, χ Z = true) ∧
        ¬ HasMonoPosetCopy (Finset (Fin 3)) χ false ∧
        ¬ HasMonoPosetCopy (Finset (Fin 2)) χ true := by
  let S : Finset (Fin 4) := {2, 3}
  let X : Finset (Fin 4) := {0, 1}
  let χ : Finset (Fin 4) → Bool := fun Z ↦ decide (Z.card = 0 ∨ Z.card = 2)
  refine ⟨S, X, χ, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨hSZ, -, hZle⟩ := mem_literalTruncatedBlob_iff.mp hZ
    have hScard : S.card = 2 := by decide
    have hge : 2 ≤ Z.card := hScard ▸ Finset.card_le_card hSZ
    have hZeq : Z.card = 2 := by omega
    simp [χ, hZeq]
  · intro hblue
    obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_card_chain_of_hasMonoPosetCopy hblue
    have hsub : Finset.univ.image g ⊆ ({1, 3, 4} : Finset (Fin 5)) := by
      intro k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨W, hWcard, hWcol⟩ := hg_mem i
      have hnot : ¬ (W.card = 0 ∨ W.card = 2) := by simpa [χ] using hWcol
      have hk_lt : (g i).1 < 5 := (g i).2
      have hvals : (g i).1 = 1 ∨ (g i).1 = 3 ∨ (g i).1 = 4 := by omega
      rcases hvals with h1 | h3 | h4
      · have hgi : g i = 1 := Fin.ext h1; simp [hgi]
      · have hgi : g i = 3 := Fin.ext h3; simp [hgi]
      · have hgi : g i = 4 := Fin.ext h4; simp [hgi]
    have hcard_img : (Finset.univ.image g).card = 4 := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [hcard_img] at hle
    have h3card : ({1, 3, 4} : Finset (Fin 5)).card = 3 := by decide
    omega
  · intro hred
    obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_card_chain_of_hasMonoPosetCopy hred
    have hsub : Finset.univ.image g ⊆ ({0, 2} : Finset (Fin 5)) := by
      intro k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨W, hWcard, hWcol⟩ := hg_mem i
      have hor : W.card = 0 ∨ W.card = 2 := by simpa [χ] using hWcol
      rcases hor with h0 | h2
      · have hgi : g i = 0 := Fin.ext (hWcard.symm.trans h0); simp [hgi]
      · have hgi : g i = 2 := Fin.ext (hWcard.symm.trans h2); simp [hgi]
    have hcard_img : (Finset.univ.image g).card = 3 := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [hcard_img] at hle
    have h2card : ({0, 2} : Finset (Fin 5)).card = 2 := by decide
    omega

/-- Sharpness of `1 ≤ t` in good-embedding completion: at `t = 0` and `N = n = m = 1`, there exist
a singleton `X ⊆ Finset.univ`, an $\mathbf{X}$-good red order embedding `φ` of `truncatedCube X 0`
into `Finset (Fin 1)` of volume `0 ≤ 1 - (1 - 0) * 1`, and a coloring `χ` avoiding both blue and
red copies of `Finset (Fin 1)`. -/
theorem exists_counterexample_goodEmbedding_zero :
    ∃ (X : Finset (Fin 1)) (φ : {Z // Z ∈ truncatedCube X 0} ↪o Finset (Fin 1))
      (χ : Finset (Fin 1) → Bool),
      X.card = 1 ∧ IsGoodEmbedding X φ ∧ (∀ Z, χ (φ Z) = true) ∧
        setFamilyVolume (Finset.univ.image φ) ≤ 1 - (1 - 0) * 1 ∧
        ¬ HasMonoPosetCopy (Finset (Fin 1)) χ false ∧
        ¬ HasMonoPosetCopy (Finset (Fin 1)) χ true := by
  let X : Finset (Fin 1) := {0}
  have hZ_empty : ∀ Z : {Z // Z ∈ truncatedCube X 0}, Z.1 = ∅ := fun Z ↦
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_truncatedCube_iff.mp Z.2).2)
  let φ : {Z // Z ∈ truncatedCube X 0} ↪o Finset (Fin 1) :=
    OrderEmbedding.ofMapLEIff (fun _ ↦ ∅) fun Z₁ Z₂ ↦ by
      change (∅ : Finset (Fin 1)) ⊆ ∅ ↔ Z₁.1 ⊆ Z₂.1
      rw [hZ_empty Z₁, hZ_empty Z₂]
  let χ : Finset (Fin 1) → Bool := fun Z ↦ decide (Z = ∅)
  refine ⟨X, φ, χ, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isGoodEmbedding_iff]
    intro Z
    rw [hZ_empty Z]
    exact Finset.empty_inter X
  · intro Z
    simp [φ, χ]
  · rw [setFamilyVolume_def]
    have hsup : (Finset.univ.image φ).sup id ⊆ (∅ : Finset (Fin 1)) := by
      rw [sup_id_subset_iff]
      intro W hW
      obtain ⟨Z, -, rfl⟩ := Finset.mem_image.mp hW
      exact Finset.Subset.refl ∅
    simpa using Finset.card_le_card hsup
  · intro hblue
    obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_card_chain_of_hasMonoPosetCopy hblue
    have hlt01 : (g 0).1 < (g 1).1 := hg_mono (by decide : (0 : Fin 2) < 1)
    have hle1 : (g 1).1 < 2 := (g 1).2
    have hg0 : (g 0).1 = 0 := by omega
    obtain ⟨W, hWcard, hWcol⟩ := hg_mem 0
    have hWempty : W = ∅ := Finset.card_eq_zero.mp (hWcard.trans hg0)
    simp [χ, hWempty] at hWcol
  · intro hred
    obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_card_chain_of_hasMonoPosetCopy hred
    have hlt01 : (g 0).1 < (g 1).1 := hg_mono (by decide : (0 : Fin 2) < 1)
    have hle1 : (g 1).1 < 2 := (g 1).2
    have hg1 : (g 1).1 = 1 := by omega
    obtain ⟨W, hWcard, hWcol⟩ := hg_mem 1
    have hWempty : W = ∅ := by simpa [χ] using hWcol
    rw [hWempty, Finset.card_empty] at hWcard
    omega

end Counterexamples

end Papers.arxiv_2402_13423
