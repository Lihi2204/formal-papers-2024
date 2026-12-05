module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Greene
public import Papers.arxiv_2412_18058.CanonicalCycle

/-!
# Single-Cycle Classification and the Bounding Box Theorem

Formalizes Theorem 2.1(1) and Theorem 2.2 of `arXiv:2412.18058v1` under
standard Lean axioms inside `namespace Papers.arxiv_2412_18058`:

1. **Theorem 2.1(1)**: For $n \ge 1$, the single-cycle shapes $\mathcal{S}_{(n)}$ satisfy
   $\mathcal{S}_{(1)} = \{(1)\}$, $\mathcal{S}_{(2)} = \{(1^2)\}$, and
   $\mathcal{S}_{(n)} = \{\lambda \vdash n\} \setminus \{(n), (1^n)\}$ for $n \ge 3$,
   deduced from `attainableShapes_indiscrete` (`Corollary 3.6`).
2. **Theorem 2.2**: For every $n \in \mathbb{N}$ and $\alpha \vdash n$,
   $\mathcal{S}_\alpha \subseteq \mathcal{B}_\alpha$, proved via Schensted's theorem (`k = 1`
   case of Greene's theorem) applied to the cycle decomposition of $\sigma \in \mathcal{C}_\alpha$,
   grouping all fixed points into a single increasing subsequence.

## Main declarations

- `Papers.arxiv_2412_18058.attainableShapes_indiscrete_one`,
  `Papers.arxiv_2412_18058.attainableShapes_indiscrete_two`,
  `Papers.arxiv_2412_18058.attainableShapes_indiscrete_eq_sdiff_of_three_le`,
  `Papers.arxiv_2412_18058.thm_original_part_one`: Theorem 2.1(1).
- `Papers.arxiv_2412_18058.maxIncUnion_le_iff`,
  `Papers.arxiv_2412_18058.maxDecUnion_le_iff`,
  `Papers.arxiv_2412_18058.maxIncUnion_one_eq_rowLen_zero_rsk`,
  `Papers.arxiv_2412_18058.maxDecUnion_one_eq_colLen_zero_rsk`,
  `Papers.arxiv_2412_18058.le_maxIncUnion_one_iff_exists_strictMono`,
  `Papers.arxiv_2412_18058.le_maxDecUnion_one_iff_exists_strictAnti`:
  `k`-chain union characterizations and Greene/Schensted API helpers.
- `Papers.arxiv_2412_18058.rskShape_mem_boundingBox`,
  `Papers.arxiv_2412_18058.attainableShapes_subset_boundingBox`: Theorem 2.2.

## Source correspondence

Formalizes Section 2 (`main.tex:401-470`) of `arXiv:2412.18058v1`:

- `\label{thm: original paper main result}` part (1) (`main.tex:401-405`):
  `attainableShapes_indiscrete_one`, `attainableShapes_indiscrete_two`,
  `attainableShapes_indiscrete_eq_sdiff_of_three_le`, `thm_original_part_one`.
- `\label{thm:box}` (`main.tex:424-470`): `rskShape_mem_boundingBox`,
  `attainableShapes_subset_boundingBox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### Theorem 2.1(1): Single-cycle shapes -/

private theorem colLen_zero_le_self {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).colLen 0 ≤ n := by
  rw [YoungDiagram.colLen_zero_ofPartition]
  exact lam.card_parts_le

private theorem rowLen_zero_le_self {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen 0 ≤ n := by
  rw [YoungDiagram.rowLen_ofPartition]
  cases h : lam.parts.sort (· ≥ ·) with
  | nil => simp
  | cons a t =>
    have hsum : (a :: t).sum = n := h ▸ lam.sum_sort_parts
    simp only [List.getD_cons_zero, List.sum_cons] at hsum ⊢
    omega

private theorem colLen_zero_eq_self_iff {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).colLen 0 = n ↔ lam = TauCeti.Nat.Partition.ones n := by
  rw [YoungDiagram.colLen_zero_ofPartition]
  refine ⟨fun hcard ↦ _root_.Nat.Partition.ext ?_, fun h ↦ by subst h; simp⟩
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.eq_replicate]
  refine ⟨hcard, fun x hx ↦ ?_⟩
  have hxpos : 0 < x := lam.parts_pos hx
  by_contra hx1
  have hsum := congrArg Multiset.sum (Multiset.cons_erase hx)
  rw [Multiset.sum_cons, lam.parts_sum] at hsum
  have herase : (lam.parts.erase x).card • 1 ≤ (lam.parts.erase x).sum :=
    Multiset.card_nsmul_le_sum fun y hy ↦ lam.parts_pos (Multiset.mem_of_mem_erase hy)
  have hcard_e : (lam.parts.erase x).card = n - 1 := by
    rw [Multiset.card_erase_of_mem hx, hcard, Nat.pred_eq_sub_one]
  rw [smul_eq_mul, mul_one, hcard_e] at herase
  omega

private theorem rowLen_zero_eq_self_iff {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen 0 = n ↔ lam = _root_.Nat.Partition.indiscrete n := by
  refine ⟨fun hrow ↦ _root_.Nat.Partition.ext ?_, fun h ↦ ?_⟩
  · rw [YoungDiagram.rowLen_ofPartition] at hrow
    have hsum : (lam.parts.sort (· ≥ ·)).sum = n := lam.sum_sort_parts
    cases hs : lam.parts.sort (· ≥ ·) with
    | nil => rw [hs, List.getD_nil] at hrow; omega
    | cons a t =>
      rw [hs] at hrow hsum
      simp only [List.getD_cons_zero] at hrow
      subst hrow
      have htsum : t.sum = 0 := by simp only [List.sum_cons] at hsum; omega
      have ht : t = [] := by
        cases t with
        | nil => rfl
        | cons b u =>
          have hb : 0 < b := lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by simp [hs]))
          simp only [List.sum_cons] at htsum
          omega
      subst ht
      have hparts : lam.parts = {a} := by
        simpa [hs] using (lam.parts.sort_eq (· ≥ ·)).symm
      rw [hparts, _root_.Nat.Partition.indiscrete_parts hn.ne']
  · subst h
    rw [YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts hn.ne',
      Multiset.sort_singleton]
    rfl

/-- Theorem 2.1(1) for $n = 1$: $\mathcal{S}_{(1)} = \{(1)\}$. -/
theorem attainableShapes_indiscrete_one :
    attainableShapes (_root_.Nat.Partition.indiscrete 1) = {_root_.Nat.Partition.indiscrete 1} := by
  rw [attainableShapes_indiscrete one_pos]
  ext lam
  simp only [Set.mem_singleton_iff, mem_boundingBox_iff, boundingRowBound_apply,
    boundingColBound_apply, _root_.Nat.Partition.indiscrete_parts one_ne_zero,
    Multiset.card_singleton, Multiset.count_singleton, Multiset.mem_singleton]
  refine ⟨fun _ ↦ Subsingleton.elim lam _, fun h ↦ ?_⟩
  subst h
  exact ⟨(colLen_zero_le_self _).trans_eq (by decide), (rowLen_zero_le_self _).trans_eq (by decide)⟩

/-- Theorem 2.1(1) for $n = 2$: $\mathcal{S}_{(2)} = \{(1^2)\}$. -/
theorem attainableShapes_indiscrete_two :
    attainableShapes (_root_.Nat.Partition.indiscrete 2) = {TauCeti.Nat.Partition.ones 2} := by
  rw [attainableShapes_indiscrete two_pos]
  ext lam
  simp only [Set.mem_singleton_iff, mem_boundingBox_iff, boundingRowBound_apply,
    boundingColBound_apply, _root_.Nat.Partition.indiscrete_parts two_ne_zero,
    Multiset.card_singleton, Multiset.count_singleton, Multiset.mem_singleton]
  refine ⟨fun ⟨_, hrow⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hr1 : (YoungDiagram.ofPartition lam).rowLen 0 ≤ 1 := by simpa using hrow
    have hc2 : (YoungDiagram.ofPartition lam).colLen 0 = 2 := by
      have hcard := YoungDiagram.card_ofPartition lam
      rw [YoungDiagram.card_eq_colLen_of_rowLen_le_one hr1] at hcard
      exact hcard
    exact (colLen_zero_eq_self_iff two_pos lam).mp hc2
  · subst h
    refine ⟨(colLen_zero_le_self _).trans_eq (by decide), ?_⟩
    exact (YoungDiagram.rowLen_ofPartition_ones_le_one 2 0).trans_eq (by decide)

/-- Theorem 2.1(1) for $n \ge 3$:
$\mathcal{S}_{(n)} = \{\lambda \vdash n\} \setminus \{(n), (1^n)\}$. -/
theorem attainableShapes_indiscrete_eq_sdiff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    attainableShapes (_root_.Nat.Partition.indiscrete n) =
      Set.univ \ {_root_.Nat.Partition.indiscrete n, TauCeti.Nat.Partition.ones n} := by
  have hpos : 0 < n := by omega
  rw [attainableShapes_indiscrete hpos]
  ext lam
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and,
    not_or, mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
    _root_.Nat.Partition.indiscrete_parts hpos.ne', Multiset.card_singleton,
    Multiset.count_singleton, Multiset.mem_singleton]
  have hne1 : (1 : ℕ) ≠ n := by omega
  have hne2 : (2 : ℕ) ≠ n := by omega
  simp only [hne1, hne2, ↓reduceIte, add_zero]
  have hc_le := colLen_zero_le_self lam
  have hr_le := rowLen_zero_le_self lam
  rw [← rowLen_zero_eq_self_iff hpos lam, ← colLen_zero_eq_self_iff hpos lam]
  omega

/-- Bundled Theorem 2.1(1) (`\label{thm: original paper main result}`, part (1)) for all
$n \ge 1$. -/
theorem thm_original_part_one (n : ℕ) :
    (n = 1 → attainableShapes (_root_.Nat.Partition.indiscrete n) =
      {_root_.Nat.Partition.indiscrete n}) ∧
    (n = 2 → attainableShapes (_root_.Nat.Partition.indiscrete n) =
      {TauCeti.Nat.Partition.ones n}) ∧
    (3 ≤ n → attainableShapes (_root_.Nat.Partition.indiscrete n) =
      Set.univ \ {_root_.Nat.Partition.indiscrete n, TauCeti.Nat.Partition.ones n}) :=
  ⟨fun h1 ↦ h1 ▸ attainableShapes_indiscrete_one,
   fun h2 ↦ h2 ▸ attainableShapes_indiscrete_two,
   fun h3 ↦ attainableShapes_indiscrete_eq_sdiff_of_three_le h3⟩

/-! ### Canonical `k`-chain union and Greene/Schensted helper API -/

/-- Upper bound characterization for `List.maxIncUnion k w`. -/
theorem maxIncUnion_le_iff {k m : ℕ} {α : Type*} [LinearOrder α] {w : List α} :
    List.maxIncUnion k w ≤ m ↔ ∀ U : Finset (Fin w.length), List.IsIncUnion k w U → U.card ≤ m := by
  classical
  rw [List.maxIncUnion_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Upper bound characterization for `List.maxDecUnion k w`. -/
theorem maxDecUnion_le_iff {k m : ℕ} {α : Type*} [LinearOrder α] {w : List α} :
    List.maxDecUnion k w ≤ m ↔ ∀ U : Finset (Fin w.length), List.IsDecUnion k w U → U.card ≤ m := by
  classical
  rw [List.maxDecUnion_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- `k = 1` specialization of Greene's theorem for row lengths of `TauCeti.rsk`:
the longest strictly increasing subsequence of `List.ofFn σ` has length
`(YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0`. -/
theorem maxIncUnion_one_eq_rowLen_zero_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List.maxIncUnion 1 (List.ofFn σ) = (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 := by
  rw [Equiv.Perm.rowLen_ofPartition_rsk σ 0, List.maxIncUnion_zero, Nat.sub_zero]

/-- `k = 1` specialization of Greene's theorem for column lengths of `TauCeti.rsk`:
the longest strictly decreasing subsequence of `List.ofFn σ` has length
`(YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen 0`. -/
theorem maxDecUnion_one_eq_colLen_zero_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List.maxDecUnion 1 (List.ofFn σ) = (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen 0 := by
  rw [Equiv.Perm.colLen_ofPartition_rsk σ 0, List.maxDecUnion_zero, Nat.sub_zero]

/-- A permutation `σ : Equiv.Perm (Fin n)` satisfies `m ≤ List.maxIncUnion 1 (List.ofFn σ)` iff
there exists a strictly increasing subsequence of length `m` in `σ`. -/
theorem le_maxIncUnion_one_iff_exists_strictMono {n m : ℕ} {σ : Equiv.Perm (Fin n)} :
    m ≤ List.maxIncUnion 1 (List.ofFn σ) ↔
      ∃ f : Fin m ↪o Fin n, StrictMono (fun r ↦ σ (f r)) := by
  let e : Fin (List.ofFn σ).length ≃o Fin n := Fin.castOrderIso (List.length_ofFn (f := σ))
  have hval : ∀ i : Fin (List.ofFn σ).length, (List.ofFn σ)[i] = σ (e i) := fun i ↦ by
    rw [Fin.getElem_fin, List.getElem_ofFn]; rfl
  constructor
  · intro hm
    obtain ⟨U, ⟨C, hC, rfl⟩, hcard⟩ := List.exists_isIncUnion_card_eq_maxIncUnion 1 (List.ofFn σ)
    have hU : (Finset.univ : Finset (Fin 1)).biUnion C = C 0 := by ext x; simp
    rw [hU] at hcard
    let iso : Fin (C 0).card ≃o ↥(C 0) := (C 0).orderIsoOfFin rfl
    let emb : Fin m ↪o Fin n := (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card)).trans
      (iso.toOrderEmbedding.trans ((OrderEmbedding.subtype (· ∈ C 0)).trans e.toOrderEmbedding))
    refine ⟨emb, fun r s hrs ↦ ?_⟩
    have hr' : (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) r) <
        Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) s := hrs
    let i := (iso (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) r)).1
    let j := (iso (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) s)).1
    have hi : i ∈ C 0 := (iso _).2
    have hj : j ∈ C 0 := (iso _).2
    have hij : i < j := iso.strictMono hr'
    have hlt := (hC 0) hi hj hij
    rwa [hval i, hval j] at hlt
  · rintro ⟨f, hf⟩
    let S : Finset (Fin (List.ofFn σ).length) :=
      Finset.univ.map (f.trans e.symm.toOrderEmbedding).toEmbedding
    have hS : List.IsIncPosChain (List.ofFn σ) S := by
      intro i j hi hj hij
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj
      have hrs : r < s := by
        simpa [e] using f.lt_iff_lt.mp (e.symm.lt_iff_lt.mp hij)
      simpa [hval, e] using hf hrs
    have hU : List.IsIncUnion 1 (List.ofFn σ) S := ⟨fun _ ↦ S, fun _ ↦ hS, by ext x; simp⟩
    have hcard : S.card = m := by simp [S]
    exact hcard ▸ hU.card_le_maxIncUnion

/-- A permutation `σ : Equiv.Perm (Fin n)` satisfies `m ≤ List.maxDecUnion 1 (List.ofFn σ)` iff
there exists a strictly decreasing subsequence of length `m` in `σ`. -/
theorem le_maxDecUnion_one_iff_exists_strictAnti {n m : ℕ} {σ : Equiv.Perm (Fin n)} :
    m ≤ List.maxDecUnion 1 (List.ofFn σ) ↔
      ∃ f : Fin m ↪o Fin n, StrictAnti (fun r ↦ σ (f r)) := by
  let e : Fin (List.ofFn σ).length ≃o Fin n := Fin.castOrderIso (List.length_ofFn (f := σ))
  have hval : ∀ i : Fin (List.ofFn σ).length, (List.ofFn σ)[i] = σ (e i) := fun i ↦ by
    rw [Fin.getElem_fin, List.getElem_ofFn]; rfl
  constructor
  · intro hm
    obtain ⟨U, ⟨C, hC, rfl⟩, hcard⟩ := List.exists_isDecUnion_card_eq_maxDecUnion 1 (List.ofFn σ)
    have hU : (Finset.univ : Finset (Fin 1)).biUnion C = C 0 := by ext x; simp
    rw [hU] at hcard
    let iso : Fin (C 0).card ≃o ↥(C 0) := (C 0).orderIsoOfFin rfl
    let emb : Fin m ↪o Fin n := (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card)).trans
      (iso.toOrderEmbedding.trans ((OrderEmbedding.subtype (· ∈ C 0)).trans e.toOrderEmbedding))
    refine ⟨emb, fun r s hrs ↦ ?_⟩
    have hr' : (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) r) <
        Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) s := hrs
    let i := (iso (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) r)).1
    let j := (iso (Fin.castLEOrderEmb (by omega : m ≤ (C 0).card) s)).1
    have hi : i ∈ C 0 := (iso _).2
    have hj : j ∈ C 0 := (iso _).2
    have hij : i < j := iso.strictMono hr'
    have hlt := (hC 0) hi hj hij
    rwa [hval i, hval j] at hlt
  · rintro ⟨f, hf⟩
    let S : Finset (Fin (List.ofFn σ).length) :=
      Finset.univ.map (f.trans e.symm.toOrderEmbedding).toEmbedding
    have hS : List.IsDecPosChain (List.ofFn σ) S := by
      intro i j hi hj hij
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj
      have hrs : r < s := by
        simpa [e] using f.lt_iff_lt.mp (e.symm.lt_iff_lt.mp hij)
      simpa [hval, e] using hf hrs
    have hU : List.IsDecUnion 1 (List.ofFn σ) S := ⟨fun _ ↦ S, fun _ ↦ hS, by ext x; simp⟩
    have hcard : S.card = m := by simp [S]
    exact hcard ▸ hU.card_le_maxDecUnion

/-! ### Theorem 2.2: The bounding box theorem -/

private theorem subset_sort_emb {α : Type*} {w : List α} (A S : Finset (Fin w.length)) :
    ∃ f : Fin (S ∩ A).card ↪o Fin ((A.sort (· ≤ ·)).map (fun i ↦ w[i])).length,
      ∀ q : Fin (S ∩ A).card, ((A.sort (· ≤ ·)).map (fun i ↦ w[i]))[f q] =
        w[((S ∩ A).orderIsoOfFin rfl q : Fin w.length)] := by
  let L := A.sort (· ≤ ·)
  let wt := L.map (fun i ↦ w[i])
  have hwtlen : wt.length = A.card := by simp [wt, L]
  let e : Fin (S ∩ A).card ≃o ↥(S ∩ A) := (S ∩ A).orderIsoOfFin rfl
  let idxOf : ↥A ≃o Fin A.card := (A.orderIsoOfFin rfl).symm
  let g : Fin (S ∩ A).card → Fin wt.length := fun q ↦
    Fin.cast hwtlen.symm (idxOf ⟨(e q).1, (Finset.mem_inter.mp (e q).2).2⟩)
  refine ⟨OrderEmbedding.ofStrictMono g (fun _ _ hrs ↦ idxOf.strictMono (e.strictMono hrs)),
    fun q ↦ ?_⟩
  change wt[(g q).1] = w[(e q).1]
  rw [List.getElem_map]
  congr 1
  let k : Fin A.card := idxOf ⟨(e q).1, (Finset.mem_inter.mp (e q).2).2⟩
  simpa [L, g, k, idxOf] using
    (Finset.orderEmbOfFin_apply A rfl k).symm.trans (Finset.coe_orderIsoOfFin_apply A rfl k).symm

private theorem card_le_sum_inter {β ι : Type*} [DecidableEq β] (S : Finset β) (I : Finset ι)
    (A : ι → Finset β) (hcov : ∀ i : β, ∃ t ∈ I, i ∈ A t) :
    S.card ≤ ∑ t ∈ I, (S ∩ A t).card := by
  have hsub : S ⊆ I.biUnion A := fun i _ ↦ Finset.mem_biUnion.mpr (hcov i)
  calc S.card = (S ∩ I.biUnion A).card := by rw [Finset.inter_eq_left.mpr hsub]
    _ = (I.biUnion (fun t ↦ S ∩ A t)).card := by rw [Finset.inter_biUnion]
    _ ≤ ∑ t ∈ I, (S ∩ A t).card := Finset.card_biUnion_le

private theorem maxIncUnion_one_le_sum {α ι : Type*} [LinearOrder α] (w : List α) (I : Finset ι)
    (A : ι → Finset (Fin w.length)) (hcov : ∀ i : Fin w.length, ∃ t ∈ I, i ∈ A t) :
    List.maxIncUnion 1 w ≤
      ∑ t ∈ I, List.maxIncUnion 1 (((A t).sort (· ≤ ·)).map fun i ↦ w[i]) := by
  rw [maxIncUnion_le_iff]
  rintro S ⟨C, hC, rfl⟩
  have hU : (Finset.univ : Finset (Fin 1)).biUnion C = C 0 := by ext x; simp
  rw [hU]
  refine (card_le_sum_inter (C 0) I A hcov).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  obtain ⟨emb, hemb⟩ := subset_sort_emb (w := w) (A t) (C 0)
  let wt := ((A t).sort (· ≤ ·)).map (fun i ↦ w[i])
  let T : Finset (Fin wt.length) := Finset.univ.map emb.toEmbedding
  have hT : List.IsIncPosChain wt T := by
    intro i j hi hj hij
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj
    have hrs : r < s := emb.lt_iff_lt.mp hij
    change wt[emb r] < wt[emb s]
    dsimp only [wt]
    rw [hemb r, hemb s]
    let e : Fin (C 0 ∩ A t).card ≃o ↥(C 0 ∩ A t) := (C 0 ∩ A t).orderIsoOfFin rfl
    exact (hC 0) (Finset.mem_inter.mp (e r).2).1 (Finset.mem_inter.mp (e s).2).1 (e.strictMono hrs)
  have hTU : List.IsIncUnion 1 wt T := ⟨fun _ ↦ T, fun _ ↦ hT, by ext x; simp⟩
  have hcard : (C 0 ∩ A t).card = T.card := by simp [T]
  exact hcard ▸ hTU.card_le_maxIncUnion

private theorem maxDecUnion_one_le_sum {α ι : Type*} [LinearOrder α] (w : List α) (I : Finset ι)
    (A : ι → Finset (Fin w.length)) (hcov : ∀ i : Fin w.length, ∃ t ∈ I, i ∈ A t) :
    List.maxDecUnion 1 w ≤
      ∑ t ∈ I, List.maxDecUnion 1 (((A t).sort (· ≤ ·)).map fun i ↦ w[i]) := by
  rw [maxDecUnion_le_iff]
  rintro S ⟨C, hC, rfl⟩
  have hU : (Finset.univ : Finset (Fin 1)).biUnion C = C 0 := by ext x; simp
  rw [hU]
  refine (card_le_sum_inter (C 0) I A hcov).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  obtain ⟨emb, hemb⟩ := subset_sort_emb (w := w) (A t) (C 0)
  let wt := ((A t).sort (· ≤ ·)).map (fun i ↦ w[i])
  let T : Finset (Fin wt.length) := Finset.univ.map emb.toEmbedding
  have hT : List.IsDecPosChain wt T := by
    intro i j hi hj hij
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj
    have hrs : r < s := emb.lt_iff_lt.mp hij
    change wt[emb s] < wt[emb r]
    dsimp only [wt]
    rw [hemb r, hemb s]
    let e : Fin (C 0 ∩ A t).card ≃o ↥(C 0 ∩ A t) := (C 0 ∩ A t).orderIsoOfFin rfl
    exact (hC 0) (Finset.mem_inter.mp (e r).2).1 (Finset.mem_inter.mp (e s).2).1 (e.strictMono hrs)
  have hTU : List.IsDecUnion 1 wt T := ⟨fun _ ↦ T, fun _ ↦ hT, by ext x; simp⟩
  have hcard : (C 0 ∩ A t).card = T.card := by simp [T]
  exact hcard ▸ hTU.card_le_maxDecUnion

private theorem maxIncUnion_le_of_emb {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u : List α} {v : List β} (f : Fin u.length ↪o Fin v.length)
    (hf : ∀ ⦃i j : Fin u.length⦄, u[i] < u[j] → v[f i] < v[f j]) (k : ℕ) :
    List.maxIncUnion k u ≤ List.maxIncUnion k v := by
  rw [maxIncUnion_le_iff]
  rintro U ⟨C, hC, rfl⟩
  let C' : Fin k → Finset (Fin v.length) := fun t ↦ (C t).map f.toEmbedding
  have hC' : ∀ t, List.IsIncPosChain v (C' t) := fun t i j hi hj hij ↦ by
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    exact hf ((hC t) hi' hj' (f.lt_iff_lt.mp hij))
  have hbi : (Finset.univ.biUnion C).map f.toEmbedding = Finset.univ.biUnion C' := by
    ext x
    simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and, C']
    exact ⟨fun ⟨a, ⟨t, ha⟩, h⟩ ↦ ⟨t, a, ha, h⟩, fun ⟨t, a, ha, h⟩ ↦ ⟨a, ⟨t, ha⟩, h⟩⟩
  rw [← Finset.card_map f.toEmbedding, hbi]
  exact List.IsIncUnion.card_le_maxIncUnion ⟨C', hC', rfl⟩

private theorem maxDecUnion_le_of_emb {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u : List α} {v : List β} (f : Fin u.length ↪o Fin v.length)
    (hf : ∀ ⦃i j : Fin u.length⦄, u[j] < u[i] → v[f j] < v[f i]) (k : ℕ) :
    List.maxDecUnion k u ≤ List.maxDecUnion k v := by
  rw [maxDecUnion_le_iff]
  rintro U ⟨C, hC, rfl⟩
  let C' : Fin k → Finset (Fin v.length) := fun t ↦ (C t).map f.toEmbedding
  have hC' : ∀ t, List.IsDecPosChain v (C' t) := fun t i j hi hj hij ↦ by
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    exact hf ((hC t) hi' hj' (f.lt_iff_lt.mp hij))
  have hbi : (Finset.univ.biUnion C).map f.toEmbedding = Finset.univ.biUnion C' := by
    ext x
    simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and, C']
    exact ⟨fun ⟨a, ⟨t, ha⟩, h⟩ ↦ ⟨t, a, ha, h⟩, fun ⟨t, a, ha, h⟩ ↦ ⟨a, ⟨t, ha⟩, h⟩⟩
  rw [← Finset.card_map f.toEmbedding, hbi]
  exact List.IsDecUnion.card_le_maxDecUnion ⟨C', hC', rfl⟩

private theorem maxIncUnion_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (k : ℕ) (w : List α) :
    List.maxIncUnion k (w.map f) = List.maxIncUnion k w :=
  le_antisymm
    (maxIncUnion_le_of_emb (Fin.castOrderIso (List.length_map f)).toOrderEmbedding
      (fun _ _ h ↦ hf.lt_iff_lt.mp (by simpa using h)) k)
    (maxIncUnion_le_of_emb (Fin.castOrderIso (List.length_map f).symm).toOrderEmbedding
      (fun _ _ h ↦ by simpa [hf.lt_iff_lt] using h) k)

private theorem maxDecUnion_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (k : ℕ) (w : List α) :
    List.maxDecUnion k (w.map f) = List.maxDecUnion k w :=
  le_antisymm
    (maxDecUnion_le_of_emb (Fin.castOrderIso (List.length_map f)).toOrderEmbedding
      (fun _ _ h ↦ hf.lt_iff_lt.mp (by simpa using h)) k)
    (maxDecUnion_le_of_emb (Fin.castOrderIso (List.length_map f).symm).toOrderEmbedding
      (fun _ _ h ↦ by simpa [hf.lt_iff_lt] using h) k)

private theorem maxDecUnion_one_le_of_indiscrete {k : ℕ} (hk : 2 ≤ k)
    {τ : Equiv.Perm (Fin k)} (hτ : τ ∈ conjClass (_root_.Nat.Partition.indiscrete k)) :
    List.maxDecUnion 1 (List.ofFn τ) ≤ if k = 2 then 2 else k - 1 := by
  have hmem : rskShape τ ∈ attainableShapes (_root_.Nat.Partition.indiscrete k) :=
    mem_attainableShapes_iff.mpr ⟨τ, mem_conjClass_iff.mp hτ, rfl⟩
  rw [maxDecUnion_one_eq_colLen_zero_rsk, ← rskShape_apply]
  by_cases hk2 : k = 2
  · subst hk2
    rw [attainableShapes_indiscrete_two, Set.mem_singleton_iff] at hmem
    rw [hmem, YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
    simp
  · have hk3 : 3 ≤ k := by omega
    rw [attainableShapes_indiscrete_eq_sdiff_of_three_le hk3, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    have hne : (YoungDiagram.ofPartition (rskShape τ)).colLen 0 ≠ k :=
      (colLen_zero_eq_self_iff (by omega) _).not.mpr hmem.2.2
    have hle := colLen_zero_le_self (rskShape τ)
    simp only [hk2, ↓reduceIte]
    omega

private theorem maxIncUnion_one_le_of_indiscrete {k : ℕ} (hk : 2 ≤ k)
    {τ : Equiv.Perm (Fin k)} (hτ : τ ∈ conjClass (_root_.Nat.Partition.indiscrete k)) :
    List.maxIncUnion 1 (List.ofFn τ) ≤ k - 1 := by
  have hmem : rskShape τ ∈ attainableShapes (_root_.Nat.Partition.indiscrete k) :=
    mem_attainableShapes_iff.mpr ⟨τ, mem_conjClass_iff.mp hτ, rfl⟩
  rw [maxIncUnion_one_eq_rowLen_zero_rsk, ← rskShape_apply]
  by_cases hk2 : k = 2
  · subst hk2
    rw [attainableShapes_indiscrete_two, Set.mem_singleton_iff] at hmem
    rw [hmem]
    exact (YoungDiagram.rowLen_ofPartition_ones_le_one 2 0).trans_eq (by decide)
  · have hk3 : 3 ≤ k := by omega
    rw [attainableShapes_indiscrete_eq_sdiff_of_three_le hk3, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    have hne : (YoungDiagram.ofPartition (rskShape τ)).rowLen 0 ≠ k :=
      (rowLen_zero_eq_self_iff (by omega) _).not.mpr hmem.2.1
    have hle := rowLen_zero_le_self (rskShape τ)
    omega

private theorem maxDecUnion_one_le_one_of_pairwise_lt {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.Pairwise (· < ·)) : List.maxDecUnion 1 w ≤ 1 := by
  rw [maxDecUnion_le_iff]
  rintro U ⟨C, hC, rfl⟩
  have hU : (Finset.univ : Finset (Fin 1)).biUnion C = C 0 := by ext x; simp
  rw [hU]
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hdesc : w[j] < w[i] := (hC 0) hi hj hlt
    have hasc : w[i] < w[j] := List.pairwise_iff_getElem.mp hw i.1 j.1 i.2 j.2 hlt
    exact lt_asymm hdesc hasc
  · have hdesc : w[i] < w[j] := (hC 0) hj hi hlt
    have hasc : w[j] < w[i] := List.pairwise_iff_getElem.mp hw j.1 i.1 j.2 i.2 hlt
    exact lt_asymm hdesc hasc

private theorem cycleFactor_restricted_word_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    {c : Equiv.Perm (Fin n)} (hc : c ∈ σ.cycleFactorsFinset) :
    let e : Fin (List.ofFn σ).length ≃o Fin n := Fin.castOrderIso (List.length_ofFn (f := σ))
    let A : Finset (Fin (List.ofFn σ).length) := c.support.map e.symm.toEmbedding
    ∃ (τ : Equiv.Perm (Fin c.support.card)) (f : Fin c.support.card → Fin n),
      StrictMono f ∧ τ ∈ conjClass (_root_.Nat.Partition.indiscrete c.support.card) ∧
        (A.sort (· ≤ ·)).map (fun i ↦ (List.ofFn σ)[i]) = (List.ofFn τ).map f := by
  intro e A
  have hc_prop := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  have hcyc : c.IsCycle := hc_prop.1
  have hk2 : 2 ≤ c.support.card := hcyc.two_le_card_support
  let iso : Fin c.support.card ≃o ↥c.support := c.support.orderIsoOfFin rfl
  let τ : Equiv.Perm (Fin c.support.card) := iso.toEquiv.symm.permCongr c.subtypePermOfSupport
  let f : Fin c.support.card → Fin n := fun r ↦ (iso r).1
  have hf : StrictMono f := fun r s hrs ↦ iso.strictMono hrs
  have hsame : ∀ r s : Fin c.support.card, τ.SameCycle r s := fun r s ↦ by
    have hcr : c (iso r).1 ≠ (iso r).1 := Equiv.Perm.mem_support.mp (iso r).2
    have hcs : c (iso s).1 ≠ (iso s).1 := Equiv.Perm.mem_support.mp (iso s).2
    have hsub : c.subtypePermOfSupport.SameCycle (iso r) (iso s) :=
      Equiv.Perm.sameCycle_subtypePerm.mpr (hcyc.sameCycle hcr hcs)
    simpa [τ] using
      (Equiv.Perm.sameCycle_permCongr c.subtypePermOfSupport iso.toEquiv.symm).mpr hsub
  have hτ : τ ∈ conjClass (_root_.Nat.Partition.indiscrete c.support.card) := by
    rw [mem_conjClass_iff, _root_.Nat.Partition.indiscrete_parts (by omega)]
    simpa only [Fintype.card_fin] using
      Equiv.Perm.fullCycleType_of_forall_sameCycle τ (fun s ↦ hsame ⟨0, by omega⟩ s)
  let L : List (Fin (List.ofFn σ).length) := (List.finRange c.support.card).map fun r ↦ e.symm (f r)
  have hL_pw : L.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun h ↦ e.symm.strictMono (hf h)
  have hA_pw : (A.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort A).pairwise
  have hperm : (A.sort (· ≤ ·)).Perm L := by
    refine (List.perm_of_nodup_nodup_toFinset_eq (A.sort_nodup _)
      (hL_pw.imp fun h ↦ ne_of_lt h).nodup ?_)
    ext i
    simp only [Finset.mem_sort, List.mem_toFinset, L, List.mem_map, List.mem_finRange, true_and,
      A, Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨fun ⟨x, hx, hxi⟩ ↦ ⟨iso.symm ⟨x, hx⟩, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨f r, (iso r).2, hr⟩⟩
    simpa [f] using hxi
  have hsort_eq : A.sort (· ≤ ·) = L :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
      hA_pw hL_pw hperm
  refine ⟨τ, f, hf, hτ, ?_⟩
  rw [hsort_eq]
  simp only [L, List.map_map, Function.comp_def]
  have hcongr : ((List.finRange c.support.card).map fun r ↦ (List.ofFn σ)[e.symm (f r)]) =
      ((List.finRange c.support.card).map fun r ↦ f (τ r)) := by
    refine List.map_congr_left fun r _ ↦ ?_
    have hget : (List.ofFn σ)[e.symm (f r)] = σ (f r) := by
      rw [Fin.getElem_fin, List.getElem_ofFn]; rfl
    have hc_eq : σ (f r) = c (f r) := (hc_prop.2 (f r) (iso r).2).symm
    have hτr : f (τ r) = c (f r) := by
      simp [f, τ, Equiv.permCongr_apply, Equiv.Perm.subtypePermOfSupport]
    rw [hget, hc_eq, hτr]
  rw [hcongr, List.ofFn_eq_map, List.map_map]
  rfl

private theorem fixedPoints_restricted_word_maxDecUnion_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    {α : n.Partition} (hσ : σ ∈ conjClass α) :
    let e : Fin (List.ofFn σ).length ≃o Fin n := Fin.castOrderIso (List.length_ofFn (f := σ))
    let A : Finset (Fin (List.ofFn σ).length) := σ.supportᶜ.map e.symm.toEmbedding
    List.maxDecUnion 1 ((A.sort (· ≤ ·)).map (fun i ↦ (List.ofFn σ)[i])) ≤
      if (1 : ℕ) ∈ α.parts then 1 else 0 := by
  intro e A
  by_cases h1 : (1 : ℕ) ∈ α.parts
  · simp only [h1, ↓reduceIte]
    refine maxDecUnion_one_le_one_of_pairwise_lt ?_
    rw [List.pairwise_map]
    refine (Finset.sortedLT_sort A).pairwise.imp_of_mem fun {i j} hi hj hij ↦ ?_
    rw [Finset.mem_sort] at hi hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hj
    simp only [Equiv.toEmbedding_apply, OrderIso.coe_toEquiv] at hij ⊢
    have hfx : σ x = x := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hx)
    have hfy : σ y = y := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hy)
    have hxi : (List.ofFn σ)[e.symm x] = x := by
      rw [Fin.getElem_fin, List.getElem_ofFn]; exact hfx
    have hyj : (List.ofFn σ)[e.symm y] = y := by
      rw [Fin.getElem_fin, List.getElem_ofFn]; exact hfy
    rw [hxi, hyj]
    exact e.symm.lt_iff_lt.mp hij
  · simp only [h1, ↓reduceIte]
    have hcnt : α.parts.count 1 = 0 := Multiset.count_eq_zero.mpr h1
    rw [← mem_conjClass_iff.mp hσ, Equiv.Perm.count_one_fullCycleType, Fintype.card_fin] at hcnt
    have hsupp : σ.support = Finset.univ := Finset.eq_univ_of_card _ (by
      have := Finset.card_le_univ σ.support; rw [Fintype.card_fin] at this ⊢; omega)
    have hA : A = ∅ := by simp [A, hsupp]
    rw [hA, Finset.sort_empty, List.map_nil, maxDecUnion_le_iff]
    intro U _
    exact (Finset.card_le_univ U).trans_eq (by simp)

private theorem sum_cycleFactorsFinset_card_sub_one {n : ℕ} (σ : Equiv.Perm (Fin n))
    {α : n.Partition} (hσ : σ ∈ conjClass α) :
    (∑ c : σ.cycleFactorsFinset, (c.1.support.card - 1)) = n - α.parts.card := by
  have hsum_c : ∑ c : σ.cycleFactorsFinset, c.1.support.card = σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType σ, Equiv.Perm.cycleType_def]
    rw [Finset.sum_coe_sort σ.cycleFactorsFinset (fun c ↦ c.support.card)]
    simp
  have hsub : (∑ c : σ.cycleFactorsFinset, (c.1.support.card - 1)) +
      σ.cycleFactorsFinset.card = ∑ c : σ.cycleFactorsFinset, c.1.support.card := by
    have hcard_f : σ.cycleFactorsFinset.card = ∑ _ : σ.cycleFactorsFinset, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]
    rw [hcard_f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.two_le_card_support
    omega
  have hcard : α.parts.card = σ.cycleFactorsFinset.card + (n - σ.support.card) := by
    rw [← mem_conjClass_iff.mp hσ, Equiv.Perm.fullCycleType_def, Equiv.Perm.card_parts_partition,
      Equiv.Perm.cycleType_def, Multiset.card_map, Finset.card_val, Fintype.card_fin]
  have hle1 : σ.cycleFactorsFinset.card ≤ σ.support.card := by
    rw [← hsum_c, ← Fintype.card_coe, ← Finset.card_univ]
    simpa using Finset.card_nsmul_le_sum Finset.univ
      (fun c : σ.cycleFactorsFinset ↦ c.1.support.card) 1 fun c _ ↦ by
        have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.two_le_card_support; omega
  have hle2 : σ.support.card ≤ n := by
    simpa using Finset.card_le_univ σ.support
  omega

private theorem sum_cycleFactorsFinset_count_two {n : ℕ} (σ : Equiv.Perm (Fin n))
    {α : n.Partition} (hσ : σ ∈ conjClass α) :
    (∑ c : σ.cycleFactorsFinset, if c.1.support.card = 2 then 1 else 0) = α.parts.count 2 := by
  rw [← mem_conjClass_iff.mp hσ, Equiv.Perm.count_fullCycleType_of_ne_one σ (by decide),
    Equiv.Perm.CycleType.count_def, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_one, Fintype.card_subtype]

/-- Pointwise form of Theorem 2.2: for every `σ ∈ conjClass α`,
`rskShape σ ∈ boundingBox α`. -/
theorem rskShape_mem_boundingBox {n : ℕ} {α : n.Partition} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ conjClass α) : rskShape σ ∈ boundingBox α := by
  rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply, rskShape_apply,
    ← maxDecUnion_one_eq_colLen_zero_rsk, ← maxIncUnion_one_eq_rowLen_zero_rsk]
  let e : Fin (List.ofFn σ).length ≃o Fin n := Fin.castOrderIso (List.length_ofFn (f := σ))
  let A_c : σ.cycleFactorsFinset → Finset (Fin (List.ofFn σ).length) :=
    fun c ↦ c.1.support.map e.symm.toEmbedding
  let A_fix : Finset (Fin (List.ofFn σ).length) := σ.supportᶜ.map e.symm.toEmbedding
  refine ⟨?_, ?_⟩
  · let A : Option σ.cycleFactorsFinset → Finset (Fin (List.ofFn σ).length) :=
      fun t ↦ match t with
        | none => A_fix
        | some c => A_c c
    have hcov : ∀ i : Fin (List.ofFn σ).length, ∃ t ∈ (Finset.univ :
        Finset (Option σ.cycleFactorsFinset)), i ∈ A t := fun i ↦ by
      by_cases hi : e i ∈ σ.support
      · obtain ⟨c, hc, hmem⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
        exact ⟨some ⟨c, hc⟩, Finset.mem_univ _, Finset.mem_map.mpr ⟨e i, hmem, by simp⟩⟩
      · exact ⟨none, Finset.mem_univ _, Finset.mem_map.mpr ⟨e i, Finset.mem_compl.mpr hi, by simp⟩⟩
    have hle := maxDecUnion_one_le_sum (List.ofFn σ) Finset.univ A hcov
    rw [Fintype.sum_option] at hle
    have hfix := fixedPoints_restricted_word_maxDecUnion_le σ hσ
    have hcyc : ∀ c : σ.cycleFactorsFinset,
        List.maxDecUnion 1 (((A_c c).sort (· ≤ ·)).map (fun i ↦ (List.ofFn σ)[i])) ≤
          (c.1.support.card - 1) + if c.1.support.card = 2 then 1 else 0 := fun c ↦ by
      obtain ⟨τ, f, hf, hτ, heq⟩ := cycleFactor_restricted_word_eq σ c.2
      rw [heq, maxDecUnion_map_of_strictMono hf]
      have hk2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.two_le_card_support
      have hbd := maxDecUnion_one_le_of_indiscrete hk2 hτ
      by_cases h2 : c.1.support.card = 2 <;> simp only [h2, ↓reduceIte] at hbd ⊢ <;> omega
    calc List.maxDecUnion 1 (List.ofFn σ)
      _ ≤ List.maxDecUnion 1 ((A_fix.sort (· ≤ ·)).map (fun i ↦ (List.ofFn σ)[i])) +
            ∑ c : σ.cycleFactorsFinset,
              List.maxDecUnion 1 (((A_c c).sort (· ≤ ·)).map (fun i ↦ (List.ofFn σ)[i])) := hle
      _ ≤ (if (1 : ℕ) ∈ α.parts then 1 else 0) +
            ∑ c : σ.cycleFactorsFinset,
              ((c.1.support.card - 1) + if c.1.support.card = 2 then 1 else 0) :=
            add_le_add hfix (Finset.sum_le_sum fun c _ ↦ hcyc c)
      _ = n - α.parts.card + α.parts.count 2 + if (1 : ℕ) ∈ α.parts then 1 else 0 := by
            rw [Finset.sum_add_distrib, sum_cycleFactorsFinset_card_sub_one σ hσ,
              sum_cycleFactorsFinset_count_two σ hσ]; omega
  · let B : σ.cycleFactorsFinset ⊕ ↥σ.supportᶜ → Finset (Fin (List.ofFn σ).length) :=
      Sum.elim A_c (fun x ↦ {e.symm x.1})
    have hcov : ∀ i : Fin (List.ofFn σ).length, ∃ t ∈ (Finset.univ :
        Finset (σ.cycleFactorsFinset ⊕ ↥σ.supportᶜ)), i ∈ B t := fun i ↦ by
      by_cases hi : e i ∈ σ.support
      · obtain ⟨c, hc, hmem⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
        exact ⟨Sum.inl ⟨c, hc⟩, Finset.mem_univ _, Finset.mem_map.mpr ⟨e i, hmem, by simp⟩⟩
      · exact ⟨Sum.inr ⟨e i, Finset.mem_compl.mpr hi⟩, Finset.mem_univ _, by simp [B]⟩
    have hle := maxIncUnion_one_le_sum (List.ofFn σ) Finset.univ B hcov
    rw [Fintype.sum_sum_type] at hle
    have hcyc : ∀ c : σ.cycleFactorsFinset,
        List.maxIncUnion 1 (((A_c c).sort (· ≤ ·)).map (fun i ↦ (List.ofFn σ)[i])) ≤
          c.1.support.card - 1 := fun c ↦ by
      obtain ⟨τ, f, hf, hτ, heq⟩ := cycleFactor_restricted_word_eq σ c.2
      rw [heq, maxIncUnion_map_of_strictMono hf]
      exact maxIncUnion_one_le_of_indiscrete
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.two_le_card_support hτ
    have hfix : ∀ x : ↥σ.supportᶜ,
        List.maxIncUnion 1 (({e.symm x.1} : Finset _).sort (· ≤ ·) |>.map
          (fun i ↦ (List.ofFn σ)[i])) ≤ 1 := fun x ↦ by
      rw [maxIncUnion_le_iff]
      intro U _
      exact (Finset.card_le_univ U).trans_eq (by simp)
    have hcard_fix : (∑ _ : ↥σ.supportᶜ, (1 : ℕ)) = α.parts.count 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe,
        Finset.card_compl, Fintype.card_fin, ← mem_conjClass_iff.mp hσ,
        Equiv.Perm.count_one_fullCycleType, Fintype.card_fin]
    calc List.maxIncUnion 1 (List.ofFn σ)
      _ ≤ (∑ c : σ.cycleFactorsFinset,
            List.maxIncUnion 1 (((A_c c).sort (· ≤ ·)).map (fun i ↦ (List.ofFn σ)[i]))) +
            ∑ x : ↥σ.supportᶜ,
              List.maxIncUnion 1 (({e.symm x.1} : Finset _).sort (· ≤ ·) |>.map
                (fun i ↦ (List.ofFn σ)[i])) := hle
      _ ≤ (∑ c : σ.cycleFactorsFinset, (c.1.support.card - 1)) + ∑ _ : ↥σ.supportᶜ, 1 :=
            add_le_add (Finset.sum_le_sum fun c _ ↦ hcyc c) (Finset.sum_le_sum fun x _ ↦ hfix x)
      _ = n - α.parts.card + α.parts.count 1 := by
            rw [sum_cycleFactorsFinset_card_sub_one σ hσ, hcard_fix]

/-- Theorem 2.2 (`\label{thm:box}`, `main.tex:424-470`): for every cycle type $\alpha \vdash n$,
every attainable Robinson--Schensted shape belongs to the bounding box $\mathcal{B}_\alpha$. -/
theorem attainableShapes_subset_boundingBox {n : ℕ} (α : n.Partition) :
    attainableShapes α ⊆ boundingBox α := by
  rintro lam hlam
  obtain ⟨σ, hσ, rfl⟩ := mem_attainableShapes_iff.mp hlam
  exact rskShape_mem_boundingBox (mem_conjClass_iff.mpr hσ)

end Papers.arxiv_2412_18058
