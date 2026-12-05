module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Neubauer, Harmony Vargas, "A note
   on Diagonal sequences of integer partitions", arXiv:2412.06856 (v1),
   https://arxiv.org/abs/2412.06856. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06856.GreedyStratum
public import Papers.arxiv_2412_06856.Cardinality
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Dominance Optimality of Stratified Greedy Partitions in $[d]_k^*$ and $[d]_k$

This module completes the formalization of Section 3 of Michael Neubauer and Harmony Vargas,
*A note on Diagonal sequences of integer partitions* (`arXiv:2412.06856v1`), proving that the
recursive greedy partition $\overline{\gamma} \in [d]_k^*$ (`greedyUpperWithMaxPart`) is the
unique global maximum of $[d]_k^*$ under dominance order and its conjugate
$\underline{\alpha}(k) = \overline{\gamma}^* \in [d]_k$ (`stratumMinOfLength`) is the unique
global minimum of $[d]_k$ under dominance order, with standard axioms on `Nat.Partition.Dominates`
from `TauCeti`.

## Main declarations

* `Papers.arxiv_2412_06856.greedyUpperWithMaxPart_lex_ge`,
  `Papers.arxiv_2412_06856.eq_greedyUpperWithMaxPart_of_dominates`: lexicographic maximality of
  $\overline{\gamma}$ in $[d]_k^*$.
* `Papers.arxiv_2412_06856.stratumMinOfLength`,
  `Papers.arxiv_2412_06856.stratumMinOfLength_def`,
  `Papers.arxiv_2412_06856.stratumMinOfLength_eq_conjugate_greedyUpperWithMaxPart`,
  `Papers.arxiv_2412_06856.greedyUpperWithMaxPart_eq_conjugate_stratumMinOfLength`,
  `Papers.arxiv_2412_06856.stratumMinOfLength_mem`,
  `Papers.arxiv_2412_06856.stratumMinOfLength_dominates`,
  `Papers.arxiv_2412_06856.eq_stratumMinOfLength_of_dominated`,
  `Papers.arxiv_2412_06856.eq_stratumMinOfLength_of_forall_dominated`: the conjugate partition
  $\underline{\alpha}(k) = \overline{\gamma}^* \in [d]_k$ and proof that it is the unique global
  minimum of $[d]_k$ under dominance order.
* `Papers.arxiv_2412_06856.greedyUpperWithMaxPart_dominates`,
  `Papers.arxiv_2412_06856.eq_greedyUpperWithMaxPart_of_forall_dominates`: proof that
  $\overline{\gamma}$ is the unique global maximum of $[d]_k^*$ under dominance order.

## Source correspondence

* `main.tex`, Section 3 (lines 405–408):
  `greedyUpperWithMaxPart_lex_ge`, `stratumMinOfLength`, `stratumMinOfLength_mem`,
  `stratumMinOfLength_dominates`, `eq_stratumMinOfLength_of_forall_dominated`,
  `greedyUpperWithMaxPart_dominates`, and `eq_greedyUpperWithMaxPart_of_forall_dominates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

private def peelRowOfMaxPart {n k : ℕ} (α : n.Partition) (hk : partAt α 1 = k) :
    (n - k).Partition :=
  (peelFirstColOfLength α.conjugate (by rw [card_parts_conjugate, hk])).conjugate

private theorem diagList_peelRowOfMaxPart {n k : ℕ} (α : n.Partition) (hk : partAt α 1 = k) :
    diagList (peelRowOfMaxPart α hk) = peelFirstColDiag k (diagList α) := by
  dsimp only [peelRowOfMaxPart]
  rw [diagList_conjugate, diagList_peelFirstColOfLength, diagList_conjugate]

private theorem partAt_peelRowOfMaxPart {n k : ℕ} (α : n.Partition) (hk : partAt α 1 = k)
    {i : ℕ} (hi : 1 ≤ i) :
    partAt (peelRowOfMaxPart α hk) i = partAt α (i + 1) := by
  dsimp only [peelRowOfMaxPart]
  have hp := partAt_conjugate_peelFirstColOfLength α.conjugate
    (by rw [card_parts_conjugate, hk]) hi
  rw [α.conjugate_conjugate] at hp
  exact hp

private theorem partAt_peelRowOfMaxPart_le {n k : ℕ} (α : n.Partition) (hk : partAt α 1 = k) :
    partAt (peelRowOfMaxPart α hk) 1 ≤ k := by
  rw [partAt_peelRowOfMaxPart α hk le_rfl, ← hk]
  exact partAt_anti α le_rfl (by omega)

private theorem prependFirstRow_peelRowOfMaxPart {n k : ℕ} (hkn : k ≤ n) (α : n.Partition)
    (hk : partAt α 1 = k) :
    prependFirstRow k hkn (peelRowOfMaxPart α hk) (partAt_peelRowOfMaxPart_le α hk) = α := by
  apply partAt_ext; intro i hi
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [partAt_prependFirstRow_one, hk]
  · rw [show i = (i - 1) + 1 by omega, partAt_prependFirstRow_succ _ _ _ _ (by omega),
      partAt_peelRowOfMaxPart α hk (by omega), Nat.sub_add_cancel (show 1 ≤ i by omega)]

private theorem partAt_ofSums_zero {m : ℕ} (hm : m = 0) (i : ℕ) :
    partAt (Nat.Partition.ofSums m 0 (by simp [hm])) i = 0 := by
  apply partAt_eq_zero_iff.mpr
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Or.inl rfl
  · right; have hcard : (Nat.Partition.ofSums m 0 (by simp [hm])).parts.card = 0 := rfl; omega

private theorem sum_Icc_succ_right_gm {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]

private theorem eq_prependFirstRow_zero_of_partAt_one_eq {n k : ℕ} (hkn : k ≤ n)
    (hnk : ¬ 0 < n - k) (α : n.Partition) (hkα : partAt α 1 = k) :
    prependFirstRow k hkn (Nat.Partition.ofSums (n - k) 0 (by simp; omega))
      (by rw [partAt_ofSums_zero (by omega)]; exact Nat.zero_le k) = α := by
  apply partAt_ext; intro i hi
  rcases eq_or_lt_of_le hi with rfl | hgt
  · rw [partAt_prependFirstRow_one, hkα]
  · rw [show i = (i - 1) + 1 by omega, partAt_prependFirstRow_succ _ _ _ _ (by omega),
      partAt_ofSums_zero (by omega)]
    symm; by_contra hne0
    have hcard : i ≤ α.parts.card := by
      have := (partAt_pos_iff.mp (Nat.pos_of_ne_zero hne0)).2; omega
    have hp2_pos := (partAt_pos_iff (α := α) (i := 2)).mpr ⟨by omega, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (s := Finset.Icc 1 2)
      (t := Finset.Icc 1 α.parts.card) (f := partAt α)
      (Finset.Icc_subset_Icc_right (by omega : 2 ≤ α.parts.card))
    rw [sum_Icc_partAt α α.parts.card le_rfl, sum_Icc_succ_right_gm (by omega),
      Finset.Icc_self, Finset.sum_singleton, hkα] at hle
    simp only [Nat.reduceAdd] at hle
    omega

private theorem pos_of_nonempty_diagClassWithMaxPart_of_sub_pos {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) (hnk : 0 < n - k) : 0 < k := by
  rcases hne with ⟨α, hα⟩
  have hk := (mem_diagClassWithMaxPart.mp hα).2
  by_contra hk0; have hk_eq : k = 0 := by omega
  rw [hk_eq, partAt_eq_zero_iff] at hk
  rcases hk with h0 | hcard0
  · exact absurd h0 (by omega)
  · have hparts0 : α.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := α.parts_sum; rw [hparts0, Multiset.sum_zero] at hsum; omega

/-! ### Lexicographic maximality of `greedyUpperWithMaxPart` in $[d]_k^*$ -/

/-- `greedyUpperWithMaxPart hne` is lexicographically strictly larger than every other partition
`γ ∈ diagClassWithMaxPart n d k`. -/
theorem greedyUpperWithMaxPart_lex_ge {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) {γ : n.Partition}
    (hγ : γ ∈ diagClassWithMaxPart n d k)
    (hne_eq : γ ≠ greedyUpperWithMaxPart hne) :
    ∃ i ≥ 1,
      (∀ j ∈ Finset.Icc 1 (i - 1), partAt (greedyUpperWithMaxPart hne) j = partAt γ j) ∧
      partAt γ i < partAt (greedyUpperWithMaxPart hne) i := by
  induction n using Nat.strong_induction_on generalizing k d with
  | ind n ih =>
    by_cases hnk : 0 < n - k
    · rcases mem_diagClassWithMaxPart.mp hγ with ⟨hdγ, hkγ⟩
      have hkn : k ≤ n := le_n_of_nonempty_diagClassWithMaxPart hne
      have hk_pos : 0 < k := pos_of_nonempty_diagClassWithMaxPart_of_sub_pos hne hnk
      let β := peelRowOfMaxPart γ hkγ
      have hdβ : diagList β = peelFirstColDiag k d := by
        rw [← hdγ]; exact diagList_peelRowOfMaxPart γ hkγ
      let m₂ := partAt β 1
      let k₂ := greedyNextMaxPart k (peelFirstColDiag k d)
        (greedyNextCandidates_nonempty hne hnk)
      have hm₂_mem : m₂ ∈ allowedFirstPartsOfDiag (peelFirstColDiag k d) := by
        rw [← hdβ, allowedFirstPartsOfDiag_diagList]
        exact partAt_one_mem_allowedFirstParts (diagList_eq_diagFromBlocks β)
      have hm₂_le : m₂ ≤ k₂ := by
        dsimp only [k₂]; rw [greedyNextMaxPart_def]
        exact Finset.le_max' _ m₂ (by
          rw [greedyNextCandidates_def]
          exact Finset.mem_filter.mpr ⟨hm₂_mem, partAt_peelRowOfMaxPart_le γ hkγ⟩)
      rcases eq_or_lt_of_le hm₂_le with heq | hlt
      · have hβ_mem : β ∈ diagClassWithMaxPart (n - k) (peelFirstColDiag k d) k₂ :=
          mem_diagClassWithMaxPart.mpr ⟨hdβ, heq⟩
        have hβ_ne : β ≠ greedyUpperWithMaxPart (greedyNext_nonempty hne hnk) := by
          intro hβ_eq
          apply hne_eq
          calc γ = prependFirstRow k hkn β (partAt_peelRowOfMaxPart_le γ hkγ) :=
                (prependFirstRow_peelRowOfMaxPart hkn γ hkγ).symm
            _ = prependFirstRow k hkn (greedyUpperWithMaxPart (greedyNext_nonempty hne hnk))
                  (by
                    rw [partAt_greedyUpperWithMaxPart_one]
                    exact greedyNextMaxPart_le k _ _) := by
                congr 1
            _ = greedyUpperWithMaxPart hne := (greedyUpperWithMaxPart_eq_succ hne hnk).symm
        rcases ih (n - k) (by omega) (greedyNext_nonempty hne hnk) hβ_mem hβ_ne with
          ⟨i₀, hi₀, heq_prev, hlt_i₀⟩
        refine ⟨i₀ + 1, by omega, ?_, ?_⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rcases eq_or_lt_of_le hj.1 with rfl | hj2
          · rw [partAt_greedyUpperWithMaxPart_one, hkγ]
          · rw [greedyUpperWithMaxPart_eq_succ hne hnk,
              show j = (j - 1) + 1 by omega, partAt_prependFirstRow_succ _ _ _ _ (by omega),
              heq_prev (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
            exact partAt_peelRowOfMaxPart γ hkγ (by omega)
        · rw [greedyUpperWithMaxPart_eq_succ hne hnk,
            partAt_prependFirstRow_succ _ _ _ _ hi₀]
          have hβ_i₀ : partAt β i₀ = partAt γ (i₀ + 1) :=
            partAt_peelRowOfMaxPart γ hkγ hi₀
          omega
      · refine ⟨2, by omega, ?_, ?_⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hj1 : j = 1 := by omega
          rw [hj1, partAt_greedyUpperWithMaxPart_one, hkγ]
        · rw [greedyUpperWithMaxPart_eq_succ hne hnk,
            partAt_prependFirstRow_succ _ _ _ _ le_rfl, partAt_greedyUpperWithMaxPart_one]
          have hβ1 : partAt β 1 = partAt γ 2 := partAt_peelRowOfMaxPart γ hkγ le_rfl
          dsimp only [m₂] at hlt
          omega
    · exfalso
      apply hne_eq
      rw [greedyUpperWithMaxPart_eq_zero hne hnk,
        eq_prependFirstRow_zero_of_partAt_one_eq _ hnk γ (mem_diagClassWithMaxPart.mp hγ).2]

/-- `greedyUpperWithMaxPart hne` is dominance-maximal in `diagClassWithMaxPart n d k`: no partition
in `[d]_k^*` strictly dominates it. -/
theorem eq_greedyUpperWithMaxPart_of_dominates {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) {γ : n.Partition}
    (hγ : γ ∈ diagClassWithMaxPart n d k)
    (hdom : γ.Dominates (greedyUpperWithMaxPart hne)) :
    γ = greedyUpperWithMaxPart hne := by
  by_contra hne_eq
  rcases greedyUpperWithMaxPart_lex_ge hne hγ hne_eq with ⟨i, hi, heq_prev, hlt⟩
  have hsum := (dominates_iff_forall_sum_Icc_partAt.mp hdom) i
  have hsplit : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : i ∉ Finset.Icc 1 (i - 1) := by simp only [Finset.mem_Icc]; omega
  have heq_sum : ∑ x ∈ Finset.Icc 1 (i - 1), partAt (greedyUpperWithMaxPart hne) x =
      ∑ x ∈ Finset.Icc 1 (i - 1), partAt γ x :=
    Finset.sum_congr rfl heq_prev
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, heq_sum] at hsum
  omega

/-! ### Conjugate stratified minimal partition
$\underline{\alpha}(k) = \overline{\gamma}^* \in [d]_k$ -/

/-- The stratified minimal partition $\underline{\alpha}(k) = \overline{\gamma}^* \in [d]_k$ on the
length stratum, defined as the conjugate of `greedyUpperWithMaxPart`. -/
def stratumMinOfLength {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    n.Partition :=
  (greedyUpperWithMaxPart (nonempty_diagClassOfLength_iff_withMaxPart.mp hne)).conjugate

/-- Unfolding lemma for `stratumMinOfLength`. -/
theorem stratumMinOfLength_def {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    stratumMinOfLength hne =
      (greedyUpperWithMaxPart (nonempty_diagClassOfLength_iff_withMaxPart.mp hne)).conjugate := by
  rfl

/-- Exact duality between $\underline{\alpha}(k) \in [d]_k$ and $\overline{\gamma} \in [d]_k^*$:
`stratumMinOfLength` is the conjugate of `greedyUpperWithMaxPart`. -/
theorem stratumMinOfLength_eq_conjugate_greedyUpperWithMaxPart {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) :
    stratumMinOfLength (nonempty_diagClassOfLength_iff_withMaxPart.mpr hne) =
      (greedyUpperWithMaxPart hne).conjugate := by
  rfl

/-- Exact duality between $\overline{\gamma} \in [d]_k^*$ and $\underline{\alpha}(k) \in [d]_k$:
`greedyUpperWithMaxPart` is the conjugate of `stratumMinOfLength`. -/
theorem greedyUpperWithMaxPart_eq_conjugate_stratumMinOfLength {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    greedyUpperWithMaxPart (nonempty_diagClassOfLength_iff_withMaxPart.mp hne) =
      (stratumMinOfLength hne).conjugate := by
  rw [stratumMinOfLength_def]
  exact (Nat.Partition.conjugate_conjugate _).symm

/-- `stratumMinOfLength hne` belongs to the length stratum `diagClassOfLength n d k`. -/
theorem stratumMinOfLength_mem {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    stratumMinOfLength hne ∈ diagClassOfLength n d k := by
  rcases mem_diagClassWithMaxPart.mp
      (greedyUpperWithMaxPart_mem (nonempty_diagClassOfLength_iff_withMaxPart.mp hne)) with
    ⟨hd, hk⟩
  rw [stratumMinOfLength_def, mem_diagClassOfLength]
  exact ⟨by rw [diagList_conjugate, hd], by rw [card_parts_conjugate, hk]⟩

/-- `stratumMinOfLength hne` is dominance-minimal in `diagClassOfLength n d k`: no partition
in `[d]_k` is strictly dominated by it. -/
theorem eq_stratumMinOfLength_of_dominated {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {α : n.Partition}
    (hα : α ∈ diagClassOfLength n d k)
    (hdom : (stratumMinOfLength hne).Dominates α) :
    α = stratumMinOfLength hne := by
  rw [stratumMinOfLength_def, ← Nat.Partition.conjugate_dominates_conjugate_iff,
    Nat.Partition.conjugate_conjugate] at hdom
  rcases mem_diagClassOfLength.mp hα with ⟨hd, hk⟩
  have hα_conj : α.conjugate ∈ diagClassWithMaxPart n d k :=
    mem_diagClassWithMaxPart.mpr ⟨by rw [diagList_conjugate, hd], by rw [partAt_conjugate_one, hk]⟩
  have heq := eq_greedyUpperWithMaxPart_of_dominates
    (nonempty_diagClassOfLength_iff_withMaxPart.mp hne) hα_conj hdom
  rw [stratumMinOfLength_def, ← heq, α.conjugate_conjugate]

/-! ### Global dominance optimality of `stratumMinOfLength` and `greedyUpperWithMaxPart` -/

private theorem card_filter_Icc_diagStepSeq_eq {n k : ℕ} {α : n.Partition}
    (hα : α.parts.card = k) {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 k).filter fun i ↦ m ≤ diagStepSeq α i).card = diagSeq α m + (k - m) := by
  rcases le_or_gt m k with hmk | hkm
  · have hsplit : Finset.Icc 1 k = Finset.Icc 1 m ∪ Finset.Icc (m + 1) k := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) k) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_Icc] at hi1 hi2; omega
    have hfilt2 : (Finset.Icc (m + 1) k).filter (fun i ↦ m ≤ diagStepSeq α i) =
        Finset.Icc (m + 1) k := by
      rw [Finset.filter_eq_self]; intro i hi; rw [Finset.mem_Icc] at hi
      have hge := diagStepSeq_ge_self α (i := i) (by omega) (by omega); omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← diagSeq_eq_card_Icc_diagStepSeq, hfilt2, Nat.card_Icc]
    omega
  · have hsub : ((Finset.Icc 1 m).filter fun i ↦ m ≤ diagStepSeq α i) =
        ((Finset.Icc 1 k).filter fun i ↦ m ≤ diagStepSeq α i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hi1, him⟩, hle⟩ ↦ ⟨⟨hi1, ?_⟩, hle⟩,
        fun ⟨⟨hi1, hik⟩, hle⟩ ↦ ⟨⟨hi1, by omega⟩, hle⟩⟩
      by_contra hik
      have hp0 : partAt α i = 0 := partAt_eq_zero_iff.mpr (Or.inr (by omega))
      rw [diagStepSeq_def, hp0] at hle; omega
    rw [diagSeq_eq_card_Icc_diagStepSeq, hsub, show k - m = 0 by omega, add_zero]

private theorem count_diagStepList_of_card_eq {n k : ℕ} {α : n.Partition}
    (hα : α.parts.card = k) (r : ℕ) :
    (diagStepList α).count r =
      if r = 0 then 0
      else ((Finset.Icc 1 k).filter fun i ↦ r ≤ diagStepSeq α i).card -
        ((Finset.Icc 1 k).filter fun i ↦ r + 1 ≤ diagStepSeq α i).card := by
  have hcount_filter :
      (diagStepList α).count r = ((Finset.Icc 1 k).filter fun i ↦ diagStepSeq α i = r).card := by
    rw [diagStepList_def, hα]
    have haux : ∀ m : ℕ,
        ((List.range m).map fun j ↦ diagStepSeq α (j + 1)).count r =
          ((Finset.Icc 1 m).filter fun i ↦ diagStepSeq α i = r).card := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
          List.count_singleton, ih, hIcc, Finset.filter_insert]
        by_cases h : diagStepSeq α (m + 1) = r <;> simp [h, Finset.mem_Icc]
    exact haux k
  rw [hcount_filter]
  split_ifs with hr0
  · subst hr0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hreq; rw [Finset.mem_Icc] at hi
    have hge := diagStepSeq_ge_self α (i := i) hi.1 (by omega); omega
  · have hsub :
        ((Finset.Icc 1 k).filter fun i ↦ r + 1 ≤ diagStepSeq α i) ⊆
          ((Finset.Icc 1 k).filter fun i ↦ r ≤ diagStepSeq α i) := fun i hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    have hsdiff :
        ((Finset.Icc 1 k).filter fun i ↦ r ≤ diagStepSeq α i) \
          ((Finset.Icc 1 k).filter fun i ↦ r + 1 ≤ diagStepSeq α i) =
          ((Finset.Icc 1 k).filter fun i ↦ diagStepSeq α i = r) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter]; constructor
      · rintro ⟨⟨hi1, hle⟩, hnot⟩
        have hlt : ¬ r + 1 ≤ diagStepSeq α i := fun h ↦ hnot ⟨hi1, h⟩
        exact ⟨hi1, by omega⟩
      · rintro ⟨hi1, heq⟩; refine ⟨⟨hi1, by omega⟩, fun ⟨_, hge⟩ ↦ by omega⟩
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub]

private theorem coe_diagStepList_eq_of_mem_diagClassOfLength {n k : ℕ} {d : List ℕ}
    {α β : n.Partition} (hα : α ∈ diagClassOfLength n d k) (hβ : β ∈ diagClassOfLength n d k) :
    (diagStepList α : Multiset ℕ) = (diagStepList β : Multiset ℕ) := by
  rcases mem_diagClassOfLength.mp hα with ⟨hdα, hkα⟩
  rcases mem_diagClassOfLength.mp hβ with ⟨hdβ, hkβ⟩
  have hdiag : diagSeq α = diagSeq β := diagList_eq_iff.mp (hdα.trans hdβ.symm)
  apply Multiset.ext.mpr; intro r
  rw [Multiset.coe_count, Multiset.coe_count,
    count_diagStepList_of_card_eq hkα r, count_diagStepList_of_card_eq hkβ r]
  split_ifs with hr0
  · rfl
  · rw [card_filter_Icc_diagStepSeq_eq hkα (by omega),
      card_filter_Icc_diagStepSeq_eq hkα (by omega),
      card_filter_Icc_diagStepSeq_eq hkβ (by omega),
      card_filter_Icc_diagStepSeq_eq hkβ (by omega), hdiag]

private theorem isVnArrangementNat_diagStepList {n : ℕ} (α : n.Partition) :
    IsVnArrangementNat (diagStepList α : Multiset ℕ) (diagStepList α) := by
  refine (isVnArrangementNat_def _ _).mpr ⟨rfl, fun i hi ↦ ?_⟩
  have hlen := length_diagStepList α
  simp only [diagStepList_def, List.getElem_map, List.getElem_range]
  have hstep := diagStepSeq_step_le_one α (i := i + 1) (by omega)
  omega

private theorem dominates_of_diagStepList_take_sum_le {n k : ℕ} {α β : n.Partition}
    (hα : α.parts.card = k) (hβ : β.parts.card = k)
    (hsum : ∀ m ≤ k, ((diagStepList β).take m).sum ≤ ((diagStepList α).take m).sum) :
    α.Dominates β := by
  have htake_eq : ∀ (γ : n.Partition), γ.parts.card = k → ∀ m ≤ k,
      ((diagStepList γ).take m).sum + m =
        (∑ i ∈ Finset.Icc 1 m, partAt γ i) + ∑ i ∈ Finset.Icc 1 m, i := by
    intro γ hγ m hmk
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : m < (diagStepList γ).length := by rw [length_diagStepList]; omega
      have hget : (diagStepList γ)[m]'hlt = partAt γ (m + 1) + (m + 1) - 1 := by
        simp only [diagStepList_def, List.getElem_map, List.getElem_range, diagStepSeq_def]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.sum_append,
        List.sum_singleton, hget, sum_Icc_succ_right_gm (by omega),
        sum_Icc_succ_right_gm (by omega)]
      have hpos : 0 < partAt γ (m + 1) := partAt_pos_iff.mpr ⟨by omega, by omega⟩
      have ih' := ih (by omega)
      omega
  rw [dominates_iff_forall_Icc_min_parts]
  intro m hm; rw [Finset.mem_Icc, hα, hβ, min_self] at hm
  have h1 := htake_eq α hα m hm.2
  have h2 := htake_eq β hβ m hm.2
  have h3 := hsum m hm.2
  omega

private theorem exists_eq_of_step_le_one_up {v : List ℕ}
    (hstep : ∀ r (hr : r + 1 < v.length), v[r + 1] ≤ v[r] + 1)
    {a b t : ℕ} (hab : a ≤ b) (hb : b < v.length)
    (ha_le : v[a]'(by omega) ≤ t) (ht_le : t ≤ v[b]) :
    ∃ m, ∃ hm : a ≤ m ∧ m ≤ b, v[m]'(by omega) = t := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp at ha_le ht_le ⊢; omega⟩
  | succ d ih =>
    rcases le_or_gt t (v[a + d]'(by omega)) with hle | hgt
    · rcases ih (by omega) (by omega) ha_le hle with ⟨m, ⟨ham, hmd⟩, hvm⟩
      exact ⟨m, ⟨ham, by omega⟩, hvm⟩
    · have hs := hstep (a + d) (by omega)
      have heq_idx : v[a + d + 1]'(by omega) = v[a + (d + 1)]'hb := by congr 1
      exact ⟨a + d + 1, ⟨by omega, le_rfl⟩, by omega⟩

private theorem prefix_of_upward_no_cross {M : Multiset ℕ} {w : List ℕ}
    (hw : (w : Multiset ℕ) = M) {P : ℕ → Prop} [DecidablePred P]
    (hcross : ∀ (a b : ℕ) (hab : a < b) (hb : b < w.length),
      have ha : a < w.length := by omega
      ¬ P w[a] → P w[b] → False)
    (r : ℕ) :
    P (w.getD r 0) ∧ r < w.length ↔ r < (M.filter P).card := by
  let S := (List.range w.length).filter fun idx ↦ P (w.getD idx 0)
  have hS_len : S.length = (M.filter P).card := by
    rw [← hw, Multiset.filter_coe, Multiset.coe_card]
    have hgen : ∀ L : ℕ, L ≤ w.length →
        ((List.range L).filter fun idx ↦ P (w.getD idx 0)).length =
          ((w.take L).filter P).length := by
      intro L hL; induction L with
      | zero => simp
      | succ L ih =>
        have hL_lt : L < w.length := by omega
        rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
          List.take_add_one, List.getElem?_eq_getElem hL_lt, Option.toList_some,
          List.filter_append, List.length_append]
        congr 1
        simp only [List.filter_singleton, List.getD_eq_getElem w _ hL_lt]
        by_cases hP : P w[L] <;> simp [hP]
    simpa [S, List.take_length] using hgen w.length le_rfl
  have hS_nodup : S.Nodup := List.Nodup.filter _ List.nodup_range
  have hS_down : ∀ a b, a < b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, List.mem_filter, List.mem_range, decide_eq_true_eq] at hb ⊢
    have ha_lt : a < w.length := by omega
    refine ⟨ha_lt, ?_⟩
    by_contra hna
    rw [List.getD_eq_getElem w _ ha_lt] at hna
    rw [List.getD_eq_getElem w _ hb.1] at hb
    exact hcross a b hab hb.1 hna hb.2
  have hS_sub : S.toFinset ⊆ Finset.range (M.filter P).card := by
    intro b hb
    rw [List.mem_toFinset] at hb
    rw [Finset.mem_range]
    by_contra hge
    have hsub_range : Finset.range (b + 1) ⊆ S.toFinset := by
      intro a ha; rw [Finset.mem_range] at ha; rw [List.mem_toFinset]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha) with rfl | hlt
      · exact hb
      · exact hS_down a b hlt hb
    have hcard_le := Finset.card_le_card hsub_range
    rw [Finset.card_range, List.toFinset_card_of_nodup hS_nodup, hS_len] at hcard_le
    omega
  have hS_eq : S.toFinset = Finset.range (M.filter P).card :=
    Finset.eq_of_subset_of_card_le hS_sub (by
      rw [Finset.card_range, List.toFinset_card_of_nodup hS_nodup, hS_len])
  have hmem : r ∈ S.toFinset ↔ r ∈ Finset.range (M.filter P).card := by rw [hS_eq]
  simp only [S, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_range] at hmem
  tauto

private theorem multiset_slice_eq_filter {M : Multiset ℕ} {w : List ℕ}
    (hw : (w : Multiset ℕ) = M) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∀ r, P (w.getD r 0) ∧ r < w.length ↔ r < (M.filter P).card)
    (hQ : ∀ r, Q (w.getD r 0) ∧ r < w.length ↔ r < (M.filter Q).card)
    (hPQ : ∀ z, P z → Q z) :
    (((w.drop (M.filter P).card).take ((M.filter Q).card - (M.filter P).card)) : Multiset ℕ) =
      M.filter fun z ↦ Q z ∧ ¬ P z := by
  let A := (M.filter P).card
  let B := (M.filter Q).card
  have hPQ_le : M.filter P ≤ M.filter Q :=
    Multiset.le_iff_count.mpr fun z ↦ by
      simp only [Multiset.count_filter]; split_ifs <;> simp_all
  have hAB : A ≤ B := Multiset.card_le_card hPQ_le
  have hB_le : B ≤ w.length := by
    calc B ≤ M.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ = w.length := by rw [← hw, Multiset.coe_card]
  have hsplit : ((w.take B : List ℕ) : Multiset ℕ) =
      ((w.take A : List ℕ) : Multiset ℕ) +
        (((w.drop A).take (B - A) : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, ← List.take_append_drop A (w.take B), List.take_take, min_eq_left hAB,
      List.drop_take]
  have htake_filter : ∀ (R : ℕ → Prop) [DecidablePred R],
      (∀ r, R (w.getD r 0) ∧ r < w.length ↔ r < (M.filter R).card) →
      ((w.take (M.filter R).card : List ℕ) : Multiset ℕ) = M.filter R := by
    intro R _ hR
    have hC_le : (M.filter R).card ≤ w.length := by
      calc (M.filter R).card ≤ M.card := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = w.length := by rw [← hw, Multiset.coe_card]
    have haux : ∀ L : ℕ, L ≤ (M.filter R).card →
        ((w.take L : List ℕ) : Multiset ℕ) = ((w.take L).filter R : List ℕ) := by
      intro L hL; induction L with
      | zero => simp
      | succ L ih =>
        have hL_lt : L < w.length := by omega
        have hRL : R (w.getD L 0) := ((hR L).mpr (by omega)).1
        rw [List.getD_eq_getElem w _ hL_lt] at hRL
        rw [List.take_add_one, List.getElem?_eq_getElem hL_lt, Option.toList_some,
          List.filter_append, List.filter_singleton, decide_eq_true hRL,
          ← Multiset.coe_add, ← Multiset.coe_add, ih (by omega)]
        rfl
    have hdrop_false : ((w.drop (M.filter R).card).filter R : List ℕ) = [] := by
      rw [List.filter_eq_nil_iff]; intro z hz
      rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
      rw [List.length_drop] at hj; rw [List.getElem_drop, decide_eq_true_eq]
      intro hRz
      have hidx_lt : (M.filter R).card + j < w.length := by omega
      have hge := (hR ((M.filter R).card + j)).mp
        ⟨by rwa [List.getD_eq_getElem w _ hidx_lt], hidx_lt⟩
      omega
    have hfull : M.filter R = ((w.filter R : List ℕ) : Multiset ℕ) :=
      (congrArg (Multiset.filter R) hw.symm).trans (Multiset.filter_coe R w)
    rw [haux (M.filter R).card le_rfl]; conv_rhs => rw [hfull]
    congr 1
    conv_rhs => rw [← List.take_append_drop (M.filter R).card w]
    rw [List.filter_append, hdrop_false, List.append_nil]
  have h1 := htake_filter P hP
  have h2 := htake_filter Q hQ
  have hM_split : M.filter Q = M.filter P + M.filter (fun z ↦ Q z ∧ ¬ P z) := by
    apply Multiset.ext.mpr; intro z
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    by_cases hPz : P z <;> by_cases hQz : Q z <;>
      simp only [hPz, hQz, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        ↓reduceIte, add_zero, zero_add]
    exact absurd (hPQ z hPz) hQz
  rw [h2, h1, hM_split] at hsplit
  exact add_left_cancel hsplit.symm

private theorem sum_le_of_multiset_prefix_split {P R Q : Multiset ℕ}
    (hsplit : ∀ x ∈ P, ∀ y ∈ R, x ≤ y) (hQ : Q ≤ P + R) (hcard : P.card = Q.card) :
    P.sum ≤ Q.sum := by
  classical
  let S := Q ∩ P
  have hSP : S ≤ P := Multiset.inter_le_right
  have hSQ : S ≤ Q := Multiset.inter_le_left
  let P' := P - S
  let Q' := Q - S
  have hP_eq : S + P' = P := add_tsub_cancel_of_le hSP
  have hQ_eq : S + Q' = Q := add_tsub_cancel_of_le hSQ
  have hQ'_le_R : Q' ≤ R := by
    rw [Multiset.le_iff_count] at hQ ⊢; intro a
    have hcQ := hQ a
    have hcS : S.count a = min (Q.count a) (P.count a) := Multiset.count_inter a Q P
    have hc1 : Q.count a = S.count a + Q'.count a := by
      simpa using congrArg (Multiset.count a) hQ_eq.symm
    have hc2 : P.count a = S.count a + P'.count a := by
      simpa using congrArg (Multiset.count a) hP_eq.symm
    rw [Multiset.count_add] at hcQ
    omega
  have hcard' : P'.card = Q'.card := by
    have h1 : P.card = S.card + P'.card := by simpa using congrArg Multiset.card hP_eq.symm
    have h2 : Q.card = S.card + Q'.card := by simpa using congrArg Multiset.card hQ_eq.symm
    omega
  have hbound : ∀ (A B : Multiset ℕ), A.card = B.card → (∀ x ∈ A, ∀ y ∈ B, x ≤ y) →
      A.sum ≤ B.sum := by
    intro A; induction A using Multiset.induction_on with
    | empty => intro B hB _; simp at hB; simp [Multiset.card_eq_zero.mp hB.symm]
    | cons a A ih =>
      intro B hB hle
      have hB_ne : B ≠ 0 := by intro h0; subst h0; simp at hB
      rcases Multiset.exists_mem_of_ne_zero hB_ne with ⟨b, hb⟩
      obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hb
      simp only [Multiset.card_cons, Nat.add_right_cancel_iff] at hB
      simp only [Multiset.sum_cons]
      have hab : a ≤ b := hle a (Multiset.mem_cons_self a A) b (Multiset.mem_cons_self b B')
      have ih' := ih B' hB fun x hx y hy ↦
        hle x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy)
      omega
  have hsum' := hbound P' Q' hcard' fun x hx y hy ↦
    hsplit x (hP_eq ▸ Multiset.mem_add.mpr (Or.inr hx)) y (Multiset.mem_of_le hQ'_le_R hy)
  rw [← hP_eq, ← hQ_eq, Multiset.sum_add, Multiset.sum_add]
  omega

private theorem take_sum_le_of_isVnArrangementNat {M : Multiset ℕ} {u v : List ℕ}
    (hu : IsVnArrangementNat M u) (hv : IsVnArrangementNat M v)
    (hblock : ∀ (i j : ℕ) (hij : i < j) (hj : j < u.length),
      have hi : i < u.length := by omega
      u[j] < u[i] → u[j] + 1 < u[i]) (m : ℕ) :
    (u.take m).sum ≤ (v.take m).sum := by
  classical
  have hu' := (isVnArrangementNat_def M u).mp hu
  have hv' := (isVnArrangementNat_def M v).mp hv
  have hlen_eq : u.length = v.length := hu.length_eq.trans hv.length_eq.symm
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · rcases le_or_gt u.length m with hm_ge | hm_lt
    · rw [List.take_of_length_le hm_ge, List.take_of_length_le (hlen_eq ▸ hm_ge)]
      have h1 : (u : Multiset ℕ).sum = M.sum := congrArg Multiset.sum hu'.1
      have h2 : (v : Multiset ℕ).sum = M.sum := congrArg Multiset.sum hv'.1
      rw [Multiset.sum_coe] at h1 h2; omega
    · let x := u[m - 1]
      let P : ℕ → Prop := fun z ↦ ∃ t, x ≤ t ∧ t < z ∧ t ∉ M
      let Q : ℕ → Prop := fun z ↦ ∀ t, z ≤ t → t < x → t ∈ M
      have hPQ : ∀ z, P z → Q z := by
        rintro z ⟨t, hxt, htz, _⟩ t' hzt' ht'x; omega
      have hPQ_le : M.filter P ≤ M.filter Q :=
        Multiset.le_iff_count.mpr fun z ↦ by
          simp only [Multiset.count_filter]; split_ifs <;> simp_all
      have hno_cross : ∀ (w : List ℕ) (hw : IsVnArrangementNat M w)
          (R : ℕ → Prop)
          (hR_gap : ∀ a b, ¬ R a → R b → ∃ t, a ≤ t ∧ t < b ∧ t ∉ M),
          ∀ (a b : ℕ) (hab : a < b) (hb : b < w.length),
            have ha : a < w.length := by omega
            ¬ R w[a] → R w[b] → False := by
        intro w hw R hR_gap a b hab hb ha hna hRb
        have hw' := (isVnArrangementNat_def M w).mp hw
        rcases hR_gap w[a] w[b] hna hRb with ⟨t, hat, htb, htM⟩
        rcases exists_eq_of_step_le_one_up hw'.2 (le_of_lt hab) hb hat (le_of_lt htb) with
          ⟨r, ⟨_, hrb⟩, hwr⟩
        have hmem : t ∈ M := by
          rw [← hw'.1, ← hwr]; exact Multiset.mem_coe.mpr (List.getElem_mem (by omega))
        exact htM hmem
      have hP_w : ∀ (w : List ℕ) (hw : IsVnArrangementNat M w) (r : ℕ),
          P (w.getD r 0) ∧ r < w.length ↔ r < (M.filter P).card := fun w hw r ↦
        prefix_of_upward_no_cross ((isVnArrangementNat_def M w).mp hw).1 (hno_cross w hw P
          (fun a b hna ⟨t, hxt, htb, htM⟩ ↦ ⟨t, by
            by_contra hlt; exact hna ⟨t, hxt, by omega, htM⟩, htb, htM⟩)) r
      have hQ_w : ∀ (w : List ℕ) (hw : IsVnArrangementNat M w) (r : ℕ),
          Q (w.getD r 0) ∧ r < w.length ↔ r < (M.filter Q).card := fun w hw r ↦
        prefix_of_upward_no_cross ((isVnArrangementNat_def M w).mp hw).1 (hno_cross w hw Q
          (fun a b hna hQb ↦ by
            by_contra hall; push Not at hall
            apply hna; intro t hat htx
            rcases lt_or_ge t b with htb | hbt
            · exact hall t hat htb
            · exact hQb t hbt htx)) r
      let A := (M.filter P).card
      let B := (M.filter Q).card
      have hAB : A ≤ B := Multiset.card_le_card hPQ_le
      have hx_Q : Q x := fun t htx1 htx2 ↦ by omega
      have hx_nP : ¬ P x := fun ⟨t, hxt, htx, _⟩ ↦ by omega
      have hm_bounds : A ≤ m - 1 ∧ m - 1 < B := by
        refine ⟨?_, ?_⟩
        · by_contra hlt
          have hP_m : P (u.getD (m - 1) 0) := ((hP_w u hu (m - 1)).mpr (by omega)).1
          rw [List.getD_eq_getElem u _ (by omega)] at hP_m
          exact hx_nP hP_m
        · apply (hQ_w u hu (m - 1)).mp
          rw [List.getD_eq_getElem u _ (by omega)]
          exact ⟨hx_Q, by omega⟩
      have hB_le : B ≤ u.length := by
        calc B ≤ M.card := Multiset.card_le_card (Multiset.filter_le _ _)
          _ = u.length := by rw [← hu'.1, Multiset.coe_card]
      have hslice_eq := multiset_slice_eq_filter hu'.1 (hP_w u hu) (hQ_w u hu) hPQ
      have hslice_eq_v := multiset_slice_eq_filter hv'.1 (hP_w v hv) (hQ_w v hv) hPQ
      have htakeA_eq : (u.take A).sum = (v.take A).sum := by
        have hA_le : A ≤ u.length := by omega
        have haux : ∀ (w : List ℕ) (hw : IsVnArrangementNat M w),
            ((w.take A : List ℕ) : Multiset ℕ) = M.filter P := by
          intro w hw
          have hw' := (isVnArrangementNat_def M w).mp hw
          have hAw : A ≤ w.length := by rw [hw.length_eq, ← hu.length_eq]; omega
          have hgen : ∀ L : ℕ, L ≤ A →
              ((w.take L : List ℕ) : Multiset ℕ) = ((w.take L).filter P : List ℕ) := by
            intro L hL; induction L with
            | zero => simp
            | succ L ih =>
              have hL_lt : L < w.length := by omega
              have hPL : P (w.getD L 0) := ((hP_w w hw L).mpr (by omega)).1
              rw [List.getD_eq_getElem w _ hL_lt] at hPL
              rw [List.take_add_one, List.getElem?_eq_getElem hL_lt, Option.toList_some,
                List.filter_append, List.filter_singleton, decide_eq_true hPL,
                ← Multiset.coe_add, ← Multiset.coe_add, ih (by omega)]
              rfl
          have hdrop_false : ((w.drop A).filter P : List ℕ) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
            rw [List.length_drop] at hj; rw [List.getElem_drop, decide_eq_true_eq]; intro hPz
            have hidx_lt : A + j < w.length := by omega
            have hge := (hP_w w hw (A + j)).mp
              ⟨by rwa [List.getD_eq_getElem w _ hidx_lt], hidx_lt⟩
            omega
          have hfull : M.filter P = ((w.filter P : List ℕ) : Multiset ℕ) :=
            (congrArg (Multiset.filter P) hw'.1.symm).trans (Multiset.filter_coe P w)
          have hlen_P : A = (w.filter P).length := by
            dsimp only [A]; rw [hfull, Multiset.coe_card]
          rw [hgen A le_rfl, hfull, hlen_P]; congr 1
          conv_rhs => rw [← List.take_append_drop A w]
          rw [List.filter_append, hdrop_false, List.append_nil, ← hlen_P]
        have hm1 : ((u.take A : List ℕ) : Multiset ℕ).sum = (M.filter P).sum :=
          congrArg Multiset.sum (haux u hu)
        have hm2 : ((v.take A : List ℕ) : Multiset ℕ).sum = (M.filter P).sum :=
          congrArg Multiset.sum (haux v hv)
        rw [Multiset.sum_coe] at hm1 hm2; omega
      have hu_mono : ∀ (i j : ℕ) (hAi : A ≤ i) (hij : i ≤ j) (hjB : j < B),
          u[i]'(by omega) ≤ u[j]'(by omega) := by
        intro i j hAi hij hjB
        obtain ⟨d, hd⟩ : ∃ d, u[i]'(by omega) - u[j]'(by omega) = d := ⟨_, rfl⟩
        induction d using Nat.strong_induction_on generalizing i j with
        | ind d ih =>
          rcases eq_or_lt_of_le hij with rfl | hlt_ij
          · exact le_rfl
          · by_contra hgt_u
            have hi_lt : i < u.length := by omega
            have hj_lt : j < u.length := by omega
            have hui_pos : 0 < u[i] := by omega
            have hui_mem : u[i] ∈ M.filter fun z ↦ Q z ∧ ¬ P z := by
              rw [← hslice_eq, Multiset.mem_coe]
              have hidx : i - A < ((u.drop A).take (B - A)).length := by
                rw [List.length_take, List.length_drop]; omega
              have hget : ((u.drop A).take (B - A))[i - A] = u[i] := by
                rw [List.getElem_take, List.getElem_drop]; congr 1; omega
              rw [← hget]; exact List.getElem_mem hidx
            have huj_mem : u[j] ∈ M.filter fun z ↦ Q z ∧ ¬ P z := by
              rw [← hslice_eq, Multiset.mem_coe]
              have hidx : j - A < ((u.drop A).take (B - A)).length := by
                rw [List.length_take, List.length_drop]; omega
              have hget : ((u.drop A).take (B - A))[j - A] = u[j] := by
                rw [List.getElem_take, List.getElem_drop]; congr 1; omega
              rw [← hget]; exact List.getElem_mem hidx
            rw [Multiset.mem_filter] at hui_mem huj_mem
            have hstep_mem : u[i] - 1 ∈ M := by
              rcases lt_or_ge (u[i] - 1) x with hlt_x | hge_x
              · exact huj_mem.2.1 (u[i] - 1) (by omega) hlt_x
              · by_contra hnotM
                exact hui_mem.2.2 ⟨u[i] - 1, by omega, by omega, hnotM⟩
            have hstep_u : u[i] - 1 ∈ (u : Multiset ℕ) := by rwa [hu'.1]
            rw [Multiset.mem_coe] at hstep_u
            rcases List.mem_iff_getElem.mp hstep_u with ⟨r, hr_len, hur⟩
            have hr_bounds : A ≤ r ∧ r < B := by
              have hQr : Q (u.getD r 0) := by
                rw [List.getD_eq_getElem u _ hr_len, hur]
                intro t htr htx
                exact huj_mem.2.1 t (by omega) htx
              have hnPr : ¬ P (u.getD r 0) := by
                rw [List.getD_eq_getElem u _ hr_len, hur]
                rintro ⟨t, hxt, htr, htM⟩
                exact hui_mem.2.2 ⟨t, hxt, by omega, htM⟩
              refine ⟨?_, ?_⟩
              · by_contra hlt_r
                exact hnPr ((hP_w u hu r).mpr (by omega)).1
              · exact (hQ_w u hu r).mp ⟨hQr, hr_len⟩
            rcases lt_trichotomy r j with hrj | heq_rj | hjr
            · rcases eq_or_lt_of_le (show u[j] ≤ u[r] by omega) with heq_jr | hlt_jr
              · exact absurd (hblock i j hlt_ij hj_lt (by omega)) (by omega)
              · exact absurd
                  (ih (u[r] - u[j]) (by omega) r j hr_bounds.1 (by omega) hjB rfl) (by omega)
            · subst heq_rj; exact absurd (hblock i r hlt_ij hj_lt (by omega)) (by omega)
            · exact absurd (hblock i r (by omega) hr_len (by omega)) (by omega)
      let s := m - A
      have hs_le : s ≤ B - A := by omega
      let P_list := (u.drop A).take s
      let R_list := (u.drop (A + s)).take (B - (A + s))
      let Q_list := (v.drop A).take s
      have hPR : (P_list : Multiset ℕ) + (R_list : Multiset ℕ) =
          M.filter fun z ↦ Q z ∧ ¬ P z := by
        rw [← hslice_eq, Multiset.coe_add]
        congr 1
        dsimp only [P_list, R_list]
        rw [← List.drop_drop, ← List.take_append_drop s ((u.drop A).take (B - A)),
          List.take_take, min_eq_left hs_le, List.drop_take]
        congr 2; omega
      have hPR_ord : ∀ a ∈ (P_list : Multiset ℕ), ∀ b ∈ (R_list : Multiset ℕ), a ≤ b := by
        intro a ha b hb
        rw [Multiset.mem_coe] at ha hb
        rcases List.mem_iff_getElem.mp ha with ⟨i₁, hi₁, rfl⟩
        rcases List.mem_iff_getElem.mp hb with ⟨i₂, hi₂, rfl⟩
        rw [List.length_take, List.length_drop] at hi₁ hi₂
        rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
        exact hu_mono (A + i₁) (A + s + i₂) (by omega) (by omega) (by omega)
      have hQ_le : (Q_list : Multiset ℕ) ≤ M.filter fun z ↦ Q z ∧ ¬ P z := by
        rw [← hslice_eq_v]
        have hpref : Q_list <+: (v.drop A).take (B - A) := by
          rw [← List.take_append_drop s ((v.drop A).take (B - A)), List.take_take,
            min_eq_left hs_le]
          exact List.prefix_append _ _
        exact Multiset.coe_le.mpr hpref.sublist.subperm
      have hPQ_card : (P_list : Multiset ℕ).card = (Q_list : Multiset ℕ).card := by
        rw [Multiset.coe_card, Multiset.coe_card, List.length_take, List.length_take,
          List.length_drop, List.length_drop, hlen_eq]
      have hslice_sum := sum_le_of_multiset_prefix_split hPR_ord (hPR ▸ hQ_le) hPQ_card
      rw [Multiset.sum_coe, Multiset.sum_coe] at hslice_sum
      have hu_decomp : (u.take m).sum = (u.take A).sum + P_list.sum := by
        rw [← List.sum_append, ← List.take_append_drop A (u.take m), List.take_take,
          min_eq_left (by omega : A ≤ m), List.drop_take]
      have hv_decomp : (v.take m).sum = (v.take A).sum + Q_list.sum := by
        rw [← List.sum_append, ← List.take_append_drop A (v.take m), List.take_take,
          min_eq_left (by omega : A ≤ m), List.drop_take]
      omega

private def multisetMax (M : Multiset ℕ) (hne : M ≠ 0) : ℕ :=
  M.toFinset.max' (Multiset.toFinset_nonempty.mpr hne)

private theorem multisetMax_mem {M : Multiset ℕ} (hne : M ≠ 0) : multisetMax M hne ∈ M :=
  Multiset.mem_toFinset.mp (Finset.max'_mem _ _)

private theorem le_multisetMax {M : Multiset ℕ} (hne : M ≠ 0) {x : ℕ} (hx : x ∈ M) :
    x ≤ multisetMax M hne :=
  Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

private def topComponentMin (M : Multiset ℕ) (hne : M ≠ 0) : ℕ :=
  let mMax := multisetMax M hne
  ((Finset.Icc 0 mMax).filter fun x ↦ ∀ t ∈ Finset.Icc x mMax, t ∈ M.toFinset).min'
    ⟨mMax, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      have htm : t = mMax := by omega
      subst htm
      exact Multiset.mem_toFinset.mpr (multisetMax_mem hne)⟩⟩

private theorem topComponentMin_mem_filter {M : Multiset ℕ} (hne : M ≠ 0) :
    topComponentMin M hne ∈
      (Finset.Icc 0 (multisetMax M hne)).filter fun x ↦
        ∀ t ∈ Finset.Icc x (multisetMax M hne), t ∈ M.toFinset :=
  Finset.min'_mem _ _

private theorem topComponentMin_le_max' {M : Multiset ℕ} (hne : M ≠ 0) :
    topComponentMin M hne ≤ multisetMax M hne :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (topComponentMin_mem_filter hne)).1).2

private theorem mem_of_topComponentMin_le {M : Multiset ℕ} (hne : M ≠ 0) {t : ℕ}
    (h1 : topComponentMin M hne ≤ t) (h2 : t ≤ multisetMax M hne) : t ∈ M :=
  Multiset.mem_toFinset.mp
    ((Finset.mem_filter.mp (topComponentMin_mem_filter hne)).2 t (Finset.mem_Icc.mpr ⟨h1, h2⟩))

private theorem sub_one_not_mem_topComponentMin {M : Multiset ℕ} (hne : M ≠ 0)
    (hpos : 0 < topComponentMin M hne) : topComponentMin M hne - 1 ∉ M := by
  intro hmem
  have hle : topComponentMin M hne ≤ topComponentMin M hne - 1 := by
    apply Finset.min'_le _ (topComponentMin M hne - 1)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le _, by have := topComponentMin_le_max' hne; omega⟩, fun t ht ↦ ?_⟩
    rw [Finset.mem_Icc] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact Multiset.mem_toFinset.mpr hmem
    · exact Multiset.mem_toFinset.mpr (mem_of_topComponentMin_le hne (by omega) ht.2)
  omega

private theorem card_filter_lt_topComponentMin_lt {M : Multiset ℕ} (hne : M ≠ 0) :
    (M.filter (· < topComponentMin M hne)).card < M.card := by
  apply Nat.lt_of_le_of_ne (Multiset.card_le_card (Multiset.filter_le _ _))
  intro hcard
  have heq : M.filter (· < topComponentMin M hne) = M :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by omega)
  have hmax_mem : multisetMax M hne ∈ M.filter (· < topComponentMin M hne) := by
    rw [heq]; exact multisetMax_mem hne
  rw [Multiset.mem_filter] at hmax_mem
  have hle := topComponentMin_le_max' hne
  omega

private def sortIntervalsVnArrangement : Multiset ℕ → List ℕ
  | M =>
    if hne : M = 0 then []
    else
      let mMin := topComponentMin M hne
      (M.filter (mMin ≤ ·)).sort (· ≤ ·) ++ sortIntervalsVnArrangement (M.filter (· < mMin))
termination_by M => M.card
decreasing_by exact card_filter_lt_topComponentMin_lt hne

private theorem sortIntervalsVnArrangement_eq {M : Multiset ℕ} (hne : M ≠ 0) :
    sortIntervalsVnArrangement M =
      (M.filter (topComponentMin M hne ≤ ·)).sort (· ≤ ·) ++
        sortIntervalsVnArrangement (M.filter (· < topComponentMin M hne)) := by
  conv_lhs => unfold sortIntervalsVnArrangement
  exact dite_eq_right fun h ↦ absurd h hne

private theorem coe_sortIntervalsVnArrangement (M : Multiset ℕ) :
    (sortIntervalsVnArrangement M : Multiset ℕ) = M := by
  obtain ⟨c, hc⟩ : ∃ c, M.card = c := ⟨M.card, rfl⟩
  induction c using Nat.strong_induction_on generalizing M with
  | ind c ih =>
    by_cases hne : M = 0
    · subst hne; unfold sortIntervalsVnArrangement; simp
    · have hfilt_eq : M.filter (fun x ↦ ¬ topComponentMin M hne ≤ x) =
          M.filter (· < topComponentMin M hne) :=
        Multiset.filter_congr fun x _ ↦ by omega
      rw [sortIntervalsVnArrangement_eq hne, ← Multiset.coe_add, Multiset.sort_eq,
        ih _ (hc ▸ card_filter_lt_topComponentMin_lt hne) _ rfl, ← hfilt_eq,
        Multiset.filter_add_not]

private theorem isVnArrangementNat_sortIntervalsVnArrangement (M : Multiset ℕ) :
    IsVnArrangementNat M (sortIntervalsVnArrangement M) := by
  refine (isVnArrangementNat_def _ _).mpr ⟨coe_sortIntervalsVnArrangement M, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, M.card = c := ⟨M.card, rfl⟩
  induction c using Nat.strong_induction_on generalizing M with
  | ind c ih =>
    by_cases hne : M = 0
    · subst hne; unfold sortIntervalsVnArrangement; simp
    · let mMin := topComponentMin M hne
      let A := (M.filter (mMin ≤ ·)).sort (· ≤ ·)
      let R := sortIntervalsVnArrangement (M.filter (· < mMin))
      have hsort_eq : sortIntervalsVnArrangement M = A ++ R := sortIntervalsVnArrangement_eq hne
      have hA_coe : (A : Multiset ℕ) = M.filter (mMin ≤ ·) := Multiset.sort_eq _ _
      have hA_pw : A.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hR_coe : (R : Multiset ℕ) = M.filter (· < mMin) := coe_sortIntervalsVnArrangement _
      have hR_step : ∀ idx (hidx : idx + 1 < R.length), R[idx + 1] ≤ R[idx] + 1 :=
        ih _ (hc ▸ card_filter_lt_topComponentMin_lt hne) _ rfl
      intro i hi
      simp only [hsort_eq] at hi ⊢
      rw [List.length_append] at hi
      rcases lt_trichotomy (i + 1) A.length with hlt | heq | hgt
      · simp only [List.getElem_append_left (show i < A.length by omega),
          List.getElem_append_left hlt]
        have hai_mem : A[i]'(by omega) ∈ M.filter (mMin ≤ ·) := by
          rw [← hA_coe, Multiset.mem_coe]; exact List.getElem_mem (by omega)
        have hai1_mem : A[i + 1]'hlt ∈ M.filter (mMin ≤ ·) := by
          rw [← hA_coe, Multiset.mem_coe]; exact List.getElem_mem hlt
        rw [Multiset.mem_filter] at hai_mem hai1_mem
        have hai1_le_max : A[i + 1]'hlt ≤ multisetMax M hne := le_multisetMax hne hai1_mem.1
        by_contra hjump
        have ht_mem : A[i]'(by omega) + 1 ∈ M.filter (mMin ≤ ·) :=
          Multiset.mem_filter.mpr ⟨mem_of_topComponentMin_le hne (by omega) (by omega), by omega⟩
        rw [← hA_coe, Multiset.mem_coe] at ht_mem
        rcases List.mem_iff_getElem.mp ht_mem with ⟨j, hj, hAj⟩
        rcases le_or_gt j i with hji | hij
        · have := List.pairwise_iff_getElem.mp hA_pw j i hj (by omega)
          rcases eq_or_lt_of_le hji with rfl | hlt_ji
          · omega
          · have := this hlt_ji; omega
        · have := List.pairwise_iff_getElem.mp hA_pw (i + 1) j hlt hj
          rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt_1j
          · omega
          · have := this hlt_1j; omega
      · simp only [List.getElem_append_left (show i < A.length by omega),
          List.getElem_append_right (show A.length ≤ i + 1 by omega)]
        have hai_mem : A[i]'(by omega) ∈ M.filter (mMin ≤ ·) := by
          rw [← hA_coe, Multiset.mem_coe]; exact List.getElem_mem (by omega)
        have hr_mem : R[i + 1 - A.length]'(by omega) ∈ M.filter (· < mMin) := by
          rw [← hR_coe, Multiset.mem_coe]; exact List.getElem_mem (by omega)
        rw [Multiset.mem_filter] at hai_mem hr_mem
        omega
      · simp only [List.getElem_append_right (show A.length ≤ i by omega),
          List.getElem_append_right (show A.length ≤ i + 1 by omega)]
        have h1 := hR_step (i - A.length) (by omega)
        have heq_elem : R[i - A.length + 1]'(by omega) = R[i + 1 - A.length]'(by omega) := by
          congr 1; omega
        omega

private theorem sortIntervalsVnArrangement_no_adj_drop (M : Multiset ℕ) :
    ∀ (i j : ℕ) (hij : i < j) (hj : j < (sortIntervalsVnArrangement M).length),
      have hi : i < (sortIntervalsVnArrangement M).length := by omega
      (sortIntervalsVnArrangement M)[j] < (sortIntervalsVnArrangement M)[i] →
        (sortIntervalsVnArrangement M)[j] + 1 < (sortIntervalsVnArrangement M)[i] := by
  obtain ⟨c, hc⟩ : ∃ c, M.card = c := ⟨M.card, rfl⟩
  induction c using Nat.strong_induction_on generalizing M with
  | ind c ih =>
    by_cases hne : M = 0
    · subst hne; unfold sortIntervalsVnArrangement; simp
    · intro i j hij hj hi hlt
      let mMin := topComponentMin M hne
      let A := (M.filter (mMin ≤ ·)).sort (· ≤ ·)
      let R := sortIntervalsVnArrangement (M.filter (· < mMin))
      have hsort_eq : sortIntervalsVnArrangement M = A ++ R := sortIntervalsVnArrangement_eq hne
      simp only [hsort_eq] at hj hi hlt ⊢
      have hA_coe : (A : Multiset ℕ) = M.filter (mMin ≤ ·) := Multiset.sort_eq _ _
      have hA_pw : A.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hR_coe : (R : Multiset ℕ) = M.filter (· < mMin) := coe_sortIntervalsVnArrangement _
      have hR_drop : ∀ a b (hab : a < b) (hb : b < R.length),
          have ha : a < R.length := by omega
          R[b] < R[a] → R[b] + 1 < R[a] :=
        ih _ (hc ▸ card_filter_lt_topComponentMin_lt hne) _ rfl
      rw [List.length_append] at hj
      rcases lt_or_ge j A.length with hjA | hjA
      · simp only [List.getElem_append_left (show i < A.length by omega),
          List.getElem_append_left hjA] at hlt ⊢
        have := List.pairwise_iff_getElem.mp hA_pw i j (by omega) hjA hij
        omega
      · rcases lt_or_ge i A.length with hiA | hiA
        · simp only [List.getElem_append_left hiA, List.getElem_append_right hjA] at hlt ⊢
          have hai_mem : A[i]'hiA ∈ M.filter (mMin ≤ ·) := by
            rw [← hA_coe, Multiset.mem_coe]; exact List.getElem_mem hiA
          have hrj_mem : R[j - A.length]'(by omega) ∈ M.filter (· < mMin) := by
            rw [← hR_coe, Multiset.mem_coe]; exact List.getElem_mem (by omega)
          rw [Multiset.mem_filter] at hai_mem hrj_mem
          have hmMin_pos : 0 < mMin := by omega
          have hnot_sub : mMin - 1 ∉ M := sub_one_not_mem_topComponentMin hne hmMin_pos
          have hne_sub : R[j - A.length]'(by omega) ≠ mMin - 1 := by
            intro heq; exact hnot_sub (heq ▸ hrj_mem.1)
          omega
        · simp only [List.getElem_append_right hiA, List.getElem_append_right hjA] at hlt ⊢
          exact hR_drop (i - A.length) (j - A.length) (by omega) (by omega) hlt

private theorem ge_succ_of_isVnArrangementNat_of_ge_succ (base : ℕ) (M : Multiset ℕ) (v : List ℕ)
    (hv : IsVnArrangementNat M v)
    (hge : ∀ r (hr : r < v.length), base + r + 1 ≤ v[r]) :
    ∀ r (hr : r < (sortIntervalsVnArrangement M).length),
      base + r + 1 ≤ (sortIntervalsVnArrangement M)[r] := by
  obtain ⟨c, hc⟩ : ∃ c, M.card = c := ⟨M.card, rfl⟩
  induction c using Nat.strong_induction_on generalizing base M v with
  | ind c ih =>
    by_cases hne : M = 0
    · subst hne; unfold sortIntervalsVnArrangement; simp
    · let mMin := topComponentMin M hne
      let A := (M.filter (mMin ≤ ·)).sort (· ≤ ·)
      let R := sortIntervalsVnArrangement (M.filter (· < mMin))
      have hsort_eq : sortIntervalsVnArrangement M = A ++ R := sortIntervalsVnArrangement_eq hne
      simp only [hsort_eq]
      have hv' := (isVnArrangementNat_def M v).mp hv
      have hA_coe : (A : Multiset ℕ) = M.filter (mMin ≤ ·) := Multiset.sort_eq _ _
      have hA_len_eq : A.length = (M.filter (mMin ≤ ·)).card := by
        rw [← Multiset.coe_card, hA_coe]
      have hA_pos : 0 < A.length := by
        rw [hA_len_eq, Multiset.card_pos]
        intro h0
        have hmax_mem : multisetMax M hne ∈ M.filter (mMin ≤ ·) :=
          Multiset.mem_filter.mpr ⟨multisetMax_mem hne, topComponentMin_le_max' hne⟩
        rw [h0] at hmax_mem; exact Multiset.notMem_zero _ hmax_mem
      let P : ℕ → Prop := fun z ↦ mMin ≤ z
      have hP_w : ∀ r, P (v.getD r 0) ∧ r < v.length ↔ r < (M.filter P).card := fun r ↦
        prefix_of_upward_no_cross hv'.1 (fun a b hab hb hna hPb ↦ by
          have hmMin_pos : 0 < mMin := by dsimp only [P] at hna hPb; omega
          have hnot : mMin - 1 ∉ M := sub_one_not_mem_topComponentMin hne hmMin_pos
          rcases exists_eq_of_step_le_one_up hv'.2 (le_of_lt hab) hb
            (a := a) (b := b) (t := mMin - 1)
            (by dsimp only [P] at hna; omega) (by dsimp only [P] at hPb; omega) with
            ⟨idx, ⟨_, hidxb⟩, hvidx⟩
          have hmem : mMin - 1 ∈ M := by
            have hm : mMin - 1 ∈ (v : Multiset ℕ) :=
              hvidx ▸ Multiset.mem_coe.mpr (List.getElem_mem (by omega))
            rwa [hv'.1] at hm
          exact hnot hmem) r
      have hL_le_v : A.length ≤ v.length := by
        rw [hA_len_eq, ← hv'.1, Multiset.filter_coe, Multiset.coe_card]
        exact List.length_filter_le _ _
      have hv_last : v[A.length - 1]'(by omega) ≤ multisetMax M hne := by
        have hP_last : P (v.getD (A.length - 1) 0) :=
          ((hP_w (A.length - 1)).mpr (by rw [← hA_len_eq]; omega)).1
        rw [List.getD_eq_getElem v _ (by omega)] at hP_last
        have hmem : v[A.length - 1]'(by omega) ∈ M := by
          have hm : v[A.length - 1]'(by omega) ∈ (v : Multiset ℕ) :=
            Multiset.mem_coe.mpr (List.getElem_mem (by omega))
          rwa [hv'.1] at hm
        exact le_multisetMax hne hmem
      have hA_last : A[A.length - 1]'(by omega) = multisetMax M hne := by
        have hmax_mem : multisetMax M hne ∈ A := by
          rw [← Multiset.mem_coe, hA_coe]
          exact Multiset.mem_filter.mpr ⟨multisetMax_mem hne, topComponentMin_le_max' hne⟩
        rcases List.mem_iff_getElem.mp hmax_mem with ⟨t, ht, hAt⟩
        change t < A.length at ht
        have hA_len_pos : 0 < A.length := hA_pos
        have hA_len_self :
            A.length = ((Multiset.filter (fun x ↦ mMin ≤ x) M).sort (· ≤ ·)).length := rfl
        have hle1 : multisetMax M hne ≤ A[A.length - 1]'(by omega) := by
          rw [← hAt]
          rcases eq_or_lt_of_le (show t ≤ A.length - 1 by omega) with rfl | hlt
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _) t (A.length - 1)
              ht (by omega) hlt
        have hle2 : A[A.length - 1]'(by omega) ≤ multisetMax M hne := by
          have hmem : A[A.length - 1]'(by omega) ∈ M := by
            have hm : A[A.length - 1]'(by omega) ∈ M.filter (mMin ≤ ·) := by
              rw [← hA_coe, Multiset.mem_coe]; exact List.getElem_mem (by omega)
            exact (Multiset.mem_filter.mp hm).1
          exact le_multisetMax hne hmem
        exact le_antisymm hle2 hle1
      have hAR_vn : IsVnArrangementNat M (A ++ R) := by
        have h := isVnArrangementNat_sortIntervalsVnArrangement M
        rwa [hsort_eq] at h
      have hA_step := ((isVnArrangementNat_def M (A ++ R)).mp hAR_vn).2
      have hA_ge : ∀ r (hr : r < A.length), base + r + 1 ≤ A[r] := by
        intro r hr
        obtain ⟨d, hd⟩ : ∃ d, A.length - 1 - r = d := ⟨A.length - 1 - r, rfl⟩
        induction d generalizing r with
        | zero =>
          have hr_eq : r = A.length - 1 := by omega
          subst hr_eq
          have hv_ge := hge (A.length - 1) (by omega)
          omega
        | succ d ih_d =>
          have ih' := ih_d (r + 1) (by omega) (by omega)
          have hs := hA_step r (by rw [List.length_append]; omega)
          simp only [List.getElem_append_left (show r < A.length by omega),
            List.getElem_append_left (show r + 1 < A.length by omega)] at hs
          omega
      have hv_drop_coe : ((v.drop A.length : List ℕ) : Multiset ℕ) = M.filter (· < mMin) := by
        have htake_coe : ((v.take A.length : List ℕ) : Multiset ℕ) = M.filter P := by
          have hgen : ∀ L : ℕ, L ≤ A.length →
              ((v.take L : List ℕ) : Multiset ℕ) = ((v.take L).filter P : List ℕ) := by
            intro L hL; induction L with
            | zero => simp
            | succ L ih_L =>
              have hL_lt : L < v.length := by omega
              have hPL : P (v.getD L 0) :=
                ((hP_w L).mpr (by rw [← hA_len_eq]; omega)).1
              rw [List.getD_eq_getElem v _ hL_lt] at hPL
              rw [List.take_add_one, List.getElem?_eq_getElem hL_lt, Option.toList_some,
                List.filter_append, List.filter_singleton, decide_eq_true hPL,
                ← Multiset.coe_add, ← Multiset.coe_add, ih_L (by omega)]
              rfl
          have hdrop_false : ((v.drop A.length).filter P : List ℕ) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
            rw [List.length_drop] at hj; rw [List.getElem_drop, decide_eq_true_eq]; intro hPz
            have hidx_lt : A.length + j < v.length := by omega
            have hge_idx := (hP_w (A.length + j)).mp
              ⟨by rwa [List.getD_eq_getElem v _ hidx_lt], hidx_lt⟩
            rw [← hA_len_eq] at hge_idx; omega
          have hfull : M.filter P = ((v.filter P : List ℕ) : Multiset ℕ) :=
            (congrArg (Multiset.filter P) hv'.1.symm).trans (Multiset.filter_coe P v)
          rw [hgen A.length le_rfl, hfull]; congr 1
          conv_rhs => rw [← List.take_append_drop A.length v]
          rw [List.filter_append, hdrop_false, List.append_nil]
        have hsplit : M.filter P + ((v.drop A.length : List ℕ) : Multiset ℕ) =
            M.filter P + M.filter (· < mMin) := by
          conv_lhs => rw [← htake_coe, Multiset.coe_add, List.take_append_drop, hv'.1]
          have hfilt_eq : M.filter (fun z ↦ ¬ P z) = M.filter (· < mMin) :=
            Multiset.filter_congr fun z _ ↦ by dsimp only [P]; omega
          have hpart : M.filter P + M.filter (fun z ↦ ¬ P z) = M := Multiset.filter_add_not P M
          rw [hfilt_eq] at hpart
          exact hpart.symm
        exact add_left_cancel hsplit
      have hv_drop_vn : IsVnArrangementNat (M.filter (· < mMin)) (v.drop A.length) := by
        refine (isVnArrangementNat_def _ _).mpr ⟨hv_drop_coe, fun r hr ↦ ?_⟩
        rw [List.length_drop] at hr
        rw [List.getElem_drop, List.getElem_drop]
        have h1 := hv'.2 (A.length + r) (by omega)
        have heq_idx : A.length + r + 1 = A.length + (r + 1) := by omega
        have heq_elem : v[A.length + r + 1]'(by omega) = v[A.length + (r + 1)]'(by omega) := by
          congr 1
        omega
      have hR_ge : ∀ idx (hidx : idx < R.length), base + A.length + idx + 1 ≤ R[idx] :=
        ih _ (hc ▸ card_filter_lt_topComponentMin_lt hne) (base + A.length)
          _ (v.drop A.length) hv_drop_vn (fun r hr ↦ by
            rw [List.length_drop] at hr
            rw [List.getElem_drop]
            have h1 := hge (A.length + r) (by omega)
            omega) rfl
      intro r hr
      rw [List.length_append] at hr
      rcases lt_or_ge r A.length with hrA | hrA
      · rw [List.getElem_append_left hrA]
        exact hA_ge r hrA
      · rw [List.getElem_append_right hrA]
        have h1 := hR_ge (r - A.length) (by omega)
        omega

/-- `stratumMinOfLength hne` is the global minimum of `diagClassOfLength n d k` under dominance
order: every `α ∈ [d]_k` majorizes `stratumMinOfLength hne`. -/
theorem stratumMinOfLength_dominates {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {α : n.Partition}
    (hα : α ∈ diagClassOfLength n d k) :
    α.Dominates (stratumMinOfLength hne) := by
  have hmin_mem := stratumMinOfLength_mem hne
  rcases mem_diagClassOfLength.mp hmin_mem with ⟨hd_min, hk_min⟩
  rcases mem_diagClassOfLength.mp hα with ⟨hd_α, hk_α⟩
  let M := (diagStepList (stratumMinOfLength hne) : Multiset ℕ)
  let u := sortIntervalsVnArrangement M
  have hu_coe : (u : Multiset ℕ) = M := coe_sortIntervalsVnArrangement M
  have hu_len : u.length = k := by
    rw [← Multiset.coe_card, hu_coe, Multiset.coe_card, length_diagStepList, hk_min]
  have hu_vn : IsVnArrangementNat M u := isVnArrangementNat_sortIntervalsVnArrangement M
  have hu_ge : ∀ r (hr : r < k), r + 1 ≤ u[r]'(by omega) := by
    intro r hr
    have h1 := ge_succ_of_isVnArrangementNat_of_ge_succ 0 M
      (diagStepList (stratumMinOfLength hne))
      (isVnArrangementNat_diagStepList (stratumMinOfLength hne))
      (fun idx hidx ↦ by
        rw [length_diagStepList, hk_min] at hidx
        simp only [diagStepList_def, List.getElem_map, List.getElem_range]
        have h2 := diagStepSeq_ge_self (stratumMinOfLength hne) (i := idx + 1) (by omega) (by omega)
        omega)
      r (hu_len.symm ▸ hr)
    exact le_trans (by omega) h1
  let l := List.ofFn fun (r : Fin k) ↦ u[r.1]'(by omega) - r.1
  have hl_len : l.length = k := by simp [l]
  have hl_pos : ∀ x ∈ l, 0 < x := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨r, rfl⟩
    have := hu_ge r.1 r.2
    omega
  have hl_pw : l.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hl_len] at hi hj
    simp only [l, List.getElem_ofFn]
    obtain ⟨δ, rfl⟩ : ∃ δ, j = i + δ := ⟨j - i, by omega⟩
    have hstep_δ : ∀ (δ' : ℕ) (h : i + δ' < k),
        u[i + δ']'(hu_len.symm ▸ h) - (i + δ') ≤ u[i]'(hu_len.symm ▸ by omega) - i := by
      intro δ'; induction δ' with
      | zero => intro _; exact le_rfl
      | succ δ' ih_δ =>
        intro hlt_k
        have ih' := ih_δ (by omega)
        have hs := ((isVnArrangementNat_def M u).mp hu_vn).2 (i + δ') (hu_len.symm ▸ by omega)
        have hge_id1 := hu_ge (i + δ' + 1) (by omega)
        have heq_elem : u[i + δ' + 1]'(hu_len.symm ▸ hlt_k) =
            u[i + (δ' + 1)]'(hu_len.symm ▸ by omega) := by congr 1
        exact le_trans (by omega) ih'
    exact hstep_δ δ (by omega)
  have hl_sum : l.sum = n := by
    have hsum_step : ∀ (w : List ℕ) (hw : w.length = k)
        (hw_ge : ∀ r (hr : r < k), r ≤ w[r]'(by omega)),
        (List.ofFn fun (r : Fin k) ↦ w[r.1]'(by omega) - r.1).sum + ∑ r ∈ Finset.range k, r =
          w.sum := by
      intro w hw hw_ge
      have h1 : ∀ m (hm : m ≤ k),
          ((List.range m).map fun r ↦ w.getD r 0 - r).sum + ∑ r ∈ Finset.range m, r =
            (w.take m).sum := by
        intro m hm; induction m with
        | zero => simp
        | succ m ih_m =>
          have hm_lt : m < w.length := by omega
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Finset.sum_range_succ, List.take_add_one,
            List.getElem?_eq_getElem hm_lt, Option.toList_some, List.sum_append,
            List.sum_singleton, List.getD_eq_getElem w _ hm_lt]
          have hge_m := hw_ge m hm
          have ih' := ih_m (by omega)
          omega
      have hmap_eq : (List.range k).map (fun r ↦ w.getD r 0 - r) =
          List.ofFn fun (r : Fin k) ↦ w[r.1]'(by omega) - r.1 := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        rw [List.getD_eq_getElem w _ (by omega)]
      have hk1 := h1 k le_rfl
      rw [hmap_eq, List.take_of_length_le (le_of_eq hw)] at hk1
      exact hk1
    have hu_sum := hsum_step u hu_len (fun r hr ↦ by have := hu_ge r hr; omega)
    let γ := stratumMinOfLength hne
    have hγ_card : γ.parts.card = k := hk_min
    have hγ_len : (diagStepList γ).length = k := by rw [length_diagStepList, hγ_card]
    have hγ_sum := hsum_step (diagStepList γ) hγ_len (fun r hr ↦ by
      simp only [diagStepList_def, List.getElem_map, List.getElem_range]
      have := diagStepSeq_ge_self γ (i := r + 1) (by omega) (by omega)
      omega)
    have hγ_parts_list :
        (List.ofFn fun (r : Fin k) ↦ (diagStepList γ)[r.1]'(by omega) - r.1) =
          List.ofFn fun (r : Fin k) ↦ partAt γ (r.1 + 1) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn]
      have hget : (diagStepList γ)[i]'(by omega) = partAt γ (i + 1) + (i + 1) - 1 := by
        simp only [diagStepList_def, List.getElem_map, List.getElem_range, diagStepSeq_def]
      rw [hget]; omega
    have hγ_parts_sum : (List.ofFn fun (r : Fin k) ↦ partAt γ (r.1 + 1)).sum = n := by
      have haux : ∀ m (hm : m ≤ k),
          ((List.range m).map fun r ↦ partAt γ (r + 1)).sum =
            ∑ i ∈ Finset.Icc 1 m, partAt γ i := by
        intro m hm; induction m with
        | zero => simp
        | succ m ih_m =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, sum_Icc_succ_right_gm (by omega), ih_m (by omega)]
      have hmap_eq : (List.range k).map (fun r ↦ partAt γ (r + 1)) =
          List.ofFn fun (r : Fin k) ↦ partAt γ (r.1 + 1) := by
        apply List.ext_getElem (by simp); intro i hi1 hi2; simp
      rw [← hmap_eq, haux k le_rfl, ← hγ_card, sum_Icc_partAt γ γ.parts.card le_rfl]
    have hu_eq_γ_sum : u.sum = (diagStepList γ).sum := by
      have h1 : (u : Multiset ℕ).sum = M.sum := congrArg Multiset.sum hu_coe
      rw [Multiset.sum_coe] at h1
      exact h1
    rw [hγ_parts_list, hγ_parts_sum] at hγ_sum
    change l.sum + ∑ r ∈ Finset.range k, r = u.sum at hu_sum
    rw [hu_eq_γ_sum] at hu_sum
    omega
  let β := Nat.Partition.ofSums n l hl_sum
  have hβ_parts : β.parts = (l : Multiset ℕ) := by
    change (l : Multiset ℕ).filter (· ≠ 0) = (l : Multiset ℕ)
    rw [Multiset.filter_eq_self]
    intro x hx; exact Nat.ne_of_gt (hl_pos x hx)
  have hβ_sort : β.parts.sort (· ≥ ·) = l := by
    rw [hβ_parts, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hl_pw
  have hβ_card : β.parts.card = k := by rw [hβ_parts, Multiset.coe_card, hl_len]
  have hβ_partAt : ∀ r (hr : r < k), partAt β (r + 1) = u[r]'(by omega) - r := fun r hr ↦ by
    rw [partAt_eq_getD_sort _ (by omega), hβ_sort, Nat.add_sub_cancel,
      List.getD_eq_getElem l _ (by omega)]
    simp [l]
  have hβ_diagStep : diagStepList β = u := by
    apply List.ext_getElem (by rw [length_diagStepList, hβ_card, hu_len])
    intro r hr1 hr2
    rw [length_diagStepList, hβ_card] at hr1
    simp only [diagStepList_def, List.getElem_map, List.getElem_range, diagStepSeq_def]
    rw [hβ_partAt r hr1]
    have := hu_ge r hr1; omega
  have hβ_mem : β ∈ diagClassOfLength n d k := by
    rw [mem_diagClassOfLength]; refine ⟨?_, hβ_card⟩
    rw [← hd_min, diagList_eq_iff]; funext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [diagSeq_zero, diagSeq_zero]
    · have hfilt_eq : ∀ (γ : n.Partition), γ.parts.card = k → ∀ r, 1 ≤ r →
          ((Finset.Icc 1 k).filter fun i ↦ r ≤ diagStepSeq γ i).card =
            (diagStepList γ).count r +
              ((Finset.Icc 1 k).filter fun i ↦ r + 1 ≤ diagStepSeq γ i).card := by
        intro γ hγ r hr
        have hc := count_diagStepList_of_card_eq hγ r
        rw [ite_eq_right fun h ↦ absurd h (by omega)] at hc
        have hsub : ((Finset.Icc 1 k).filter fun i ↦ r + 1 ≤ diagStepSeq γ i).card ≤
            ((Finset.Icc 1 k).filter fun i ↦ r ≤ diagStepSeq γ i).card :=
          Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
        omega
      let N := k + n + 1
      have hp1_le : ∀ (γ : n.Partition), partAt γ 1 ≤ n := fun γ ↦ by
        have hs := sum_Icc_partAt γ (γ.parts.card + 1) (by omega)
        have hle := Finset.single_le_sum (f := partAt γ) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ γ.parts.card + 1)⟩)
        omega
      have hzero_N : ∀ (γ : n.Partition), γ.parts.card = k →
          ((Finset.Icc 1 k).filter fun i ↦ N ≤ diagStepSeq γ i).card = 0 := by
        intro γ hγ
        rw [card_filter_Icc_diagStepSeq_eq hγ (by omega),
          diagSeq_eq_zero_of_ge γ (by have := hp1_le γ; omega)]
        omega
      have hdown : ∀ δ, δ ≤ N - 1 →
          ((Finset.Icc 1 k).filter fun i ↦ (N - δ) ≤ diagStepSeq β i).card =
            ((Finset.Icc 1 k).filter fun i ↦
              (N - δ) ≤ diagStepSeq (stratumMinOfLength hne) i).card := by
        intro δ; induction δ with
        | zero =>
          intro _; simp only [Nat.sub_zero]
          rw [hzero_N β hβ_card, hzero_N (stratumMinOfLength hne) hk_min]
        | succ δ ih_δ =>
          intro hδ
          have hr1 : 1 ≤ N - (δ + 1) := by omega
          have hstep : N - (δ + 1) + 1 = N - δ := by omega
          have hcount : (diagStepList β).count (N - (δ + 1)) =
              (diagStepList (stratumMinOfLength hne)).count (N - (δ + 1)) := by
            have hc : (diagStepList β : Multiset ℕ) =
                (diagStepList (stratumMinOfLength hne) : Multiset ℕ) := by
              rw [hβ_diagStep, hu_coe]
            simpa using congrArg (Multiset.count (N - (δ + 1))) hc
          rw [hfilt_eq β hβ_card _ hr1, hfilt_eq (stratumMinOfLength hne) hk_min _ hr1,
            hstep, hcount, ih_δ (by omega)]
      have hcard_m : ((Finset.Icc 1 k).filter fun i ↦ m ≤ diagStepSeq β i).card =
          ((Finset.Icc 1 k).filter fun i ↦ m ≤ diagStepSeq (stratumMinOfLength hne) i).card := by
        rcases le_or_gt N m with hNm | hmN
        · have hz1 : ((Finset.Icc 1 k).filter fun i ↦ m ≤ diagStepSeq β i).card = 0 := by
            rw [card_filter_Icc_diagStepSeq_eq hβ_card hm,
              diagSeq_eq_zero_of_ge β (by have := hp1_le β; omega)]
            omega
          have hz2 : ((Finset.Icc 1 k).filter fun i ↦
              m ≤ diagStepSeq (stratumMinOfLength hne) i).card = 0 := by
            rw [card_filter_Icc_diagStepSeq_eq hk_min hm,
              diagSeq_eq_zero_of_ge (stratumMinOfLength hne)
                (by have := hp1_le (stratumMinOfLength hne); omega)]
            omega
          omega
        · simpa [show N - (N - m) = m by omega] using hdown (N - m) (by omega)
      rw [card_filter_Icc_diagStepSeq_eq hβ_card hm,
        card_filter_Icc_diagStepSeq_eq hk_min hm] at hcard_m
      omega
  have hdom_all : ∀ γ ∈ diagClassOfLength n d k, γ.Dominates β := fun γ hγ ↦ by
    have hk_γ := (mem_diagClassOfLength.mp hγ).2
    refine dominates_of_diagStepList_take_sum_le hk_γ hβ_card fun m _ ↦ ?_
    rw [hβ_diagStep]
    have hγ_coe := coe_diagStepList_eq_of_mem_diagClassOfLength hγ hmin_mem
    have hγ_vn : IsVnArrangementNat M (diagStepList γ) := by
      have h := isVnArrangementNat_diagStepList γ
      rwa [hγ_coe] at h
    exact take_sum_le_of_isVnArrangementNat hu_vn hγ_vn (sortIntervalsVnArrangement_no_adj_drop M) m
  have hβ_eq : β = stratumMinOfLength hne :=
    eq_stratumMinOfLength_of_dominated hne hβ_mem (hdom_all (stratumMinOfLength hne) hmin_mem)
  exact hβ_eq ▸ hdom_all α hα

/-- Uniqueness of the global minimum of `diagClassOfLength n d k` under dominance order. -/
theorem eq_stratumMinOfLength_of_forall_dominated {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {ν : n.Partition}
    (hν : ν ∈ diagClassOfLength n d k)
    (hmin : ∀ α ∈ diagClassOfLength n d k, α.Dominates ν) :
    ν = stratumMinOfLength hne :=
  (stratumMinOfLength_dominates hne hν).antisymm (hmin _ (stratumMinOfLength_mem hne))

/-- `greedyUpperWithMaxPart hne` is the global maximum of `diagClassWithMaxPart n d k` under
dominance order: it majorizes every `γ ∈ [d]_k^*`. -/
theorem greedyUpperWithMaxPart_dominates {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) {γ : n.Partition}
    (hγ : γ ∈ diagClassWithMaxPart n d k) :
    (greedyUpperWithMaxPart hne).Dominates γ := by
  have hne_len := nonempty_diagClassOfLength_iff_withMaxPart.mpr hne
  rcases mem_diagClassWithMaxPart.mp hγ with ⟨hd, hk⟩
  have hγ_conj : γ.conjugate ∈ diagClassOfLength n d k :=
    mem_diagClassOfLength.mpr ⟨by rw [diagList_conjugate, hd], by rw [card_parts_conjugate, hk]⟩
  rw [← Nat.Partition.conjugate_dominates_conjugate_iff,
    ← stratumMinOfLength_eq_conjugate_greedyUpperWithMaxPart hne]
  exact stratumMinOfLength_dominates hne_len hγ_conj

/-- Uniqueness of the global maximum of `diagClassWithMaxPart n d k` under dominance order. -/
theorem eq_greedyUpperWithMaxPart_of_forall_dominates {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) {μ : n.Partition}
    (hμ : μ ∈ diagClassWithMaxPart n d k)
    (hmax : ∀ γ ∈ diagClassWithMaxPart n d k, μ.Dominates γ) :
    μ = greedyUpperWithMaxPart hne :=
  (hmax _ (greedyUpperWithMaxPart_mem hne)).antisymm (greedyUpperWithMaxPart_dominates hne hμ)

end Papers.arxiv_2412_06856
