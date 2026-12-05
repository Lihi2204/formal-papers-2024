module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlee J. Westrem, "A New Symmetric
   Function Identity With an Application to symmetric group character values",
   arXiv:2410.04644 (v1), https://arxiv.org/abs/2410.04644v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_04644/README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.Partitions
import Mathlib.Tactic.Ring

/-!
# Partition Multisets $\mathrm{Ev}(\lambda)$ and Restricted Even-Row / Even-Column Partition Sets

This module formalizes the partition-theoretic constructions of Karlee J. Westrem, *A New Symmetric
Function Identity With an Application to symmetric group character values* (`arXiv:2410.04644v1`),
under standard Lean axioms, together with concrete benchmark evaluations of Amdeberhan's partition
multiset $\mathrm{Ev}(\lambda)$.

For a partition $\lambda = (\lambda_1, \dots, \lambda_r) \vdash n$, Amdeberhan's multiset
$\mathrm{Ev}(\lambda)$ consists of the $2^{\ell(\lambda)}$ partitions of $2n$ obtained by replacing
each part $\lambda_i$ independently with either $2\lambda_i$ (doubling) or two copies
$\lambda_i, \lambda_i$ and sorting into decreasing order. We also formalize the length-restricted
even-row and even-column partition sets $\mathcal{R}_N(m)$ and $\mathcal{R}_N^c(m)$, their unbounded
counterparts $\mathcal{R}_\infty(m)$ and $\mathcal{R}_\infty^c(m)$, Young-diagram row/column parity
characterizations, conjugation dualities, and stabilization properties for large $N$.

## Main declarations

- **Sorted part indexing and list-based partition constructor**:
  - `Papers.arxiv_2410_04644.partAt`: the $i$-th part $\lambda_i$ of $\lambda \vdash n$ in
    decreasing order, with `partAt_eq_rowLen`, `partAt_pos`, `partAt_anti`, `sum_partAt`, and
    `univ_map_partAt`.
  - `Papers.arxiv_2410_04644.mkPartition`: constructs a partition of $n$ from an explicit list of
    positive parts summing to $n$, with `mkPartition_parts`.
  - `Papers.arxiv_2410_04644.consPart`: prepends a positive part $k$ to a partition of $m$ to
    obtain a partition of $n = k + m$.
- **Amdeberhan's partition multiset $\mathrm{Ev}(\lambda)$**:
  - `Papers.arxiv_2410_04644.evChoice`: the partition of $2n$ associated to a Boolean choice
    $c : \mathrm{Fin}\,\ell(\lambda) \to \mathrm{Bool}$, with `evChoice_parts` and
    `card_parts_evChoice`.
  - `Papers.arxiv_2410_04644.ev`: the multiset $\mathrm{Ev}(\lambda)$ of $2^{\ell(\lambda)}$
    partitions of $2n$, with `card_ev` and `ev_zero`.
  - `Papers.arxiv_2410_04644.evParts`, `map_parts_ev`, and `ev_of_parts_cons`: permutation-
    invariant multiset-parts characterization and order-independent recursive decomposition of
    $\mathrm{Ev}(\lambda)$.
- **Concrete $\mathrm{Ev}(\lambda)$ benchmark evaluations**:
  - `Papers.arxiv_2410_04644.partition321` and `ev_partition321` for $\lambda = (3, 2, 1)$.
  - `Papers.arxiv_2410_04644.partition2211` and `ev_partition2211` for $\lambda = (2, 2, 1, 1)$.
  - `Papers.arxiv_2410_04644.partition221` and `ev_partition221` for $\lambda = (2, 2, 1)$.
  - `Papers.arxiv_2410_04644.partition2312` and `ev_partition2312` for
    $\lambda = (2, 2, 2, 1, 1)$.
  - `Papers.arxiv_2410_04644.partition2412` and `card_ev_partition2412` for
    $\lambda = (2, 2, 2, 2, 1, 1)$.
- **Restricted even-row and even-column partition sets**:
  - `Papers.arxiv_2410_04644.evenRowPartitions`, `evenColPartitions`,
    `evenRowPartitionsUnbounded`, and `evenColPartitionsUnbounded`, representing
    $\mathcal{R}_N(m)$, $\mathcal{R}_N^c(m)$, $\mathcal{R}_\infty(m)$, and
    $\mathcal{R}_\infty^c(m)$.
  - `Papers.arxiv_2410_04644.forall_mem_parts_even_iff_forall_rowLen_even` and
    `forall_mem_conjugate_parts_even_iff_forall_colLen_even`: Young-diagram row/column parity
    characterizations.
  - `Papers.arxiv_2410_04644.conjugate_mem_evenColPartitionsUnbounded_iff`,
    `conjugate_mem_evenRowPartitionsUnbounded_iff`, and `conjugate_mem_evenColPartitions_iff`:
    conjugation equivalences.
  - `Papers.arxiv_2410_04644.card_parts_le_of_mem_evenRowPartitionsUnbounded`,
    `evenRowPartitions_two_mul_eq_unbounded_of_le`, `evenRowPartitions_eq_unbounded_of_le`,
    `evenColPartitions_eq_unbounded_of_le`, `evenColPartitions_zero_right`, and
    `evenRowPartitions_two_mul_one_right`: length bounds, stabilization, and small-$N$ evaluations.

## Source correspondence

- Section 1 (`main.tex`, lines 68–93):
  - Decreasing parts $\lambda = (\lambda_1, \dots, \lambda_r) \vdash n$ (lines 73–75):
    `partAt`, `partAt_pos`, `partAt_anti`, `sum_partAt`.
  - Definition and cardinality $2^{\ell(\lambda)}$ of $\mathrm{Ev}(\lambda)$ (lines 77–78):
    `evChoice`, `ev`, `card_ev`, `map_parts_ev`.
  - Example 1.1 for $\lambda = (3, 2, 1)$ and $\lambda = (2, 2, 1, 1)$ (lines 80–82):
    `ev_partition321`, `ev_partition2211`.
  - Restricted partition sets $\mathcal{R}_N(m)$ and $\mathcal{R}_N^c(m)$ (lines 84–89):
    `evenRowPartitions`, `evenColPartitions`, `forall_mem_parts_even_iff_forall_rowLen_even`,
    `forall_mem_conjugate_parts_even_iff_forall_colLen_even`.
- Section 3 (`main.tex`, lines 218–226, 313–315):
  - Unbounded sets $\mathcal{R}_\infty(m)$, $\mathcal{R}_\infty^c(m)$, conjugation pairing, and
    stabilization for large $N$ (lines 218–219): `evenRowPartitionsUnbounded`,
    `evenColPartitionsUnbounded`, `conjugate_mem_evenColPartitionsUnbounded_iff`,
    `evenRowPartitions_two_mul_eq_unbounded_of_le`, `evenColPartitions_eq_unbounded_of_le`.
  - Example 3.2 multiset evaluation for $\lambda = (2, 2, 1)$ (line 226): `ev_partition221`.
  - Example 3.3 multiset evaluations for $\lambda = (2^3, 1^2)$ and $\lambda = (2^4, 1^2)$
    (line 315): `ev_partition2312`, `card_ev_partition2412`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04644

open scoped BigOperators

/-! ### Sorted parts and list-based partition constructor -/

/-- The $i$-th part $\lambda_i$ of a partition $\lambda \vdash n$ when its parts are arranged in
decreasing order $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_r > 0$. -/
def partAt {n : ℕ} (lam : n.Partition) (i : Fin lam.parts.card) : ℕ :=
  (lam.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2)

/-- Unfolding lemma for `partAt`. -/
theorem partAt_def {n : ℕ} (lam : n.Partition) (i : Fin lam.parts.card) :
    partAt lam i = (lam.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2) := by
  rfl

/-- For a valid row index $i < \ell(\lambda)$, the $i$-th sorted part `partAt lam i` agrees with the
$i$-th row length of the Young diagram of $\lambda$. -/
@[simp, grind =]
theorem partAt_eq_rowLen {n : ℕ} (lam : n.Partition) (i : Fin lam.parts.card) :
    partAt lam i = (YoungDiagram.ofPartition lam).rowLen i.1 := by
  have hi : i.1 < (lam.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]
    exact i.2
  rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hi, partAt]

/-- Every sorted part $\lambda_i$ of a partition $\lambda \vdash n$ is positive. -/
theorem partAt_pos {n : ℕ} (lam : n.Partition) (i : Fin lam.parts.card) :
    0 < partAt lam i := by
  apply lam.parts_pos
  rw [← Multiset.mem_sort (· ≥ ·)]
  exact List.getElem_mem _

/-- The sorted parts $i \mapsto \lambda_i$ of a partition $\lambda$ are antitone (weakly
decreasing). -/
theorem partAt_anti {n : ℕ} (lam : n.Partition) : Antitone (partAt lam) := by
  intro i j hij
  rw [partAt_eq_rowLen, partAt_eq_rowLen]
  exact (YoungDiagram.ofPartition lam).rowLen_anti i.1 j.1 hij

/-- Mapping `partAt lam` across all indices in `Fin lam.parts.card` recovers the multiset of parts
of $\lambda$. -/
theorem univ_map_partAt {n : ℕ} (lam : n.Partition) :
    (Finset.univ : Finset (Fin lam.parts.card)).val.map (partAt lam) = lam.parts := by
  set D := YoungDiagram.ofPartition lam
  let emb : Fin lam.parts.card ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hrange :
      (Finset.univ : Finset (Fin lam.parts.card)).map emb = Finset.range (D.colLen 0) := by
    ext k
    rw [Finset.mem_map, Finset.mem_range, YoungDiagram.colLen_zero_ofPartition]
    simp [emb, Fin.exists_iff]
  have hval :
      (Finset.univ : Finset (Fin lam.parts.card)).val.map emb =
        (Finset.range (D.colLen 0)).val := by
    rw [← Finset.map_val, hrange]
  have hfun : partAt lam = D.rowLen ∘ emb := by
    funext i
    exact partAt_eq_rowLen lam i
  rw [hfun, ← Multiset.map_map, hval, ← YoungDiagram.coe_rowLens,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- The sorted parts $\lambda_1, \dots, \lambda_r$ of a partition $\lambda \vdash n$ sum to $n$. -/
theorem sum_partAt {n : ℕ} (lam : n.Partition) :
    ∑ i : Fin lam.parts.card, partAt lam i = n := by
  rw [Finset.sum_eq_multiset_sum, univ_map_partAt, lam.parts_sum]

/-- Construct a partition of $n$ directly from a list $L$ of positive integers summing to $n$. -/
def mkPartition (n : ℕ) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    n.Partition where
  parts := L
  parts_pos hi := hpos _ (Multiset.mem_coe.mp hi)
  parts_sum := by rw [Multiset.sum_coe, hsum]

/-- Unfolding lemma for `mkPartition`. -/
theorem mkPartition_def (n : ℕ) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    mkPartition n L hpos hsum =
      ⟨(L : Multiset ℕ), fun hi => hpos _ (Multiset.mem_coe.mp hi),
        by rw [Multiset.sum_coe, hsum]⟩ := by
  rfl

/-- The multiset of parts of `mkPartition n L hpos hsum` is the coerced list `(L : Multiset ℕ)`. -/
@[simp, grind =]
theorem mkPartition_parts (n : ℕ) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    (mkPartition n L hpos hsum).parts = (L : Multiset ℕ) := by
  rfl

/-- Prepend a positive part $k$ to a partition $\mu \vdash m$ along $k + m = n$. -/
def consPart {m n : ℕ} (k : ℕ) (hk : 0 < k) (hkm : k + m = n) (μ : m.Partition) :
    n.Partition where
  parts := k ::ₘ μ.parts
  parts_pos := by
    intro x hx
    rw [Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hk
    · exact μ.parts_pos hx
  parts_sum := by rw [Multiset.sum_cons, μ.parts_sum, hkm]

/-- The parts of `consPart k hk hkm μ` are `k ::ₘ μ.parts`. -/
@[simp, grind =]
theorem consPart_parts {m n : ℕ} (k : ℕ) (hk : 0 < k) (hkm : k + m = n) (μ : m.Partition) :
    (consPart k hk hkm μ).parts = k ::ₘ μ.parts := by
  rfl

/-- Unfolding lemma for `consPart`. -/
theorem consPart_def {m n : ℕ} (k : ℕ) (hk : 0 < k) (hkm : k + m = n) (μ : m.Partition) :
    consPart k hk hkm μ =
      ⟨k ::ₘ μ.parts, fun hi => (consPart k hk hkm μ).parts_pos (by rwa [consPart_parts]),
        by rw [← consPart_parts k hk hkm μ]; exact (consPart k hk hkm μ).parts_sum⟩ := by
  rfl

/-! ### Amdeberhan's partition multiset $\mathrm{Ev}(\lambda)$ -/

private def evPartBlock (k : ℕ) (b : Bool) : Multiset ℕ :=
  if b then {k, k} else {2 * k}

private theorem evPartBlock_pos {k : ℕ} (hk : 0 < k) (b : Bool) {x : ℕ}
    (hx : x ∈ evPartBlock k b) : 0 < x := by
  cases b <;> simp [evPartBlock] at hx <;> omega

private theorem sum_evPartBlock (k : ℕ) (b : Bool) : (evPartBlock k b).sum = 2 * k := by
  cases b
  · simp [evPartBlock]
  · simp [evPartBlock]
    omega

private theorem multiset_sum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The partition of $2n$ determined by a Boolean choice $c : \mathrm{Fin}\,\ell(\lambda) \to
\mathrm{Bool}$ on the sorted parts of $\lambda \vdash n$: each index $i$ with `c i = false`
contributes the doubled part $2\lambda_i$, while each index $i$ with `c i = true` contributes two
copies $\lambda_i, \lambda_i$. -/
def evChoice {n : ℕ} (lam : n.Partition) (c : Fin lam.parts.card → Bool) :
    (2 * n).Partition where
  parts :=
    ((Finset.univ : Finset (Fin lam.parts.card)).val.map fun i =>
      if c i then ({partAt lam i, partAt lam i} : Multiset ℕ) else {2 * partAt lam i}).sum
  parts_pos := by
    intro x hx
    rw [← Finset.sum_eq_multiset_sum, Multiset.mem_sum] at hx
    obtain ⟨i, -, hxs⟩ := hx
    exact evPartBlock_pos (partAt_pos lam i) (c i) hxs
  parts_sum := by
    rw [← Finset.sum_eq_multiset_sum, multiset_sum_finset_sum]
    have hterm :
        (∑ i : Fin lam.parts.card,
          (if c i then ({partAt lam i, partAt lam i} : Multiset ℕ) else {2 * partAt lam i}).sum) =
        ∑ i : Fin lam.parts.card, 2 * partAt lam i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact sum_evPartBlock (partAt lam i) (c i)
    rw [hterm, ← Finset.mul_sum, sum_partAt]

/-- The multiset of parts of `evChoice lam c` is the sum over $i$ of $\{\lambda_i, \lambda_i\}$ when
`c i = true` and $\{2\lambda_i\}$ when `c i = false`. -/
@[simp, grind =]
theorem evChoice_parts {n : ℕ} (lam : n.Partition) (c : Fin lam.parts.card → Bool) :
    (evChoice lam c).parts =
      ((Finset.univ : Finset (Fin lam.parts.card)).val.map fun i =>
        if c i then ({partAt lam i, partAt lam i} : Multiset ℕ) else {2 * partAt lam i}).sum := by
  rfl

/-- Unfolding lemma for `evChoice`. -/
theorem evChoice_def {n : ℕ} (lam : n.Partition) (c : Fin lam.parts.card → Bool) :
    evChoice lam c =
      ⟨((Finset.univ : Finset (Fin lam.parts.card)).val.map fun i =>
          if c i then ({partAt lam i, partAt lam i} : Multiset ℕ) else {2 * partAt lam i}).sum,
        fun hi => (evChoice lam c).parts_pos (by rwa [evChoice_parts]),
        by rw [← evChoice_parts]; exact (evChoice lam c).parts_sum⟩ := by
  rfl

/-- The length (number of parts) of `evChoice lam c` sums $2$ for each split part (`c i = true`)
and $1$ for each doubled part (`c i = false`). -/
@[grind =]
theorem card_parts_evChoice {n : ℕ} (lam : n.Partition) (c : Fin lam.parts.card → Bool) :
    (evChoice lam c).parts.card = ∑ i : Fin lam.parts.card, if c i then 2 else 1 := by
  rw [evChoice_parts, ← Finset.sum_eq_multiset_sum, Multiset.card_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases c i <;> simp

/-- Equivalently, the length of `evChoice lam c` equals $\ell(\lambda)$ plus the number of indices
where `c i = true`. -/
theorem card_parts_evChoice_eq_add_card_filter {n : ℕ} (lam : n.Partition)
    (c : Fin lam.parts.card → Bool) :
    (evChoice lam c).parts.card =
      lam.parts.card + (Finset.univ.filter fun i => c i = true).card := by
  rw [card_parts_evChoice]
  have hsplit :
      (∑ i : Fin lam.parts.card, if c i then 2 else 1) =
        ∑ i : Fin lam.parts.card, (1 + if c i = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases c i <;> simp
  rw [hsplit, Finset.sum_add_distrib]
  simp

/-- Amdeberhan's multiset $\mathrm{Ev}(\lambda)$ of $2^{\ell(\lambda)}$ partitions of $2n$, obtained
by mapping `evChoice lam` over all Boolean choice functions on `Fin lam.parts.card`. -/
def ev {n : ℕ} (lam : n.Partition) : Multiset (2 * n).Partition :=
  (Finset.univ : Finset (Fin lam.parts.card → Bool)).val.map (evChoice lam)

/-- Unfolding lemma for `ev`. -/
theorem ev_def {n : ℕ} (lam : n.Partition) :
    ev lam = (Finset.univ : Finset (Fin lam.parts.card → Bool)).val.map (evChoice lam) := by
  rfl

/-- The multiset $\mathrm{Ev}(\lambda)$ has cardinality $2^{\ell(\lambda)}$. -/
@[simp, grind =]
theorem card_ev {n : ℕ} (lam : n.Partition) :
    (ev lam).card = 2 ^ lam.parts.card := by
  simp [ev]

/-- For the empty partition of $0$, $\mathrm{Ev}(\emptyset)$ consists of the single empty partition
of $0$. -/
@[simp, grind =]
theorem ev_zero (lam : (0 : ℕ).Partition) :
    ev lam = {Nat.Partition.indiscrete 0} := by
  have hcard : (ev lam).card = 1 := by
    rw [card_ev, Nat.Partition.partition_zero_parts]
    rfl
  obtain ⟨μ, hμ⟩ := Multiset.card_eq_one.mp hcard
  rw [hμ]
  congr 1
  apply Nat.Partition.ext
  have hsum := μ.parts_sum
  simp only [mul_zero, Multiset.sum_eq_zero_iff] at hsum
  have hzero : μ.parts = 0 :=
    Multiset.eq_zero_of_forall_notMem fun x hx => (μ.parts_pos hx).ne' (hsum x hx)
  rw [hzero, Nat.Partition.partition_zero_parts]

/-! ### Permutation-invariant multiset-parts characterization of $\mathrm{Ev}(\lambda)$ -/

private def evPartsList : List ℕ → Multiset (Multiset ℕ)
  | [] => {0}
  | a :: L => (evPartsList L).map (2 * a ::ₘ ·) + (evPartsList L).map (a ::ₘ a ::ₘ ·)

private theorem evPartsList_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    evPartsList L₁ = evPartsList L₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [evPartsList, ih]
  | swap a b L =>
    simp only [evPartsList, Multiset.map_add, Multiset.map_map, Function.comp_def]
    have h11 :
        (fun s : Multiset ℕ => 2 * b ::ₘ 2 * a ::ₘ s) =
          (fun s : Multiset ℕ => 2 * a ::ₘ 2 * b ::ₘ s) := by
      funext s; exact Multiset.cons_swap (2 * b) (2 * a) s
    have h12 :
        (fun s : Multiset ℕ => 2 * b ::ₘ a ::ₘ a ::ₘ s) =
          (fun s : Multiset ℕ => a ::ₘ a ::ₘ 2 * b ::ₘ s) := by
      funext s
      rw [Multiset.cons_swap (2 * b) a, Multiset.cons_swap (2 * b) a]
    have h21 :
        (fun s : Multiset ℕ => b ::ₘ b ::ₘ 2 * a ::ₘ s) =
          (fun s : Multiset ℕ => 2 * a ::ₘ b ::ₘ b ::ₘ s) := by
      funext s
      rw [Multiset.cons_swap b (2 * a), Multiset.cons_swap b (2 * a)]
    have h22 :
        (fun s : Multiset ℕ => b ::ₘ b ::ₘ a ::ₘ a ::ₘ s) =
          (fun s : Multiset ℕ => a ::ₘ a ::ₘ b ::ₘ b ::ₘ s) := by
      funext s
      calc
        b ::ₘ b ::ₘ a ::ₘ a ::ₘ s = b ::ₘ a ::ₘ b ::ₘ a ::ₘ s := by
          rw [Multiset.cons_swap b a (a ::ₘ s)]
        _ = a ::ₘ b ::ₘ b ::ₘ a ::ₘ s := Multiset.cons_swap b a _
        _ = a ::ₘ b ::ₘ a ::ₘ b ::ₘ s := by rw [Multiset.cons_swap b a s]
        _ = a ::ₘ a ::ₘ b ::ₘ b ::ₘ s := by rw [Multiset.cons_swap b a (b ::ₘ s)]
    rw [h11, h12, h21, h22]
    ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The multiset of part-multisets generated by replacing each element $a$ of a multiset $s$
independently with either $2a$ or two copies $a, a$. -/
def evParts (s : Multiset ℕ) : Multiset (Multiset ℕ) :=
  Quotient.liftOn s evPartsList fun _ _ h => evPartsList_perm h

private theorem evParts_coe (L : List ℕ) : evParts (L : Multiset ℕ) = evPartsList L :=
  rfl

/-- Base case of `evParts`: on the empty multiset $0$, `evParts 0 = {0}`. -/
@[simp, grind =]
theorem evParts_zero : evParts 0 = {0} := by
  rfl

/-- Unfolding characterization of `evParts` on a list-coerced multiset via `evParts_zero` and
`evParts_cons`. -/
theorem evParts_def (s : Multiset ℕ) :
    evParts s =
      Quotient.liftOn s
        (fun L => List.foldr
          (fun a acc => acc.map (2 * a ::ₘ ·) + acc.map (a ::ₘ a ::ₘ ·))
          ({0} : Multiset (Multiset ℕ)) L)
        (fun L₁ L₂ h => by
          have heq : ∀ L : List ℕ,
              List.foldr (fun a acc => acc.map (2 * a ::ₘ ·) + acc.map (a ::ₘ a ::ₘ ·))
                ({0} : Multiset (Multiset ℕ)) L = evPartsList L := by
            intro L
            induction L with
            | nil => rfl
            | cons a L ih => simp [evPartsList, ih]
          rw [heq, heq]
          exact evPartsList_perm h) := by
  induction s using Quotient.inductionOn with
  | h L =>
    change evPartsList L = List.foldr
      (fun a acc => acc.map (2 * a ::ₘ ·) + acc.map (a ::ₘ a ::ₘ ·))
      ({0} : Multiset (Multiset ℕ)) L
    induction L with
    | nil => rfl
    | cons a L ih => simp [evPartsList, ih]

/-- Recursive step of `evParts` on `a ::ₘ s`: each part-multiset in `evParts s` is extended once by
`2 * a` and once by two copies `a, a`. -/
@[simp, grind =]
theorem evParts_cons (a : ℕ) (s : Multiset ℕ) :
    evParts (a ::ₘ s) =
      (evParts s).map (2 * a ::ₘ ·) + (evParts s).map (a ::ₘ a ::ₘ ·) :=
  Quotient.inductionOn s fun _ => rfl

private def evListChoice : (L : List ℕ) → (Fin L.length → Bool) → Multiset ℕ
  | [], _ => 0
  | a :: L, c =>
      (if c 0 then ({a, a} : Multiset ℕ) else {2 * a}) +
        evListChoice L (fun j => c j.succ)

private theorem evListChoice_eq_univ_sum (L : List ℕ) (c : Fin L.length → Bool) :
    evListChoice L c =
      ((Finset.univ : Finset (Fin L.length)).val.map fun i =>
        if c i then ({L[i.1]'i.2, L[i.1]'i.2} : Multiset ℕ) else {2 * L[i.1]'i.2}).sum := by
  induction L with
  | nil => simp [evListChoice]
  | cons a L ih =>
    rw [evListChoice, ih, ← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum]
    exact (Fin.sum_univ_succ fun i : Fin (L.length + 1) =>
      if c i then ({(a :: L)[i.1]'i.2, (a :: L)[i.1]'i.2} : Multiset ℕ)
      else {2 * (a :: L)[i.1]'i.2}).symm

private theorem map_evListChoice_univ (L : List ℕ) :
    (Finset.univ : Finset (Fin L.length → Bool)).val.map (evListChoice L) = evPartsList L := by
  induction L with
  | nil =>
    have hcard : ((Finset.univ : Finset (Fin 0 → Bool)).val.map (evListChoice [])).card = 1 := by
      simp
    obtain ⟨s, hs⟩ := Multiset.card_eq_one.mp hcard
    have hmem : s ∈ (Finset.univ : Finset (Fin 0 → Bool)).val.map (evListChoice []) := by
      rw [hs]; simp
    rw [Multiset.mem_map] at hmem
    obtain ⟨c, -, rfl⟩ := hmem
    rw [hs]
    rfl
  | cons a L ih =>
    let e' : (Bool × (Fin L.length → Bool)) ≃ (Fin (L.length + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨b, g⟩ => by simp
        right_inv := fun f => by ext i; cases i using Fin.cases <;> simp }
    have huniv :
        (Finset.univ : Finset (Fin (L.length + 1) → Bool)).val =
          ((Finset.univ : Finset Bool) ×ˢ
            (Finset.univ : Finset (Fin L.length → Bool))).val.map e'.toEmbedding := by
      rw [← Finset.map_val]
      congr 1
      ext f
      simp
    have hbool : (Finset.univ : Finset Bool).val = false ::ₘ true ::ₘ 0 := by decide
    change (Finset.univ : Finset (Fin (L.length + 1) → Bool)).val.map (evListChoice (a :: L)) =
      (evPartsList L).map (2 * a ::ₘ ·) + (evPartsList L).map (a ::ₘ a ::ₘ ·)
    rw [huniv, Multiset.map_map, Finset.product_val, hbool, Multiset.cons_product,
      Multiset.cons_product, Multiset.zero_product, add_zero, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]
    have hfalse :
        ((evListChoice (a :: L) ∘ ⇑e'.toEmbedding) ∘ Prod.mk false) =
          (fun s : Multiset ℕ => 2 * a ::ₘ s) ∘ evListChoice L := by
      funext g
      simp [e', evListChoice, Multiset.singleton_add]
    have htrue :
        ((evListChoice (a :: L) ∘ ⇑e'.toEmbedding) ∘ Prod.mk true) =
          (fun s : Multiset ℕ => a ::ₘ a ::ₘ s) ∘ evListChoice L := by
      funext g
      simp [e', evListChoice, Multiset.cons_add, Multiset.singleton_add]
    rw [hfalse, htrue, ← Multiset.map_map, ← Multiset.map_map, ih]

/-- Mapping `Nat.Partition.parts` across $\mathrm{Ev}(\lambda)$ produces the permutation-invariant
multiset `evParts lam.parts`. -/
theorem map_parts_ev {n : ℕ} (lam : n.Partition) :
    (ev lam).map Nat.Partition.parts = evParts lam.parts := by
  set L := lam.parts.sort (· ≥ ·)
  have hlen : lam.parts.card = L.length := (Multiset.length_sort (r := (· ≥ ·))).symm
  let castIdx : Fin lam.parts.card ≃ Fin L.length := finCongr hlen
  let castFun : (Fin L.length → Bool) ≃ (Fin lam.parts.card → Bool) :=
    Equiv.arrowCongr castIdx.symm (Equiv.refl Bool)
  have huniv :
      (Finset.univ : Finset (Fin lam.parts.card → Bool)).val =
        (Finset.univ : Finset (Fin L.length → Bool)).val.map castFun.toEmbedding := by
    rw [← Finset.map_val]
    congr 1
    ext f
    simp
  have hcomp :
      ((Nat.Partition.parts ∘ evChoice lam) ∘ ⇑castFun.toEmbedding) = evListChoice L := by
    funext c
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, evChoice_parts,
      evListChoice_eq_univ_sum]
    rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_equiv castIdx (fun _ => by simp) fun i _ => ?_
    simp [castFun, castIdx, partAt, L]
  rw [ev, Multiset.map_map, huniv, Multiset.map_map, hcomp, map_evListChoice_univ,
    ← evParts_coe, Multiset.sort_eq]

private theorem eq_of_map_parts_eq {m : ℕ} {s t : Multiset m.Partition}
    (h : s.map Nat.Partition.parts = t.map Nat.Partition.parts) : s = t :=
  Multiset.map_injective (fun _ _ => Nat.Partition.ext) h

/-- Order-independent recursive decomposition of $\mathrm{Ev}(\lambda)$: whenever $\lambda \vdash n$
has parts `a ::ₘ nu.parts` for $\nu \vdash m$, $\mathrm{Ev}(\lambda)$ splits into the
`2 * a`-prepended and `a, a`-prepended branches of $\mathrm{Ev}(\nu)$. -/
theorem ev_of_parts_cons {n a m : ℕ} (lam : n.Partition) (nu : m.Partition)
    (hparts : lam.parts = a ::ₘ nu.parts) :
    ev lam =
      (ev nu).map
          (consPart (2 * a)
            (by
              have ha := lam.parts_pos (by rw [hparts]; exact Multiset.mem_cons_self a nu.parts)
              omega)
            (by
              have hs := lam.parts_sum
              rw [hparts, Multiset.sum_cons, nu.parts_sum] at hs
              omega)) +
        (ev nu).map (fun μ =>
          consPart a
            (lam.parts_pos (by rw [hparts]; exact Multiset.mem_cons_self a nu.parts))
            (by
              have hs := lam.parts_sum
              rw [hparts, Multiset.sum_cons, nu.parts_sum] at hs
              omega)
            (consPart a
              (lam.parts_pos (by rw [hparts]; exact Multiset.mem_cons_self a nu.parts))
              rfl μ)) := by
  apply eq_of_map_parts_eq
  rw [map_parts_ev, hparts, evParts_cons, ← map_parts_ev, Multiset.map_add]
  congr 1
  · rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro μ _
    simp [consPart_parts]
  · rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro μ _
    simp [consPart_parts]

/-! ### Concrete $\mathrm{Ev}(\lambda)$ benchmark evaluations -/

/-- The partition $\lambda = (3, 2, 1) \vdash 6$. -/
def partition321 : (6 : ℕ).Partition :=
  mkPartition 6 [3, 2, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition321`. -/
theorem partition321_def :
    partition321 = mkPartition 6 [3, 2, 1] (by decide) (by decide) := by
  rfl

/-- Evaluation of $\mathrm{Ev}((3, 2, 1))$ as the sum of the $8$ distinct partitions
$(6,4,2)$, $(6,4,1^2)$, $(6,2^3)$, $(6,2^2,1^2)$, $(4,3^2,2)$, $(4,3^2,1^2)$, $(3^2,2^3)$, and
$(3^2,2^2,1^2)$ of $12$. -/
theorem ev_partition321 :
    ev partition321 =
      {mkPartition 12 [6, 4, 2] (by decide) (by decide)} +
      {mkPartition 12 [6, 4, 1, 1] (by decide) (by decide)} +
      {mkPartition 12 [6, 2, 2, 2] (by decide) (by decide)} +
      {mkPartition 12 [6, 2, 2, 1, 1] (by decide) (by decide)} +
      {mkPartition 12 [4, 3, 3, 2] (by decide) (by decide)} +
      {mkPartition 12 [4, 3, 3, 1, 1] (by decide) (by decide)} +
      {mkPartition 12 [3, 3, 2, 2, 2] (by decide) (by decide)} +
      {mkPartition 12 [3, 3, 2, 2, 1, 1] (by decide) (by decide)} := by
  apply eq_of_map_parts_eq
  rw [map_parts_ev]
  simp only [partition321, mkPartition_parts, Multiset.map_add, Multiset.map_singleton,
    evParts_coe]
  decide

/-- The partition $\lambda = (2, 2, 1, 1) \vdash 6$. -/
def partition2211 : (6 : ℕ).Partition :=
  mkPartition 6 [2, 2, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition2211`. -/
theorem partition2211_def :
    partition2211 = mkPartition 6 [2, 2, 1, 1] (by decide) (by decide) := by
  rfl

/-- Evaluation of $\mathrm{Ev}((2, 2, 1, 1))$ as the $16$-element multiset on the $9$ distinct
partitions of $12$ with multiplicities $1, 2, 2, 2, 2, 1, 4, 1, 1$. -/
theorem ev_partition2211 :
    ev partition2211 =
      Multiset.replicate 1 (mkPartition 12 [4, 4, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 12 [4, 2, 2, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 12 [4, 2, 2, 1, 1, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 12 [4, 4, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 12 [2, 2, 2, 2, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 12 [2, 2, 2, 2, 1, 1, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 4 (mkPartition 12 [4, 2, 2, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 12 [4, 4, 1, 1, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 12 [2, 2, 2, 2, 2, 2] (by decide) (by decide)) := by
  apply eq_of_map_parts_eq
  rw [map_parts_ev]
  simp only [partition2211, mkPartition_parts, Multiset.map_add, Multiset.map_replicate,
    evParts_coe]
  decide

/-- The partition $\lambda = (2, 2, 1) \vdash 5$. -/
def partition221 : (5 : ℕ).Partition :=
  mkPartition 5 [2, 2, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition221`. -/
theorem partition221_def :
    partition221 = mkPartition 5 [2, 2, 1] (by decide) (by decide) := by
  rfl

/-- Evaluation of $\mathrm{Ev}((2, 2, 1))$ as the $8$-element multiset on the $6$ distinct
partitions $(4^2, 2)$, $(4^2, 1^2)$, $(4, 2^3)$ (multiplicity $2$), $(4, 2^2, 1^2)$
(multiplicity $2$), $(2^5)$, and $(2^4, 1^2)$ of $10$. -/
theorem ev_partition221 :
    ev partition221 =
      Multiset.replicate 1 (mkPartition 10 [4, 4, 2] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 10 [4, 4, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 10 [4, 2, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 10 [4, 2, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 10 [2, 2, 2, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide)) := by
  apply eq_of_map_parts_eq
  rw [map_parts_ev]
  simp only [partition221, mkPartition_parts, Multiset.map_add, Multiset.map_replicate,
    evParts_coe]
  decide

/-- The partition $\lambda = (2^3, 1^2) = (2, 2, 2, 1, 1) \vdash 8$. -/
def partition2312 : (8 : ℕ).Partition :=
  mkPartition 8 [2, 2, 2, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition2312`. -/
theorem partition2312_def :
    partition2312 = mkPartition 8 [2, 2, 2, 1, 1] (by decide) (by decide) := by
  rfl

private def mulParts (A B : Multiset (Multiset ℕ)) : Multiset (Multiset ℕ) :=
  A.bind fun u => B.map fun v => u + v

private theorem mulParts_add_left (A₁ A₂ B : Multiset (Multiset ℕ)) :
    mulParts (A₁ + A₂) B = mulParts A₁ B + mulParts A₂ B :=
  Multiset.add_bind A₁ A₂ _

private theorem mulParts_add_right (A B₁ B₂ : Multiset (Multiset ℕ)) :
    mulParts A (B₁ + B₂) = mulParts A B₁ + mulParts A B₂ := by
  simp [mulParts, Multiset.map_add, Multiset.bind_add]

private theorem mulParts_replicate (m n : ℕ) (u v : List ℕ) :
    mulParts (Multiset.replicate m (u : Multiset ℕ)) (Multiset.replicate n (v : Multiset ℕ)) =
      Multiset.replicate (m * n) ((u ++ v : List ℕ) : Multiset ℕ) := by
  induction m with
  | zero => simp [mulParts]
  | succ m ih =>
    rw [Multiset.replicate_succ, mulParts, Multiset.cons_bind, ← mulParts, ih,
      Multiset.map_replicate, Multiset.coe_add, ← Multiset.replicate_add]
    congr 1
    ring

private theorem evParts_add (s t : Multiset ℕ) :
    evParts (s + t) = mulParts (evParts s) (evParts t) := by
  induction s using Multiset.induction_on with
  | empty => simp [mulParts]
  | cons a s ih =>
    rw [Multiset.cons_add, evParts_cons, evParts_cons, ih, mulParts_add_left]
    simp only [mulParts, Multiset.map_bind, Multiset.bind_map]
    congr 1 <;>
    · apply Multiset.bind_congr
      intro u _
      simp [Multiset.map_map, Multiset.cons_add]

private theorem evParts_two_two_two :
    evParts ([2, 2, 2] : List ℕ) =
      Multiset.replicate 1 ([4, 4, 4] : Multiset ℕ) +
      Multiset.replicate 3 ([4, 4, 2, 2] : Multiset ℕ) +
      Multiset.replicate 3 ([4, 2, 2, 2, 2] : Multiset ℕ) +
      Multiset.replicate 1 ([2, 2, 2, 2, 2, 2] : Multiset ℕ) := by
  simp only [evParts_coe]
  decide

private theorem evParts_one_one :
    evParts ([1, 1] : List ℕ) =
      Multiset.replicate 1 ([2, 2] : Multiset ℕ) +
      Multiset.replicate 2 ([2, 1, 1] : Multiset ℕ) +
      Multiset.replicate 1 ([1, 1, 1, 1] : Multiset ℕ) := by
  simp only [evParts_coe]
  decide

/-- Evaluation of $\mathrm{Ev}((2, 2, 2, 1, 1))$ as the $32$-element multiset on the $12$ distinct
partitions of $16$ with multiplicities $1, 2, 1, 3, 6, 3, 3, 6, 3, 1, 2, 1$. -/
theorem ev_partition2312 :
    ev partition2312 =
      Multiset.replicate 1 (mkPartition 16 [4, 4, 4, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 16 [4, 4, 4, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 16 [4, 4, 4, 1, 1, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 3 (mkPartition 16 [4, 4, 2, 2, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 6 (mkPartition 16 [4, 4, 2, 2, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 3 (mkPartition 16 [4, 4, 2, 2, 1, 1, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 3 (mkPartition 16 [4, 2, 2, 2, 2, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 6 (mkPartition 16 [4, 2, 2, 2, 2, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 3 (mkPartition 16 [4, 2, 2, 2, 2, 1, 1, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 1 (mkPartition 16 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)) +
      Multiset.replicate 2 (mkPartition 16 [2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide) (by decide)) +
      Multiset.replicate 1
        (mkPartition 16 [2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide) (by decide)) := by
  apply eq_of_map_parts_eq
  rw [map_parts_ev]
  have hsplit : partition2312.parts = ([2, 2, 2] : List ℕ) + ([1, 1] : List ℕ) := rfl
  rw [hsplit, evParts_add, evParts_two_two_two, evParts_one_one]
  simp only [mulParts_add_left, mulParts_add_right, mulParts_replicate, mkPartition_parts,
    Multiset.map_add, Multiset.map_replicate, List.cons_append, List.nil_append]
  have h1 : 1 * 1 = 1 := rfl
  have h2 : 1 * 2 = 2 := rfl
  have h3 : 3 * 1 = 3 := rfl
  have h6 : 3 * 2 = 6 := rfl
  rw [h1, h2, h3, h6]
  ac_rfl

/-- The partition $\lambda = (2^4, 1^2) = (2, 2, 2, 2, 1, 1) \vdash 10$. -/
def partition2412 : (10 : ℕ).Partition :=
  mkPartition 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition2412`. -/
theorem partition2412_def :
    partition2412 = mkPartition 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide) := by
  rfl

/-- The multiset $\mathrm{Ev}((2^4, 1^2))$ has $2^6 = 64$ partitions of $20$. -/
theorem card_ev_partition2412 : (ev partition2412).card = 64 := by
  rw [card_ev]
  rfl

/-! ### Restricted partition sets $\mathcal{R}_N(m)$ and $\mathcal{R}_N^c(m)$ -/

/-- The finite set $\mathcal{R}_N(m)$ of partitions $\mu \vdash m$ of length $\ell(\mu) \le N$ whose
parts (Young-diagram row lengths) are all even. -/
def evenRowPartitions (m N : ℕ) : Finset m.Partition :=
  Finset.univ.filter fun μ => μ.parts.card ≤ N ∧ ∀ p ∈ μ.parts, Even p

/-- Unfolding lemma for `evenRowPartitions`. -/
theorem evenRowPartitions_def (m N : ℕ) :
    evenRowPartitions m N =
      Finset.univ.filter fun μ => μ.parts.card ≤ N ∧ ∀ p ∈ μ.parts, Even p := by
  rfl

/-- Membership characterization for `evenRowPartitions`. -/
@[simp, grind =]
theorem mem_evenRowPartitions {m N : ℕ} {μ : m.Partition} :
    μ ∈ evenRowPartitions m N ↔ μ.parts.card ≤ N ∧ ∀ p ∈ μ.parts, Even p := by
  simp [evenRowPartitions]

/-- The finite set $\mathcal{R}_N^c(m)$ of partitions $\mu \vdash m$ of length $\ell(\mu) \le N$
whose conjugate parts (Young-diagram column lengths) are all even. -/
def evenColPartitions (m N : ℕ) : Finset m.Partition :=
  Finset.univ.filter fun μ => μ.parts.card ≤ N ∧ ∀ p ∈ μ.conjugate.parts, Even p

/-- Unfolding lemma for `evenColPartitions`. -/
theorem evenColPartitions_def (m N : ℕ) :
    evenColPartitions m N =
      Finset.univ.filter fun μ => μ.parts.card ≤ N ∧ ∀ p ∈ μ.conjugate.parts, Even p := by
  rfl

/-- Membership characterization for `evenColPartitions`. -/
@[simp, grind =]
theorem mem_evenColPartitions {m N : ℕ} {μ : m.Partition} :
    μ ∈ evenColPartitions m N ↔ μ.parts.card ≤ N ∧ ∀ p ∈ μ.conjugate.parts, Even p := by
  simp [evenColPartitions]

/-- The finite set $\mathcal{R}_\infty(m)$ of all partitions $\mu \vdash m$ whose parts (row
lengths) are all even, with no bound on $\ell(\mu)$. -/
def evenRowPartitionsUnbounded (m : ℕ) : Finset m.Partition :=
  Finset.univ.filter fun μ => ∀ p ∈ μ.parts, Even p

/-- Unfolding lemma for `evenRowPartitionsUnbounded`. -/
theorem evenRowPartitionsUnbounded_def (m : ℕ) :
    evenRowPartitionsUnbounded m = Finset.univ.filter fun μ => ∀ p ∈ μ.parts, Even p := by
  rfl

/-- Membership characterization for `evenRowPartitionsUnbounded`. -/
@[simp, grind =]
theorem mem_evenRowPartitionsUnbounded {m : ℕ} {μ : m.Partition} :
    μ ∈ evenRowPartitionsUnbounded m ↔ ∀ p ∈ μ.parts, Even p := by
  simp [evenRowPartitionsUnbounded]

/-- The finite set $\mathcal{R}_\infty^c(m)$ of all partitions $\mu \vdash m$ whose conjugate parts
(column lengths) are all even, with no bound on $\ell(\mu)$. -/
def evenColPartitionsUnbounded (m : ℕ) : Finset m.Partition :=
  Finset.univ.filter fun μ => ∀ p ∈ μ.conjugate.parts, Even p

/-- Unfolding lemma for `evenColPartitionsUnbounded`. -/
theorem evenColPartitionsUnbounded_def (m : ℕ) :
    evenColPartitionsUnbounded m = Finset.univ.filter fun μ => ∀ p ∈ μ.conjugate.parts, Even p := by
  rfl

/-- Membership characterization for `evenColPartitionsUnbounded`. -/
@[simp, grind =]
theorem mem_evenColPartitionsUnbounded {m : ℕ} {μ : m.Partition} :
    μ ∈ evenColPartitionsUnbounded m ↔ ∀ p ∈ μ.conjugate.parts, Even p := by
  simp [evenColPartitionsUnbounded]

/-! ### Young-diagram row/column parity and conjugation equivalences -/

/-- Every part of $\mu \vdash m$ is even if and only if every row length of the Young diagram of
$\mu$ is even. -/
theorem forall_mem_parts_even_iff_forall_rowLen_even {m : ℕ} (μ : m.Partition) :
    (∀ p ∈ μ.parts, Even p) ↔ ∀ i : ℕ, Even ((YoungDiagram.ofPartition μ).rowLen i) := by
  constructor
  · intro h i
    rw [YoungDiagram.rowLen_ofPartition]
    rcases lt_or_ge i (μ.parts.sort (· ≥ ·)).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ hi]
      exact Even.zero
  · intro h p hp
    rw [← Multiset.mem_sort (· ≥ ·)] at hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hrow := h i
    rwa [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hi] at hrow

/-- Every part of the conjugate partition $\mu'$ is even if and only if every column length of the
Young diagram of $\mu$ is even. -/
theorem forall_mem_conjugate_parts_even_iff_forall_colLen_even {m : ℕ} (μ : m.Partition) :
    (∀ p ∈ μ.conjugate.parts, Even p) ↔ ∀ j : ℕ, Even ((YoungDiagram.ofPartition μ).colLen j) := by
  rw [forall_mem_parts_even_iff_forall_rowLen_even μ.conjugate]
  simp [YoungDiagram.ofPartition_conjugate]

/-- Conjugation exchanges $\mathcal{R}_\infty^c(m)$ with $\mathcal{R}_\infty(m)$. -/
@[grind =]
theorem conjugate_mem_evenColPartitionsUnbounded_iff {m : ℕ} (μ : m.Partition) :
    μ.conjugate ∈ evenColPartitionsUnbounded m ↔ μ ∈ evenRowPartitionsUnbounded m := by
  simp

/-- Conjugation exchanges $\mathcal{R}_\infty(m)$ with $\mathcal{R}_\infty^c(m)$. -/
@[grind =]
theorem conjugate_mem_evenRowPartitionsUnbounded_iff {m : ℕ} (μ : m.Partition) :
    μ.conjugate ∈ evenRowPartitionsUnbounded m ↔ μ ∈ evenColPartitionsUnbounded m := by
  simp

/-- For $\mu \vdash m$, the conjugate $\mu'$ belongs to $\mathcal{R}_N^c(m)$ if and only if
$\mu \in \mathcal{R}_\infty(m)$ and the largest part $\mu_1$ (`rowLen 0`) is at most $N$. -/
theorem conjugate_mem_evenColPartitions_iff {m N : ℕ} (μ : m.Partition) :
    μ.conjugate ∈ evenColPartitions m N ↔
      μ ∈ evenRowPartitionsUnbounded m ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ N := by
  rw [mem_evenColPartitions, mem_evenRowPartitionsUnbounded, Nat.Partition.conjugate_conjugate,
    ← YoungDiagram.colLen_zero_ofPartition μ.conjugate, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_transpose]
  exact and_comm

/-! ### Length bounds, stabilization, and small-$N$ evaluations -/

/-- Any partition $\mu \in \mathcal{R}_\infty(2n)$ into positive even parts has length
$\ell(\mu) \le n$. -/
theorem card_parts_le_of_mem_evenRowPartitionsUnbounded {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ ∈ evenRowPartitionsUnbounded (2 * n)) :
    μ.parts.card ≤ n := by
  rw [mem_evenRowPartitionsUnbounded] at hμ
  have hge : ∀ p ∈ μ.parts, 2 ≤ p := by
    intro p hp
    have hpos := μ.parts_pos hp
    obtain ⟨k, rfl⟩ := hμ p hp
    omega
  have hnsmul : μ.parts.card • 2 ≤ μ.parts.sum := Multiset.card_nsmul_le_sum hge
  rw [μ.parts_sum, smul_eq_mul] at hnsmul
  omega

/-- Whenever $n \le N$, the length restriction $\ell(\mu) \le N$ in $\mathcal{R}_N(2n)$ is automatic
and $\mathcal{R}_N(2n) = \mathcal{R}_\infty(2n)$. -/
theorem evenRowPartitions_two_mul_eq_unbounded_of_le {n N : ℕ} (h : n ≤ N) :
    evenRowPartitions (2 * n) N = evenRowPartitionsUnbounded (2 * n) := by
  ext μ
  simp only [mem_evenRowPartitions, mem_evenRowPartitionsUnbounded, and_iff_right_iff_imp]
  intro hμ
  exact (card_parts_le_of_mem_evenRowPartitionsUnbounded
    (mem_evenRowPartitionsUnbounded.mpr hμ)).trans h

/-- Whenever $m \le N$, every partition of $m$ has length at most $N$, so
$\mathcal{R}_N(m) = \mathcal{R}_\infty(m)$. -/
theorem evenRowPartitions_eq_unbounded_of_le {m N : ℕ} (h : m ≤ N) :
    evenRowPartitions m N = evenRowPartitionsUnbounded m := by
  ext μ
  simp only [mem_evenRowPartitions, mem_evenRowPartitionsUnbounded, and_iff_right_iff_imp]
  intro _
  exact μ.card_parts_le.trans h

/-- Whenever $m \le N$, every partition of $m$ has length at most $N$, so
$\mathcal{R}_N^c(m) = \mathcal{R}_\infty^c(m)$. -/
theorem evenColPartitions_eq_unbounded_of_le {m N : ℕ} (h : m ≤ N) :
    evenColPartitions m N = evenColPartitionsUnbounded m := by
  ext μ
  simp only [mem_evenColPartitions, mem_evenColPartitionsUnbounded, and_iff_right_iff_imp]
  intro _
  exact μ.card_parts_le.trans h

/-- For $m > 0$, no partition of $m$ has $0$ parts, so $\mathcal{R}_0^c(m) = \emptyset$. -/
theorem evenColPartitions_zero_right {m : ℕ} (hm : 0 < m) :
    evenColPartitions m 0 = ∅ := by
  ext μ
  simp only [mem_evenColPartitions, Finset.notMem_empty, iff_false, not_and]
  intro hcard _
  have hzero : μ.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  have hsum := μ.parts_sum
  rw [hzero, Multiset.sum_zero] at hsum
  omega

/-- For $n > 0$, the only partition of $2n$ of length at most $1$ with even parts is the single-row
partition $(2n)$. -/
theorem evenRowPartitions_two_mul_one_right {n : ℕ} (hn : 0 < n) :
    evenRowPartitions (2 * n) 1 = {Nat.Partition.indiscrete (2 * n)} := by
  ext μ
  rw [mem_evenRowPartitions, Finset.mem_singleton]
  have h2n : 2 * n ≠ 0 := by omega
  constructor
  · rintro ⟨hle, -⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hzero : μ.parts = 0 := Multiset.card_eq_zero.mp h0
      have hsum := μ.parts_sum
      rw [hzero, Multiset.sum_zero] at hsum
      omega
    · obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp h1
      have hsum := μ.parts_sum
      rw [hp, Multiset.sum_singleton] at hsum
      apply Nat.Partition.ext
      rw [hp, hsum, Nat.Partition.indiscrete_parts h2n]
  · rintro rfl
    rw [Nat.Partition.indiscrete_parts h2n]
    refine ⟨by simp, ?_⟩
    intro p hp
    rw [Multiset.mem_singleton] at hp
    subst hp
    exact even_two_mul n

end Papers.arxiv_2410_04644
