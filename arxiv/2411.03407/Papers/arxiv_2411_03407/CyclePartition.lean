module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v3),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2411_03407.CycleInequality

/-!
# Induced Cycle Partitions and Cycle-Edge Count Identity

Formalization of the cycle partition $\Pi^{\mathrm{cyc}}$ induced by a vertex partition $\Pi$ of
$\mathbb{Z}_k$, its cyclic-interval structure, and the cycle-edge count identity:

- **Induced cycle partition**: `cyclePartitionGraph`, `inducedCyclePartition`,
  `mem_part_inducedCyclePartition_iff`, `exists_mem_inducedCyclePartition_iff`,
  `inSamePart_of_reachable`, `injOn_add_natCast_range`.
- **Indiscrete-partition counterexample**: `sum_partitionVec_cycleEdge_indiscrete`,
  `card_parts_inducedCyclePartition_indiscrete`, and `cycleEdges_indiscrete_counterexample`.
- **Cyclic-interval decomposition and cycle-edge count identity**:
  `inducedCyclePartition_part_eq_cyclicInterval`, `inducedCyclePartition_part_subset_unique_part`,
  `part_subset_of_mem_part`, `inducedCyclePartition_not_adj_of_ne_of_subset`,
  `card_cycleEdges_eq_sub_card_parts`, and `sum_partitionVec_cycleEdge_eq_sub_card_parts`.

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v3`, Section 4):
  definition of the induced cycle partition $\Pi^{\mathrm{cyc}}$.
- `sections/appendix.tex` (`arXiv:2411.03407v3`, Appendix A.2,
  `\eqref{eq:cycle_edges}`): cycle-edge count identity
  $\sum_{i \in \mathbb{Z}_k} x^\Pi_{\{i,i+1\}} = k - \lvert \Pi^{\mathrm{cyc}} \rvert$.

## Formalization notes

- In `sections/appendix.tex` (Appendix A.2,
  Eq. (12), `eq:cycle_edges`), the identity
  $\sum_{i \in \mathbb{Z}_k} x^\Pi_{\{i,i+1\}} = k - \lvert \Pi^{\mathrm{cyc}} \rvert$
  is stated without excluding the indiscrete partition $\Pi = \{\mathbb{Z}_k\}$ for $k \ge 3$.
  For the indiscrete partition, all $k$ cycle edges have $x^\Pi_{\{i,i+1\}} = 1$ while
  $\lvert \Pi^{\mathrm{cyc}} \rvert = 1$ (`cycleEdges_indiscrete_counterexample`). The repaired
  identity holds for every partition $\Pi \ne \{\mathbb{Z}_k\}$
  (`sum_partitionVec_cycleEdge_eq_sub_card_parts`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Induced cycle partition $\Pi^{\mathrm{cyc}}$ -/

section CyclePartition

/-- The cycle subgraph on $\mathbb{Z}_k$ whose edges are the cycle edges $\{i, i+1\}$ whose
endpoints lie in the same part of $P$. -/
def cyclePartitionGraph {k : ℕ} (hk : 2 ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) : SimpleGraph (ZMod k) where
  Adj i j := (j = i + 1 ∨ i = j + 1) ∧ inSamePart P (zmodFin hk i) (zmodFin hk j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun i h ↦ by
    rcases h.1 with h1 | h1
    · exact one_ne_zero_zmod hk (add_eq_left.mp h1.symm)
    · exact one_ne_zero_zmod hk (add_eq_left.mp h1.symm)⟩

/-- Adjacency characterization in `cyclePartitionGraph`. -/
@[simp, grind =] theorem cyclePartitionGraph_adj {k : ℕ} (hk : 2 ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) (i j : ZMod k) :
    (cyclePartitionGraph hk P).Adj i j ↔
      (j = i + 1 ∨ i = j + 1) ∧ inSamePart P (zmodFin hk i) (zmodFin hk j) := Iff.rfl

/-- The cycle partition $\Pi^{\mathrm{cyc}}$ of $\mathbb{Z}_k$ induced by a partition $P$ of
`Fin k`, defined as the vertex sets of the connected components of `cyclePartitionGraph hk P`. -/
noncomputable def inducedCyclePartition {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    Finpartition (Finset.univ : Finset (ZMod k)) := by
  classical
  exact Finpartition.ofSetoid (cyclePartitionGraph hk P).reachableSetoid

/-- Membership in `(inducedCyclePartition hk P).part i` is equivalent to reachability from `i` in
`cyclePartitionGraph hk P`. -/
theorem mem_part_inducedCyclePartition_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) (i j : ZMod k) :
    j ∈ (inducedCyclePartition hk P).part i ↔ (cyclePartitionGraph hk P).Reachable i j := by
  classical
  change j ∈ (Finpartition.ofSetoid (cyclePartitionGraph hk P).reachableSetoid).part i ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel]; rfl

/-- Two vertices lie in the same part of `inducedCyclePartition hk P` if and only if they are
reachable in `cyclePartitionGraph hk P`. -/
theorem exists_mem_inducedCyclePartition_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) (i j : ZMod k) :
    (∃ U ∈ (inducedCyclePartition hk P).parts, i ∈ U ∧ j ∈ U) ↔
      (cyclePartitionGraph hk P).Reachable i j := by
  rw [← (inducedCyclePartition hk P).mem_part_iff_exists]
  exact mem_part_inducedCyclePartition_iff hk P j i |>.trans SimpleGraph.reachable_comm

/-- Reachable vertices in `cyclePartitionGraph hk P` lie in the same part of $P$. -/
theorem inSamePart_of_reachable {k : ℕ} (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))} {i j : ZMod k}
    (hreach : (cyclePartitionGraph hk P).Reachable i j) :
    inSamePart P (zmodFin hk i) (zmodFin hk j) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact inSamePart_self P _
  | @cons u v _ huv _ ih => exact ((cyclePartitionGraph_adj hk P u v).mp huv).2.trans ih

/-- Shifting a base element `a : ZMod k` by `0, ..., m - 1` is injective whenever `m ≤ k`. -/
theorem injOn_add_natCast_range {k m : ℕ} (hmk : m ≤ k) (a : ZMod k) :
    Set.InjOn (fun r : ℕ ↦ a + (r : ZMod k)) (Finset.range m) := by
  intro r₁ hr₁ r₂ hr₂ h
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have hval := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval

/-! ### 2. Indiscrete-partition counterexample to the unguarded cycle-edge count identity -/

/-- On the indiscrete partition for $k \ge 3$, all $k$ cycle edges have value `1`. -/
theorem sum_partitionVec_cycleEdge_indiscrete {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ∑ i : ZMod k,
        partitionVec (Finpartition.indiscrete
          (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset (Fin k)) ≠ ⊥))
          (cycleEdge (by omega : 2 ≤ k) i) =
      (k : ℝ) := by
  let P : Finpartition (Finset.univ : Finset (Fin k)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hmem : (Finset.univ : Finset (Fin k)) ∈ P.parts :=
    Finpartition.indiscrete_parts (Finset.univ_nonempty.ne_empty :
      (Finset.univ : Finset (Fin k)) ≠ ⊥) ▸ Finset.mem_singleton_self _
  have hterm : ∀ i : ZMod k, partitionVec P (cycleEdge (by omega : 2 ≤ k) i) = 1 := fun i ↦ by
    simp only [cycleEdge_def, chordEdge_def, partitionVec_edgePair]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨Finset.univ, hmem, Finset.mem_univ _, Finset.mem_univ _⟩)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]

/-- On the indiscrete partition, `inducedCyclePartition` has `1` part. -/
theorem card_parts_inducedCyclePartition_indiscrete {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    (inducedCyclePartition hk
      (Finpartition.indiscrete
        (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset (Fin k)) ≠ ⊥))).parts.card = 1 := by
  let P : Finpartition (Finset.univ : Finset (Fin k)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hmem_univ : (Finset.univ : Finset (Fin k)) ∈ P.parts :=
    Finpartition.indiscrete_parts (Finset.univ_nonempty.ne_empty :
      (Finset.univ : Finset (Fin k)) ≠ ⊥) ▸ Finset.mem_singleton_self _
  have hreach_nat : ∀ n : ℕ, (cyclePartitionGraph hk P).Reachable 0 (n : ZMod k) := fun n ↦ by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      exact ih.trans (SimpleGraph.Adj.reachable ((cyclePartitionGraph_adj hk P _ _).mpr
        ⟨Or.inl (by push_cast; rfl),
          ⟨Finset.univ, hmem_univ, Finset.mem_univ _, Finset.mem_univ _⟩⟩))
  have hpart0 : (inducedCyclePartition hk P).part 0 = Finset.univ := by
    ext x; simp only [mem_part_inducedCyclePartition_iff, Finset.mem_univ, iff_true]
    rw [← ZMod.natCast_zmod_val x]; exact hreach_nat x.val
  have hparts : (inducedCyclePartition hk P).parts = {Finset.univ} := by
    ext U; rw [Finset.mem_singleton]
    refine ⟨fun hU ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨x, hx⟩ := (inducedCyclePartition hk P).nonempty_of_mem_parts hU
      have hx0 : x ∈ (inducedCyclePartition hk P).part 0 := by rw [hpart0]; exact Finset.mem_univ x
      exact ((inducedCyclePartition hk P).eq_of_mem_parts hU
        ((inducedCyclePartition hk P).part_mem.mpr (Finset.mem_univ 0)) hx hx0).trans hpart0
    · have hmem := (inducedCyclePartition hk P).part_mem.mpr (Finset.mem_univ 0)
      rw [hpart0] at hmem; exact h ▸ hmem
  rw [hparts, Finset.card_singleton]

/-- Counterexample to the unguarded cycle-edge count identity `\eqref{eq:cycle_edges}` in
Appendix A.2 on the indiscrete partition for any $k \ge 3$. -/
theorem cycleEdges_indiscrete_counterexample {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    let P : Finpartition (Finset.univ : Finset (Fin k)) :=
      Finpartition.indiscrete Finset.univ_nonempty.ne_empty
    ∑ i : ZMod k, partitionVec P (cycleEdge (by omega : 2 ≤ k) i) = (k : ℝ) ∧
      (k : ℝ) - ((inducedCyclePartition (by omega : 2 ≤ k) P).parts.card : ℝ) = (k : ℝ) - 1 ∧
      (k : ℝ) - ((inducedCyclePartition (by omega : 2 ≤ k) P).parts.card : ℝ) ≠
        ∑ i : ZMod k, partitionVec P (cycleEdge (by omega : 2 ≤ k) i) := by
  dsimp only
  rw [sum_partitionVec_cycleEdge_indiscrete hk,
    card_parts_inducedCyclePartition_indiscrete (by omega : 2 ≤ k)]
  refine ⟨rfl, by norm_num, ?_⟩
  intro h; have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one; linarith

/-! ### 3. Cyclic-interval structure and repaired cycle-edge count identity -/

private lemma exists_not_inSamePart_cycleEdge {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty) :
    ∃ i₀ : ZMod k, ¬ inSamePart P (zmodFin hk i₀) (zmodFin hk (i₀ + 1)) := by
  by_contra hall; push Not at hall
  have hsame_nat : ∀ n : ℕ, inSamePart P (zmodFin hk 0) (zmodFin hk (n : ZMod k)) := fun n ↦ by
    induction n with
    | zero => rw [Nat.cast_zero]; exact inSamePart_self P (zmodFin hk 0)
    | succ n ih => exact ih.trans (by simpa [Nat.cast_add, Nat.cast_one] using hall (n : ZMod k))
  have huniv : P.part (zmodFin hk 0) = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true]
    rw [P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ (zmodFin hk 0))]
    have h0x := hsame_nat ((zmodFin hk).symm x).val
    rw [ZMod.natCast_zmod_val, zmodFin_apply_symm] at h0x
    exact (inSamePart_iff_part_eq P _ _).mp h0x |>.symm
  apply hP; ext U; rw [Finpartition.indiscrete_parts, Finset.mem_singleton]
  refine ⟨fun hU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hU
    have hx0 : x ∈ P.part (zmodFin hk 0) := by rw [huniv]; exact Finset.mem_univ x
    exact (P.eq_of_mem_parts hU (P.part_mem.mpr (Finset.mem_univ _)) hx hx0).trans huniv
  · have hmem := P.part_mem.mpr (Finset.mem_univ (zmodFin hk 0))
    rw [huniv] at hmem; exact h ▸ hmem

private lemma path_reachable_of_forall {k : ℕ} (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))} (s₀ : ZMod k) (a d : ℕ)
    (hall : ∀ t : ℕ, a ≤ t → t < a + d →
      inSamePart P (zmodFin hk (s₀ + (t : ZMod k)))
        (zmodFin hk (s₀ + ((t + 1 : ℕ) : ZMod k)))) :
    (cyclePartitionGraph hk P).Reachable
      (s₀ + (a : ZMod k)) (s₀ + ((a + d : ℕ) : ZMod k)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih fun t hat htd ↦ hall t hat (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    refine (cyclePartitionGraph_adj hk P _ _).mpr ⟨Or.inl (by push_cast; ring), ?_⟩
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hall (a + d) (by omega) (by omega)

private lemma path_reachable_iff {k : ℕ} (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    {i₀ : ZMod k} (hi₀ : ¬ inSamePart P (zmodFin hk i₀) (zmodFin hk (i₀ + 1)))
    {a b : ℕ} (hab : a ≤ b) (hbk : b < k) :
    (cyclePartitionGraph hk P).Reachable
        (i₀ + 1 + (a : ZMod k)) (i₀ + 1 + (b : ZMod k)) ↔
      ∀ t : ℕ, a ≤ t → t < b →
        inSamePart P (zmodFin hk (i₀ + 1 + (t : ZMod k)))
          (zmodFin hk (i₀ + 1 + ((t + 1 : ℕ) : ZMod k))) := by
  let s₀ : ZMod k := i₀ + 1
  constructor
  · intro hreach t hat htb; by_contra hnt
    let L : Finset (ZMod k) := (Finset.range (t + 1)).image fun m : ℕ ↦ s₀ + (m : ZMod k)
    have hclosed : ∀ x y : ZMod k, x ∈ L → (cyclePartitionGraph hk P).Adj x y → y ∈ L := by
      intro x y hxL hadj; rw [Finset.mem_image] at hxL ⊢
      obtain ⟨m, hm, rfl⟩ := hxL; rw [Finset.mem_range] at hm
      rcases (cyclePartitionGraph_adj hk P _ _).mp hadj with ⟨rfl | hxy, hsame⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
        · exact ⟨m + 1, Finset.mem_range.mpr (by omega), by push_cast; ring⟩
        · exact False.elim (hnt (by simpa [s₀, Nat.cast_add, Nat.cast_one, add_assoc] using hsame))
      · rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exfalso
          have hy_eq : y = i₀ := by
            have h1 : s₀ + ((0 : ℕ) : ZMod k) = y + 1 := hxy
            rw [Nat.cast_zero, add_zero] at h1; exact (add_right_cancel h1).symm
          rw [hy_eq, Nat.cast_zero, add_zero] at hsame; exact hi₀ hsame.symm
        · refine ⟨m - 1, Finset.mem_range.mpr (by omega), add_right_cancel (b := (1 : ZMod k)) ?_⟩
          calc s₀ + ((m - 1 : ℕ) : ZMod k) + 1 = s₀ + ((m - 1 + 1 : ℕ) : ZMod k) := by
                push_cast; ring
            _ = s₀ + (m : ZMod k) := by rw [Nat.sub_add_cancel hmpos]
            _ = y + 1 := hxy
    have hwalk : ∀ {u v : ZMod k}, (cyclePartitionGraph hk P).Walk u v → u ∈ L → v ∈ L := by
      intro u v w hu; induction w with
      | nil => exact hu
      | @cons u v _ huv _ ih => exact ih (hclosed u v hu huv)
    obtain ⟨w⟩ := hreach
    have hbL := hwalk w (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    rw [Finset.mem_image] at hbL; obtain ⟨m, hm, hbm⟩ := hbL; rw [Finset.mem_range] at hm
    have hmeq : m = b := injOn_add_natCast_range (le_refl k) s₀
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr hbk) hbm
    omega
  · intro hall; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact path_reachable_of_forall hk s₀ a d hall

/-- When $P$ is not the indiscrete partition, every part $U$ of `inducedCyclePartition hk P` is a
contiguous cyclic interval $\{a, a+1, \dots, a + \lvert U \rvert - 1\}$ with
$1 \le \lvert U \rvert < k$. -/
theorem inducedCyclePartition_part_eq_cyclicInterval {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty)
    {U : Finset (ZMod k)} (hU : U ∈ (inducedCyclePartition hk P).parts) :
    ∃ a : ZMod k,
      U = (Finset.range U.card).image (fun r : ℕ ↦ a + (r : ZMod k)) ∧
      1 ≤ U.card ∧ U.card < k := by
  obtain ⟨i₀, hi₀⟩ := exists_not_inSamePart_cycleEdge hk hP
  let s₀ : ZMod k := i₀ + 1
  obtain ⟨x₀, hx₀⟩ := (inducedCyclePartition hk P).nonempty_of_mem_parts hU
  have hU_iff : ∀ y : ZMod k, y ∈ U ↔ (cyclePartitionGraph hk P).Reachable x₀ y := fun y ↦ by
    rw [← (inducedCyclePartition hk P).part_eq_of_mem hU hx₀, mem_part_inducedCyclePartition_iff]
  let T : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ s₀ + (t.val : ZMod k) ∈ U
  have hTne : T.Nonempty :=
    ⟨zmodFin hk (x₀ - s₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx₀⟩⟩
  let l := T.min' hTne
  let u := T.max' hTne
  have hlu : l ≤ u := Finset.min'_le T u (Finset.max'_mem T hTne)
  have hlU : s₀ + (l.val : ZMod k) ∈ U := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
  have huU : s₀ + (u.val : ZMod k) ∈ U := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
  have hadj_lu := (path_reachable_iff hk hi₀ hlu u.isLt).mp
    (((hU_iff _).mp hlU).symm.trans ((hU_iff _).mp huU))
  have hT_eq : T = Finset.Icc l u := by
    ext t; rw [Finset.mem_Icc]
    exact ⟨fun ht ↦ ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩, fun ⟨hlt, htu⟩ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU_iff _).mpr (((hU_iff _).mp hlU).trans
        ((path_reachable_iff hk hi₀ hlt t.isLt).mpr fun m hlm hmt ↦
          hadj_lu m hlm (lt_of_lt_of_le hmt htu)))⟩⟩
  have hcardU : U.card = u.val - l.val + 1 := by
    have hinj : Function.Injective (fun t : Fin k ↦ s₀ + (t.val : ZMod k)) :=
      fun t₁ t₂ h ↦ Fin.ext (injOn_add_natCast_range (le_refl k) s₀
        (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) h)
    have hU_img : U = T.image (fun t : Fin k ↦ s₀ + (t.val : ZMod k)) := by
      ext y; rw [Finset.mem_image]
      exact ⟨fun hy ↦ ⟨zmodFin hk (y - s₀),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩,
        fun ⟨t, ht, hty⟩ ↦ hty ▸ (Finset.mem_filter.mp ht).2⟩
    rw [hU_img, Finset.card_image_of_injective T hinj, hT_eq, Fin.card_Icc]; omega
  have hU_lt : U.card < k := by
    by_contra hge
    have hle : U.card ≤ k := by simpa using (Finset.card_le_univ U)
    have hl0 : l.val = 0 := by omega
    have hu_k : u.val = k - 1 := by omega
    have hi0_eq : s₀ + ((k - 1 : ℕ) : ZMod k) = i₀ := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; simp [s₀]
    exact hi₀ (inSamePart_of_reachable hk
      (((hU_iff i₀).mp (by simpa [hu_k, hi0_eq] using huU)).symm.trans
        ((hU_iff s₀).mp (by simpa [hl0] using hlU))))
  refine ⟨s₀ + (l.val : ZMod k), ?_, by omega, hU_lt⟩
  ext y; rw [Finset.mem_image]
  refine ⟨fun hy ↦ ?_, fun ⟨r, hr, hxy⟩ ↦ ?_⟩
  · let t : Fin k := zmodFin hk (y - s₀)
    have hty : s₀ + (t.val : ZMod k) = y := by simp [t]
    have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty ▸ hy⟩
    rw [hT_eq, Finset.mem_Icc] at htT
    exact ⟨t.val - l.val, Finset.mem_range.mpr (by omega),
      by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' htT.1, hty]⟩
  · rw [Finset.mem_range] at hr
    have htT : (⟨l.val + r, by omega⟩ : Fin k) ∈ T := hT_eq ▸ Finset.mem_Icc.mpr
      ⟨by change l.val ≤ l.val + r; omega, by change l.val + r ≤ u.val; omega⟩
    rw [← hxy]; simpa [Nat.cast_add, add_assoc] using (Finset.mem_filter.mp htT).2

/-- Every part $U$ of `inducedCyclePartition hk P` is contained in a unique part of $P$ (under
the bijection `(zmodFin hk).symm`). -/
theorem inducedCyclePartition_part_subset_unique_part {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k)))
    {U : Finset (ZMod k)} (hU : U ∈ (inducedCyclePartition hk P).parts) :
    ∃! V ∈ P.parts, U ⊆ V.image (zmodFin hk).symm := by
  obtain ⟨x₀, hx₀⟩ := (inducedCyclePartition hk P).nonempty_of_mem_parts hU
  let V := P.part (zmodFin hk x₀)
  have hsub : U ⊆ V.image (zmodFin hk).symm := fun y hy ↦ by
    have hreach : (cyclePartitionGraph hk P).Reachable x₀ y := by
      rw [← mem_part_inducedCyclePartition_iff hk P x₀ y,
        (inducedCyclePartition hk P).part_eq_of_mem hU hx₀]
      exact hy
    have hsame := (inSamePart_iff_part_eq P _ _).mp (inSamePart_of_reachable hk hreach)
    exact Finset.mem_image.mpr ⟨zmodFin hk y,
      by change zmodFin hk y ∈ P.part (zmodFin hk x₀); rw [hsame]
         exact P.mem_part (Finset.mem_univ _),
      (zmodFin hk).symm_apply_apply y⟩
  refine ⟨V, ⟨P.part_mem.mpr (Finset.mem_univ _), hsub⟩, fun W ⟨hW, hsubW⟩ ↦ ?_⟩
  obtain ⟨z, hzV, hzx₀⟩ := Finset.mem_image.mp (hsub hx₀)
  obtain ⟨w, hwW, hwx₀⟩ := Finset.mem_image.mp (hsubW hx₀)
  exact P.eq_of_mem_parts hW (P.part_mem.mpr (Finset.mem_univ _))
    ((zmodFin hk).symm.injective (hzx₀.trans hwx₀.symm) ▸ hwW) hzV

/-- If vertex `x` lies in `V ∈ P.parts`, then the induced cycle part of `x` is a subset of
`V.image (zmodFin hk).symm`. -/
theorem part_subset_of_mem_part {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    {V : Finset (Fin k)} (hV : V ∈ P.parts) {x : ZMod k} (hxV : zmodFin hk x ∈ V) :
    (inducedCyclePartition hk P).part x ⊆ V.image (zmodFin hk).symm := by
  obtain ⟨W, ⟨hW, hsub⟩, _⟩ := inducedCyclePartition_part_subset_unique_part hk P
    ((inducedCyclePartition hk P).part_mem.mpr (Finset.mem_univ x))
  obtain ⟨w, hwW, hwx⟩ :=
    Finset.mem_image.mp (hsub ((inducedCyclePartition hk P).mem_part (Finset.mem_univ x)))
  rwa [P.eq_of_mem_parts hW hV hwW ((by rw [← hwx, zmodFin_apply_symm] : zmodFin hk x = w) ▸ hxV)]
    at hsub

/-- Distinct parts $U_1 \ne U_2$ of `inducedCyclePartition hk P` contained in the same part of $P$
cannot contain adjacent vertices $x$ and $x + 1$. -/
theorem inducedCyclePartition_not_adj_of_ne_of_subset {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k)))
    {V : Finset (Fin k)} (hV : V ∈ P.parts)
    {U₁ U₂ : Finset (ZMod k)} (hU₁ : U₁ ∈ (inducedCyclePartition hk P).parts)
    (hU₂ : U₂ ∈ (inducedCyclePartition hk P).parts) (hne : U₁ ≠ U₂)
    (hsub₁ : U₁ ⊆ V.image (zmodFin hk).symm) (hsub₂ : U₂ ⊆ V.image (zmodFin hk).symm)
    {x : ZMod k} (hx₁ : x ∈ U₁) :
    x + 1 ∉ U₂ := by
  intro hx₂
  obtain ⟨a, haV, hax⟩ := Finset.mem_image.mp (hsub₁ hx₁)
  obtain ⟨b, hbV, hbx⟩ := Finset.mem_image.mp (hsub₂ hx₂)
  have hsame : inSamePart P (zmodFin hk x) (zmodFin hk (x + 1)) :=
    ⟨V, hV, (by rw [← hax, zmodFin_apply_symm]; exact haV),
      (by rw [← hbx, zmodFin_apply_symm]; exact hbV)⟩
  have hmem : x + 1 ∈ (inducedCyclePartition hk P).part x :=
    (mem_part_inducedCyclePartition_iff hk P x (x + 1)).mpr
      (SimpleGraph.Adj.reachable ((cyclePartitionGraph_adj hk P x (x + 1)).mpr ⟨Or.inl rfl, hsame⟩))
  rw [(inducedCyclePartition hk P).part_eq_of_mem hU₁ hx₁] at hmem
  exact hne ((inducedCyclePartition hk P).eq_of_mem_parts hU₁ hU₂ hmem hx₂)

/-- Repaired cycle-edge count identity (natural-number form): for every partition $P$ other than
the indiscrete partition, the number of cycle edges $\{i, i+1\}$ inside $P$ equals
$k - \lvert \Pi^{\mathrm{cyc}} \rvert$. -/
theorem card_cycleEdges_eq_sub_card_parts {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty) :
    (Finset.univ.filter fun i : ZMod k ↦
      inSamePart P (zmodFin hk i) (zmodFin hk (i + 1))).card =
      k - (inducedCyclePartition hk P).parts.card := by
  let Pcyc := inducedCyclePartition hk P
  have hbi :
      (Finset.univ.filter fun i : ZMod k ↦
        inSamePart P (zmodFin hk i) (zmodFin hk (i + 1))) =
      Pcyc.parts.biUnion fun U ↦ U.filter fun i : ZMod k ↦ i + 1 ∈ U := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hsame ↦ (exists_mem_inducedCyclePartition_iff hk P i (i + 1)).mpr
      (SimpleGraph.Adj.reachable
        ((cyclePartitionGraph_adj hk P i (i + 1)).mpr ⟨Or.inl rfl, hsame⟩)),
      fun ⟨U, hU, hi1, hi2⟩ ↦ inSamePart_of_reachable hk
        ((exists_mem_inducedCyclePartition_iff hk P i (i + 1)).mp ⟨U, hU, hi1, hi2⟩)⟩
  rw [hbi, Finset.card_biUnion (t := fun U : Finset (ZMod k) ↦
    U.filter fun i : ZMod k ↦ i + 1 ∈ U)]
  · have hpart_card : ∀ U ∈ Pcyc.parts,
        (U.filter fun i : ZMod k ↦ i + 1 ∈ U).card = U.card - 1 := by
      intro U hU
      obtain ⟨a, haU, h1U, hUk⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP hU
      have hfilt : (U.filter fun i : ZMod k ↦ i + 1 ∈ U) =
          (Finset.range (U.card - 1)).image (fun r : ℕ ↦ a + (r : ZMod k)) := by
        ext i; rw [Finset.mem_filter]
        refine ⟨fun ⟨hiU, hnext⟩ ↦ ?_, fun hi ↦ ?_⟩
        · rw [haU, Finset.mem_image] at hiU hnext
          obtain ⟨r, hr, rfl⟩ := hiU; obtain ⟨s, hs, hs_eq⟩ := hnext
          rw [Finset.mem_range] at hr hs
          have hne_last : r ≠ U.card - 1 := by
            rintro rfl
            have h1 : a + ((U.card : ℕ) : ZMod k) = a + (s : ZMod k) := by
              calc a + ((U.card : ℕ) : ZMod k) = a + ((U.card - 1 + 1 : ℕ) : ZMod k) := by
                    rw [Nat.sub_add_cancel h1U]
                _ = a + ((U.card - 1 : ℕ) : ZMod k) + 1 := by push_cast; ring
                _ = a + (s : ZMod k) := hs_eq.symm
            have hval := congrArg ZMod.val (add_left_cancel h1)
            rw [ZMod.val_natCast_of_lt hUk, ZMod.val_natCast_of_lt (lt_trans hs hUk)] at hval
            omega
          exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi; rw [Finset.mem_range] at hr; rw [haU]
          exact ⟨Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩,
            Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), by push_cast; ring⟩⟩
      rw [hfilt, Finset.card_image_of_injOn (injOn_add_natCast_range (by omega) a),
        Finset.card_range]
    have hadd : ∑ U ∈ Pcyc.parts, (U.card - 1 + 1) = k := by
      rw [Finset.sum_congr rfl fun U hU ↦
        Nat.sub_add_cancel (Finset.card_pos.mpr (Pcyc.nonempty_of_mem_parts hU)),
        Pcyc.sum_card_parts, Finset.card_univ, ZMod.card]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hadd
    rw [Finset.sum_congr rfl hpart_card]; exact Nat.eq_sub_of_add_eq hadd
  · exact fun U hU V hV hUV ↦ Finset.disjoint_left.mpr fun i hiU hiV ↦
      Finset.disjoint_left.mp (Pcyc.disjoint hU hV hUV)
        (Finset.mem_filter.mp hiU).1 (Finset.mem_filter.mp hiV).1

/-- Repaired cycle-edge count identity (real-valued form): for every partition $P$ other than
the indiscrete partition, $\sum_{i \in \mathbb{Z}_k} x^P_{\{i, i+1\}} =
k - \lvert \Pi^{\mathrm{cyc}} \rvert$. -/
theorem sum_partitionVec_cycleEdge_eq_sub_card_parts {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty) :
    ∑ i : ZMod k, partitionVec P (cycleEdge hk i) =
      (k : ℝ) - ((inducedCyclePartition hk P).parts.card : ℝ) := by
  classical
  have hterm : ∀ i : ZMod k, partitionVec P (cycleEdge hk i) =
      if inSamePart P (zmodFin hk i) (zmodFin hk (i + 1)) then (1 : ℝ) else 0 := fun i ↦ by
    rw [cycleEdge_def, chordEdge_def, partitionVec_edgePair]
  simp_rw [hterm, Finset.sum_boole, card_cycleEdges_eq_sub_card_parts hk hP]
  rw [Nat.cast_sub (by simpa using (inducedCyclePartition hk P).card_parts_le_card)]

end CyclePartition

end Papers.arxiv_2411_03407
