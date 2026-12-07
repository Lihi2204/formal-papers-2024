module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Schaumann, Abhishake Kundu, Juan
   C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis,
   "The flying sidekick traveling salesman problem with multiple drops: A simple and effective
   heuristic approach", arXiv:2403.18091 (v4), https://arxiv.org/abs/2403.18091. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18091.ArcTimes

/-!
# Multi-Drop Shortest Path Problem (MD-SPP) Formulation and Segment Bounds

Formalization of tour partition prefixes, full tour partitions, shortest-path completion times
$\delta(0, r)$, Bellman optimality substructure, and the upper bound $|P| \le n + 1$ with
truck-only equality characterization, from Schaumann et al. (`arXiv:2403.18091v4`).

## Main declarations

- `Papers.«arxiv-2403.18091».PartitionSegment`,
  `Papers.«arxiv-2403.18091».IsPartitionPrefix`,
  `Papers.«arxiv-2403.18091».IsTourPartition`,
  `Papers.«arxiv-2403.18091».partitionCompletionTime`: partitioned tour segments, feasible
  partition prefixes ending at position $r$, full tour partitions, and total completion time.
- `Papers.«arxiv-2403.18091».truckOnlyPrefix`,
  `Papers.«arxiv-2403.18091».truckOnlyPartition`: canonical carried-only unit-step partitions.
- `Papers.«arxiv-2403.18091».partitionPrefixes`,
  `Papers.«arxiv-2403.18091».mdSppShortestDist`,
  `Papers.«arxiv-2403.18091».mdSppOptimalCompletionTime`,
  `Papers.«arxiv-2403.18091».IsShortestPartitionPrefix`,
  `Papers.«arxiv-2403.18091».IsShortestTourPartition`: finite set of feasible prefixes,
  shortest-path values $\delta(0, r)$ and $\delta(0, n+1)$, triangle inequality, and optimal
  substructure.
- `Papers.«arxiv-2403.18091».IsTourPartition.length_le`,
  `Papers.«arxiv-2403.18091».IsShortestTourPartition.length_le`,
  `Papers.«arxiv-2403.18091».IsTourPartition.eq_truckOnlyPartition_iff_length_eq`,
  `Papers.«arxiv-2403.18091».IsShortestTourPartition.eq_truckOnlyPartition_iff_length_eq`:
  segment-count bound $|P| \le n + 1$ and truck-only equality characterization.

## Source correspondence

- `\label{prob:SPP}` (`02_Mainmatter/3_Heuristic.tex`, lines 136–138):
  `PartitionSegment`, `IsPartitionPrefix`, `IsTourPartition`, `partitionCompletionTime`,
  `mdSppShortestDist`, `mdSppOptimalCompletionTime`, `IsShortestPartitionPrefix`,
  `IsShortestTourPartition`.
- Unlabeled Corollary (`03_Backmatter/appendices.tex`, lines 65–67):
  `IsPartitionPrefix.length_le`, `IsTourPartition.length_le`,
  `IsShortestTourPartition.length_le`, `IsTourPartition.eq_truckOnlyPartition_iff_length_eq`,
  `IsShortestTourPartition.eq_truckOnlyPartition_iff_length_eq`,
  `forall_partNode_eq_launch_of_mem_truckOnlyPartition`.

-/

@[expose] public section

namespace Papers.arxiv_2403_18091

/-! ### Tour Partition Segments and Feasible Prefixes -/

/-- A single partitioned subsequence `(launch, partNode, recovery)` representing the subsequence
`(launch, ..., recovery)` partitioned at `partNode`. -/
@[ext]
structure PartitionSegment (n : ℕ) where
  /-- Launch position along the re-indexed TSP tour. -/
  launch : Fin (n + 2)
  /-- Partition position dividing drone-served customers from truck-served customers. -/
  partNode : Fin (n + 2)
  /-- Recovery (rendezvous) position along the re-indexed TSP tour. -/
  recovery : Fin (n + 2)
  deriving DecidableEq

/-- Predicate asserting that a list of segments `P` forms a feasible partition prefix from node `0`
to node `r`: empty iff `r = 0`, and appending `seg` chains from `seg.launch` to `seg.recovery = r`
with `IsPartitionNode t d D E seg.launch seg.partNode seg.recovery`. -/
def IsPartitionPrefix {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) : Fin (n + 2) → List (PartitionSegment n) → Prop
  | r, [] => r = 0
  | r, seg :: segs =>
      seg.launch = 0 ∧ IsPartitionNode t d D E seg.launch seg.partNode seg.recovery ∧
        IsPartitionPrefixAux seg.recovery r segs
where
  /-- Tail chaining predicate from current position `cur` to target position `r`. -/
  IsPartitionPrefixAux : Fin (n + 2) → Fin (n + 2) → List (PartitionSegment n) → Prop
    | cur, r, [] => cur = r
    | cur, r, s :: ss =>
        s.launch = cur ∧ IsPartitionNode t d D E s.launch s.partNode s.recovery ∧
          IsPartitionPrefixAux s.recovery r ss

private lemma isPartitionPrefixAux_snoc {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ)
    (cur r : Fin (n + 2)) (P : List (PartitionSegment n)) (seg : PartitionSegment n) :
    IsPartitionPrefix.IsPartitionPrefixAux t d D E cur r (P ++ [seg]) ↔
      IsPartitionPrefix.IsPartitionPrefixAux t d D E cur seg.launch P ∧
        seg.recovery = r ∧ IsPartitionNode t d D E seg.launch seg.partNode seg.recovery := by
  induction P generalizing cur with
  | nil =>
    simp only [List.nil_append, IsPartitionPrefix.IsPartitionPrefixAux]
    tauto
  | cons a P ih =>
    simp only [List.cons_append, IsPartitionPrefix.IsPartitionPrefixAux, ih]
    tauto

@[simp]
theorem isPartitionPrefix_nil {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (r : Fin (n + 2)) :
    IsPartitionPrefix t d D E r [] ↔ r = 0 :=
  Iff.rfl

@[simp]
theorem isPartitionPrefix_singleton {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (r : Fin (n + 2)) (seg : PartitionSegment n) :
    IsPartitionPrefix t d D E r [seg] ↔
      seg.launch = 0 ∧ seg.recovery = r ∧
        IsPartitionNode t d D E seg.launch seg.partNode seg.recovery := by
  simp only [IsPartitionPrefix, IsPartitionPrefix.IsPartitionPrefixAux]
  tauto

@[simp]
theorem isPartitionPrefix_snoc {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (r : Fin (n + 2)) (P : List (PartitionSegment n)) (seg : PartitionSegment n) :
    IsPartitionPrefix t d D E r (P ++ [seg]) ↔
      IsPartitionPrefix t d D E seg.launch P ∧ seg.recovery = r ∧
        IsPartitionNode t d D E seg.launch seg.partNode seg.recovery := by
  cases P with
  | nil =>
    simp [isPartitionPrefix_singleton, isPartitionPrefix_nil, and_left_comm]
  | cons a P =>
    simp only [List.cons_append, IsPartitionPrefix, isPartitionPrefixAux_snoc]
    tauto

private lemma isPartitionPrefixAux_append {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ)
    (cur r : Fin (n + 2)) (P Q : List (PartitionSegment n)) :
    IsPartitionPrefix.IsPartitionPrefixAux t d D E cur r (P ++ Q) ↔
      ∃ mid, IsPartitionPrefix.IsPartitionPrefixAux t d D E cur mid P ∧
        IsPartitionPrefix.IsPartitionPrefixAux t d D E mid r Q := by
  induction P generalizing cur with
  | nil =>
    simp only [List.nil_append, IsPartitionPrefix.IsPartitionPrefixAux, exists_eq_left']
  | cons a P ih =>
    simp only [List.cons_append, IsPartitionPrefix.IsPartitionPrefixAux, ih]
    constructor
    · rintro ⟨ha0, hap, mid, hP, hQ⟩
      exact ⟨mid, ⟨ha0, hap, hP⟩, hQ⟩
    · rintro ⟨mid, ⟨ha0, hap, hP⟩, hQ⟩
      exact ⟨ha0, hap, mid, hP, hQ⟩

/-- Concatenation characterization for feasible partition prefixes. -/
theorem isPartitionPrefix_append {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (r : Fin (n + 2)) (P Q : List (PartitionSegment n)) :
    IsPartitionPrefix t d D E r (P ++ Q) ↔
      ∃ mid, IsPartitionPrefix t d D E mid P ∧
        IsPartitionPrefix.IsPartitionPrefixAux t d D E mid r Q := by
  cases P with
  | nil =>
    cases Q with
    | nil =>
      simp only [List.nil_append, isPartitionPrefix_nil,
        IsPartitionPrefix.IsPartitionPrefixAux]
      constructor
      · intro hr
        exact ⟨0, rfl, hr.symm⟩
      · rintro ⟨mid, h1, h2⟩
        exact h2.symm.trans h1
    | cons b Q =>
      simp only [List.nil_append, IsPartitionPrefix,
        IsPartitionPrefix.IsPartitionPrefixAux]
      constructor
      · rintro ⟨hb0, hbp, hQ⟩
        exact ⟨0, rfl, hb0, hbp, hQ⟩
      · rintro ⟨_, rfl, hb0, hbp, hQ⟩
        exact ⟨hb0, hbp, hQ⟩
  | cons a P =>
    simp only [List.cons_append, IsPartitionPrefix, isPartitionPrefixAux_append]
    constructor
    · rintro ⟨ha0, hap, mid, hP, hQ⟩
      exact ⟨mid, ⟨ha0, hap, hP⟩, hQ⟩
    · rintro ⟨mid, ⟨ha0, hap, hP⟩, hQ⟩
      exact ⟨ha0, hap, mid, hP, hQ⟩

theorem isPartitionPrefix_cons_iff {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (r : Fin (n + 2)) (seg : PartitionSegment n)
    (segs : List (PartitionSegment n)) :
    IsPartitionPrefix t d D E r (seg :: segs) ↔
      seg.launch = 0 ∧ IsPartitionNode t d D E seg.launch seg.partNode seg.recovery ∧
        IsPartitionPrefix.IsPartitionPrefixAux t d D E seg.recovery r segs :=
  Iff.rfl

@[simp]
theorem isPartitionPrefixAux_nil {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (cur r : Fin (n + 2)) :
    IsPartitionPrefix.IsPartitionPrefixAux t d D E cur r [] ↔ cur = r :=
  Iff.rfl

@[simp]
theorem isPartitionPrefixAux_cons {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (cur r : Fin (n + 2)) (s : PartitionSegment n)
    (ss : List (PartitionSegment n)) :
    IsPartitionPrefix.IsPartitionPrefixAux t d D E cur r (s :: ss) ↔
      s.launch = cur ∧ IsPartitionNode t d D E s.launch s.partNode s.recovery ∧
        IsPartitionPrefix.IsPartitionPrefixAux t d D E s.recovery r ss :=
  Iff.rfl

/-- Every segment in a feasible partition prefix strictly advances along the tour and finishes at
most at `r`. -/
theorem isPartitionPrefix_strict_mono {n : ℕ} {t d : Fin (n + 2) → Fin (n + 2) → ℝ}
    {D : ℕ} {E : ℝ} {r : Fin (n + 2)} {P : List (PartitionSegment n)}
    (hP : IsPartitionPrefix t d D E r P) :
    (∀ seg ∈ P, seg.launch < seg.recovery) ∧
      (∀ s ∈ P, s.recovery ≤ r) := by
  induction P using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton P seg ih =>
    rw [isPartitionPrefix_snoc] at hP
    rcases hP with ⟨hP', hrec, hpart⟩
    have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
    obtain ⟨ih1, ih2⟩ := ih hP'
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact ih1 s hs
      · exact hlt
    · intro s hs
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact (ih2 s hs).trans (le_of_lt (lt_of_lt_of_eq hlt hrec))
      · exact le_of_eq hrec

/-- Every segment in a feasible partition prefix satisfies `IsPartitionNode`. -/
theorem isPartitionNode_of_mem_isPartitionPrefix {n : ℕ} {t d : Fin (n + 2) → Fin (n + 2) → ℝ}
    {D : ℕ} {E : ℝ} {r : Fin (n + 2)} {P : List (PartitionSegment n)}
    (hP : IsPartitionPrefix t d D E r P) :
    ∀ s ∈ P, IsPartitionNode t d D E s.launch s.partNode s.recovery := by
  induction P using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton P seg ih =>
    rw [isPartitionPrefix_snoc] at hP
    rcases hP with ⟨hP', _, hpart⟩
    intro s hs
    rw [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ih hP' s hs
    · exact hpart

/-- The only feasible partition prefix ending at `0` is the empty list `[]`. -/
theorem isPartitionPrefix_zero_iff {n : ℕ} {t d : Fin (n + 2) → Fin (n + 2) → ℝ}
    {D : ℕ} {E : ℝ} {P : List (PartitionSegment n)} :
    IsPartitionPrefix t d D E 0 P ↔ P = [] := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P seg _ =>
    rw [isPartitionPrefix_snoc]
    constructor
    · rintro ⟨_, hrec, hpart⟩
      have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
      rw [hrec] at hlt
      exact absurd hlt (Fin.not_lt_zero seg.launch)
    · intro h
      simp at h

/-- A feasible partition of the full TSP tour `(0, ..., n + 1)`. -/
def IsTourPartition {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (P : List (PartitionSegment n)) : Prop :=
  IsPartitionPrefix t d D E (Fin.last (n + 1)) P

theorem isTourPartition_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (P : List (PartitionSegment n)) :
    IsTourPartition t d D E P ↔ IsPartitionPrefix t d D E (Fin.last (n + 1)) P :=
  Iff.rfl

/-- Total completion time of a tour partition `P` given by summing `coordArcTime` over its
segments. -/
def partitionCompletionTime {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (P : List (PartitionSegment n)) : ℝ :=
  (P.map fun seg ↦ coordArcTime t d seg.launch seg.partNode seg.recovery).sum

theorem partitionCompletionTime_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (P : List (PartitionSegment n)) :
    partitionCompletionTime t d P =
      (P.map fun seg ↦ coordArcTime t d seg.launch seg.partNode seg.recovery).sum :=
  rfl

@[simp, grind =]
theorem partitionCompletionTime_nil {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ) :
    partitionCompletionTime t d [] = 0 :=
  rfl

@[simp, grind =]
theorem partitionCompletionTime_cons {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (seg : PartitionSegment n) (P : List (PartitionSegment n)) :
    partitionCompletionTime t d (seg :: P) =
      coordArcTime t d seg.launch seg.partNode seg.recovery + partitionCompletionTime t d P :=
  rfl

@[simp]
theorem partitionCompletionTime_append {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (P Q : List (PartitionSegment n)) :
    partitionCompletionTime t d (P ++ Q) =
      partitionCompletionTime t d P + partitionCompletionTime t d Q := by
  simp [partitionCompletionTime_def]

/-! ### Canonical Truck-Only Partitions -/

/-- Canonical truck-only prefix up to position `r`, consisting of unit steps
`⟨m, m, m + 1⟩` for `0 ≤ m < r.val`. -/
def truckOnlyPrefix (n : ℕ) (r : Fin (n + 2)) : List (PartitionSegment n) :=
  (List.range r.val).attach.map fun m ↦
    ⟨⟨m.1, by have := List.mem_range.mp m.2; omega⟩,
      ⟨m.1, by have := List.mem_range.mp m.2; omega⟩,
      ⟨m.1 + 1, by have := List.mem_range.mp m.2; omega⟩⟩

theorem truckOnlyPrefix_def (n : ℕ) (r : Fin (n + 2)) :
    truckOnlyPrefix n r =
      (List.range r.val).attach.map fun m ↦
        ⟨⟨m.1, by have := List.mem_range.mp m.2; omega⟩,
          ⟨m.1, by have := List.mem_range.mp m.2; omega⟩,
          ⟨m.1 + 1, by have := List.mem_range.mp m.2; omega⟩⟩ :=
  rfl

@[simp, grind =]
theorem truckOnlyPrefix_zero (n : ℕ) : truckOnlyPrefix n 0 = [] := by
  simp [truckOnlyPrefix_def]

@[simp]
theorem truckOnlyPrefix_length (n : ℕ) (r : Fin (n + 2)) :
    (truckOnlyPrefix n r).length = r.val := by
  simp [truckOnlyPrefix_def]

/-- Right-append recurrence for `truckOnlyPrefix` when `s.val = r.val + 1`. -/
theorem truckOnlyPrefix_snoc (n : ℕ) {r s : Fin (n + 2)} (hrs : s.val = r.val + 1) :
    truckOnlyPrefix n s = truckOnlyPrefix n r ++ [(⟨r, r, s⟩ : PartitionSegment n)] := by
  have hlen :
      (truckOnlyPrefix n s).length =
        (truckOnlyPrefix n r ++ [(⟨r, r, s⟩ : PartitionSegment n)]).length := by
    simp [hrs]
  refine List.ext_getElem hlen fun idx _ _ ↦ ?_
  by_cases hlt : idx < r.val
  · have hlt2 : idx < (truckOnlyPrefix n r).length := by simp [hlt]
    rw [List.getElem_append_left hlt2]
    simp only [truckOnlyPrefix_def, List.getElem_map, List.getElem_attach, List.getElem_range]
  · have hidx : idx = r.val := by
      have hlen1 : (truckOnlyPrefix n s).length = s.val := truckOnlyPrefix_length n s
      omega
    subst hidx
    have hle : (truckOnlyPrefix n r).length ≤ r.val := by simp
    rw [List.getElem_append_right hle]
    simp only [List.getElem_singleton, truckOnlyPrefix_def,
      List.getElem_map, List.getElem_attach, List.getElem_range]
    ext <;> simp [hrs]

/-- The canonical truck-only prefix up to `r` is always a feasible partition prefix. -/
theorem isPartitionPrefix_truckOnlyPrefix {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2)) :
    IsPartitionPrefix t d D E r (truckOnlyPrefix n r) := by
  rcases r with ⟨rv, hrv⟩
  induction rv with
  | zero =>
    change IsPartitionPrefix t d D E 0 (truckOnlyPrefix n 0)
    simp
  | succ k ih =>
    let r' : Fin (n + 2) := ⟨k, Nat.lt_of_succ_lt hrv⟩
    let s : Fin (n + 2) := ⟨k + 1, hrv⟩
    have hrs : s.val = r'.val + 1 := rfl
    change IsPartitionPrefix t d D E s (truckOnlyPrefix n s)
    rw [truckOnlyPrefix_snoc n hrs, isPartitionPrefix_snoc]
    refine ⟨ih (Nat.lt_of_succ_lt hrv), rfl, isPartitionNode_succ t d D E ?_⟩
    exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)

/-- Canonical truck-only tour partition of `(0, ..., n + 1)` into `n + 1` carried unit steps. -/
def truckOnlyPartition (n : ℕ) : List (PartitionSegment n) :=
  truckOnlyPrefix n (Fin.last (n + 1))

theorem truckOnlyPartition_def (n : ℕ) :
    truckOnlyPartition n = truckOnlyPrefix n (Fin.last (n + 1)) :=
  rfl

@[simp]
theorem truckOnlyPartition_length (n : ℕ) :
    (truckOnlyPartition n).length = n + 1 := by
  simp [truckOnlyPartition_def]

/-- The canonical truck-only partition is always a feasible full tour partition. -/
theorem isTourPartition_truckOnlyPartition {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) :
    IsTourPartition t d D E (truckOnlyPartition n) :=
  isPartitionPrefix_truckOnlyPrefix t d D E (Fin.last (n + 1))

/-- Every segment of `truckOnlyPartition n` has `seg.partNode = seg.launch` (drone idle). -/
theorem forall_partNode_eq_launch_of_mem_truckOnlyPartition {n : ℕ}
    {seg : PartitionSegment n} (hseg : seg ∈ truckOnlyPartition n) :
    seg.partNode = seg.launch := by
  rw [truckOnlyPartition_def, truckOnlyPrefix_def, List.mem_map] at hseg
  obtain ⟨m, _, rfl⟩ := hseg
  rfl

/-- Completion time of `truckOnlyPrefix n r` equals `subseqEdgeSum t 0 r`. -/
theorem partitionCompletionTime_truckOnlyPrefix {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (r : Fin (n + 2)) :
    partitionCompletionTime t d (truckOnlyPrefix n r) = subseqEdgeSum t 0 r := by
  rcases r with ⟨rv, hrv⟩
  induction rv with
  | zero =>
    change partitionCompletionTime t d (truckOnlyPrefix n 0) = subseqEdgeSum t 0 0
    simp
  | succ k ih =>
    let r' : Fin (n + 2) := ⟨k, Nat.lt_of_succ_lt hrv⟩
    let s : Fin (n + 2) := ⟨k + 1, hrv⟩
    have hrs : s.val = r'.val + 1 := rfl
    change partitionCompletionTime t d (truckOnlyPrefix n s) = subseqEdgeSum t 0 s
    rw [truckOnlyPrefix_snoc n hrs, partitionCompletionTime_append]
    have ih' : partitionCompletionTime t d (truckOnlyPrefix n r') = subseqEdgeSum t 0 r' :=
      ih (Nat.lt_of_succ_lt hrv)
    rw [ih']
    simp only [partitionCompletionTime_cons, partitionCompletionTime_nil, add_zero,
      coordArcTime_self]
    rw [subseqEdgeSum_add_split t (Fin.zero_le r') (Fin.mk_le_mk.mpr (Nat.le_succ k))]

/-- Completion time of `truckOnlyPartition n` equals `tspTourCompletionTime t`. -/
theorem partitionCompletionTime_truckOnlyPartition {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) :
    partitionCompletionTime t d (truckOnlyPartition n) = tspTourCompletionTime t := by
  rw [truckOnlyPartition_def, partitionCompletionTime_truckOnlyPrefix, subseqEdgeSum_zero_last]

/-! ### Finite Prefix Enumeration and Shortest-Path Completion Times -/

/-- Recursive builder for `partitionPrefixes`. -/
noncomputable def partitionPrefixesAux {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) :
    (m : ℕ) → m < n + 2 → Finset (List (PartitionSegment n))
  | 0, _ => {[]}
  | k + 1, hk => by
    classical
    let q : Fin (n + 2) := ⟨k + 1, hk⟩
    exact ((Finset.univ.filter fun i : Fin (n + 2) ↦ i.val < k + 1).attach).biUnion fun i ↦
      let hi : i.1.val < k + 1 := (Finset.mem_filter.mp i.2).2
      (Finset.univ.filter fun p : Fin (n + 2) ↦ IsPartitionNode t d D E i.1 p q).biUnion
        fun p ↦ (partitionPrefixesAux t d D E i.1.val (Nat.lt_trans hi hk)).image
          fun P ↦ P ++ [⟨i.1, p, q⟩]
termination_by m _ => m
decreasing_by
  exact (Finset.mem_filter.mp i.2).2

/-- Finite set of all feasible partition prefixes ending at position `r : Fin (n + 2)`. -/
noncomputable def partitionPrefixes {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2)) :
    Finset (List (PartitionSegment n)) :=
  partitionPrefixesAux t d D E r.val r.isLt

private lemma partitionPrefixesAux_spec {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) :
    ∀ m (hm : m < n + 2) (P : List (PartitionSegment n)),
      P ∈ partitionPrefixesAux t d D E m hm ↔
        IsPartitionPrefix t d D E ⟨m, hm⟩ P := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind k ih =>
    intro hk P
    cases k with
    | zero =>
      rw [partitionPrefixesAux, Finset.mem_singleton]
      exact isPartitionPrefix_zero_iff.symm
    | succ k =>
      rw [partitionPrefixesAux, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨i, hi⟩, _, hmem⟩
        have hik : i.val < k + 1 := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨p, hp, hmem2⟩
        have hpart : IsPartitionNode t d D E i p ⟨k + 1, hk⟩ := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨P', hP', rfl⟩
        rw [isPartitionPrefix_snoc]
        have hP'' := (ih i.val hik (Nat.lt_trans hik hk) P').mp hP'
        exact ⟨hP'', rfl, hpart⟩
      · intro hP
        cases P using List.reverseRecOn with
        | nil =>
          rw [isPartitionPrefix_nil] at hP
          exact absurd (congrArg Fin.val hP) (Nat.succ_ne_zero k)
        | append_singleton P' seg =>
          rw [isPartitionPrefix_snoc] at hP
          rcases hP with ⟨hP', hrec, hpart⟩
          have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
          have hlv : seg.launch.val < k + 1 := by
            have := hlt
            rw [hrec] at this
            exact this
          refine ⟨⟨seg.launch, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlv⟩⟩,
            Finset.mem_attach _ _, Finset.mem_biUnion.mpr ⟨seg.partNode, ?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hrec] using hpart⟩
          · rw [Finset.mem_image]
            refine ⟨P', (ih seg.launch.val hlv seg.launch.isLt P').mpr hP', ?_⟩
            cases seg
            simp only at hrec
            subst hrec
            rfl

@[simp]
theorem mem_partitionPrefixes_iff {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2))
    (P : List (PartitionSegment n)) :
    P ∈ partitionPrefixes t d D E r ↔ IsPartitionPrefix t d D E r P := by
  simpa [partitionPrefixes] using partitionPrefixesAux_spec t d D E r.val r.isLt P

/-- For every position `r`, `partitionPrefixes t d D E r` is nonempty (witnessed by
`truckOnlyPrefix n r`). -/
theorem partitionPrefixes_nonempty {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2)) :
    (partitionPrefixes t d D E r).Nonempty :=
  ⟨truckOnlyPrefix n r,
    (mem_partitionPrefixes_iff t d D E r _).mpr
      (isPartitionPrefix_truckOnlyPrefix t d D E r)⟩

private lemma finset_exists_mem_eq_inf' {α β : Type*} [LinearOrder β]
    {s : Finset α} (hs : s.Nonempty) (f : α → β) :
    ∃ a ∈ s, s.inf' hs f = f a := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton c => exact ⟨c, Finset.mem_singleton_self c, rfl⟩
  | cons c s _ hs ih =>
    rcases ih with ⟨b, hb, h'⟩
    rw [Finset.inf'_cons hs, h']
    cases le_total (f b) (f c) with
    | inl h => exact ⟨b, Finset.mem_cons_of_mem hb, inf_of_le_right h⟩
    | inr h => exact ⟨c, Finset.mem_cons_self c s, inf_of_le_left h⟩

/-- Shortest-path completion time `δ(0, r)` for the MD-SPP up to position `r : Fin (n + 2)`,
defined as the minimum of `partitionCompletionTime` over `partitionPrefixes`. -/
noncomputable def mdSppShortestDist {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2)) : ℝ :=
  (partitionPrefixes t d D E r).inf' (partitionPrefixes_nonempty t d D E r)
    (fun P ↦ partitionCompletionTime t d P)

theorem mdSppShortestDist_def {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2)) :
    mdSppShortestDist t d D E r =
      (partitionPrefixes t d D E r).inf' (partitionPrefixes_nonempty t d D E r)
        (fun P ↦ partitionCompletionTime t d P) :=
  rfl

/-- Optimal MD-SPP tour completion time `δ(0, n + 1)`. -/
noncomputable def mdSppOptimalCompletionTime {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) : ℝ :=
  mdSppShortestDist t d D E (Fin.last (n + 1))

theorem mdSppOptimalCompletionTime_def {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) :
    mdSppOptimalCompletionTime t d D E = mdSppShortestDist t d D E (Fin.last (n + 1)) :=
  rfl

@[simp, grind =]
theorem mdSppShortestDist_zero {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) :
    mdSppShortestDist t d D E 0 = 0 := by
  rw [mdSppShortestDist_def]
  refine Finset.inf'_eq_of_forall _ _ fun P hP ↦ ?_
  rw [mem_partitionPrefixes_iff, isPartitionPrefix_zero_iff] at hP
  subst hP
  simp

/-- Lower bound property: `mdSppShortestDist t d D E r ≤ partitionCompletionTime t d P` for every
feasible partition prefix `P` ending at `r`. -/
theorem mdSppShortestDist_le_of_isPartitionPrefix {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) {r : Fin (n + 2)}
    {P : List (PartitionSegment n)} (hP : IsPartitionPrefix t d D E r P) :
    mdSppShortestDist t d D E r ≤ partitionCompletionTime t d P := by
  rw [mdSppShortestDist_def]
  exact Finset.inf'_le (fun Q ↦ partitionCompletionTime t d Q)
    ((mem_partitionPrefixes_iff t d D E r P).mpr hP)

/-- Attainment of `mdSppShortestDist`: every position `r` admits a feasible partition prefix whose
completion time equals `mdSppShortestDist t d D E r`. -/
theorem exists_isPartitionPrefix_eq_mdSppShortestDist {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2)) :
    ∃ P : List (PartitionSegment n),
      IsPartitionPrefix t d D E r P ∧
        partitionCompletionTime t d P = mdSppShortestDist t d D E r := by
  obtain ⟨P, hP, heq⟩ :=
    finset_exists_mem_eq_inf' (partitionPrefixes_nonempty t d D E r)
      (fun Q ↦ partitionCompletionTime t d Q)
  exact ⟨P, (mem_partitionPrefixes_iff t d D E r P).mp hP, heq.symm⟩

/-- Optimal MD-SPP completion time never exceeds the truck-only TSP tour completion time. -/
theorem mdSppOptimalCompletionTime_le_tspTourCompletionTime {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) :
    mdSppOptimalCompletionTime t d D E ≤ tspTourCompletionTime t := by
  rw [mdSppOptimalCompletionTime_def, ← partitionCompletionTime_truckOnlyPartition t d]
  exact mdSppShortestDist_le_of_isPartitionPrefix t d D E
    (isTourPartition_truckOnlyPartition t d D E)

/-- Shortest-path triangle inequality across any feasible partition node `(i, k, j)`. -/
theorem mdSppShortestDist_triangle {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) {i k j : Fin (n + 2)}
    (hk : IsPartitionNode t d D E i k j) :
    mdSppShortestDist t d D E j ≤ mdSppShortestDist t d D E i + coordArcTime t d i k j := by
  obtain ⟨P, hP, heq⟩ := exists_isPartitionPrefix_eq_mdSppShortestDist t d D E i
  have hP' : IsPartitionPrefix t d D E j (P ++ [⟨i, k, j⟩]) :=
    (isPartitionPrefix_snoc t d D E j P ⟨i, k, j⟩).mpr ⟨hP, rfl, hk⟩
  have hle := mdSppShortestDist_le_of_isPartitionPrefix t d D E hP'
  simpa [heq] using hle

/-- Predicate stating that `P` is a shortest feasible partition prefix ending at `r`. -/
def IsShortestPartitionPrefix {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (r : Fin (n + 2)) (P : List (PartitionSegment n)) : Prop :=
  IsPartitionPrefix t d D E r P ∧
    partitionCompletionTime t d P = mdSppShortestDist t d D E r

theorem isShortestPartitionPrefix_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (r : Fin (n + 2)) (P : List (PartitionSegment n)) :
    IsShortestPartitionPrefix t d D E r P ↔
      IsPartitionPrefix t d D E r P ∧
        partitionCompletionTime t d P = mdSppShortestDist t d D E r :=
  Iff.rfl

/-- Predicate stating that `P` is a shortest feasible partition of the full tour `(0, ..., n+1)`. -/
def IsShortestTourPartition {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (P : List (PartitionSegment n)) : Prop :=
  IsShortestPartitionPrefix t d D E (Fin.last (n + 1)) P

theorem isShortestTourPartition_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (P : List (PartitionSegment n)) :
    IsShortestTourPartition t d D E P ↔
      IsTourPartition t d D E P ∧
        partitionCompletionTime t d P = mdSppOptimalCompletionTime t d D E :=
  Iff.rfl

/-- Every tour position `r` admits a shortest partition prefix. -/
theorem exists_isShortestPartitionPrefix {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (r : Fin (n + 2)) :
    ∃ P : List (PartitionSegment n), IsShortestPartitionPrefix t d D E r P :=
  exists_isPartitionPrefix_eq_mdSppShortestDist t d D E r

/-- Every MD-SPP instance admits an optimal full tour partition. -/
theorem exists_isShortestTourPartition {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) :
    ∃ P : List (PartitionSegment n), IsShortestTourPartition t d D E P :=
  exists_isShortestPartitionPrefix t d D E (Fin.last (n + 1))

/-- Bellman optimal substructure for shortest partition prefixes: if `P' ++ [seg]` is a shortest
partition prefix to `r`, then `P'` is a shortest partition prefix to `seg.launch`, `seg.partNode`
is an optimal partition node for `(seg.launch, seg.recovery)`, and `δ(0, seg.recovery) =
δ(0, seg.launch) + coordArcTime seg`. -/
theorem isShortestPartitionPrefix_snoc_substructure {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ} {r : Fin (n + 2)}
    {P' : List (PartitionSegment n)} {seg : PartitionSegment n}
    (hopt : IsShortestPartitionPrefix t d D E r (P' ++ [seg])) :
    IsShortestPartitionPrefix t d D E seg.launch P' ∧
      IsOptimalPartitionNode t d D E seg.launch seg.partNode seg.recovery ∧
      mdSppShortestDist t d D E seg.recovery =
        mdSppShortestDist t d D E seg.launch +
          coordArcTime t d seg.launch seg.partNode seg.recovery := by
  rcases hopt with ⟨hvalid, htime⟩
  rw [isPartitionPrefix_snoc] at hvalid
  rcases hvalid with ⟨hP', rfl, hpart⟩
  simp only [partitionCompletionTime_append, partitionCompletionTime_cons,
    partitionCompletionTime_nil, add_zero] at htime
  have hleP' : mdSppShortestDist t d D E seg.launch ≤ partitionCompletionTime t d P' :=
    mdSppShortestDist_le_of_isPartitionPrefix t d D E hP'
  have htri := mdSppShortestDist_triangle t d D E hpart
  have hP'eq : partitionCompletionTime t d P' = mdSppShortestDist t d D E seg.launch := by
    linarith
  have hkstar : IsOptimalPartitionNode t d D E seg.launch seg.partNode seg.recovery := by
    refine ⟨hpart, fun k hk ↦ ?_⟩
    have htrik := mdSppShortestDist_triangle t d D E hk
    linarith
  refine ⟨⟨hP', hP'eq⟩, hkstar, ?_⟩
  linarith

/-! ### Segment-Count Bounds and Truck-Only Equality Characterization -/

/-- Any feasible partition prefix up to position `r` contains at most `r.val` segments. -/
theorem IsPartitionPrefix.length_le {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ}
    {r : Fin (n + 2)} {P : List (PartitionSegment n)}
    (hP : IsPartitionPrefix t d D E r P) :
    P.length ≤ r.val := by
  induction P using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton P seg ih =>
    rw [isPartitionPrefix_snoc] at hP
    rcases hP with ⟨hP', rfl, hpart⟩
    have hlt : seg.launch.val < seg.recovery.val := lt_of_le_of_lt hpart.1 hpart.2.1
    have ih' := ih hP'
    simp only [List.length_append, List.length_singleton]
    omega

/-- Any feasible full tour partition has at most `n + 1` tuples (`|P| ≤ n + 1`). -/
theorem IsTourPartition.length_le {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ}
    {P : List (PartitionSegment n)} (hP : IsTourPartition t d D E P) :
    P.length ≤ n + 1 := by
  simpa using IsPartitionPrefix.length_le hP

/-- Any shortest tour partition has at most `n + 1` tuples (`|P| ≤ n + 1`). -/
theorem IsShortestTourPartition.length_le {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ}
    {P : List (PartitionSegment n)} (hP : IsShortestTourPartition t d D E P) :
    P.length ≤ n + 1 :=
  IsTourPartition.length_le hP.1

private lemma isPartitionPrefix_eq_truckOnlyPrefix_of_length_eq {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ}
    {r : Fin (n + 2)} {P : List (PartitionSegment n)}
    (hP : IsPartitionPrefix t d D E r P) (hlen : P.length = r.val) :
    P = truckOnlyPrefix n r := by
  induction P using List.reverseRecOn generalizing r with
  | nil =>
    simp only [List.length_nil] at hlen
    have hr0 : r = 0 := Fin.ext hlen.symm
    subst hr0
    simp
  | append_singleton P seg ih =>
    rw [isPartitionPrefix_snoc] at hP
    rcases hP with ⟨hP', hrec, hpart⟩
    have hlenP : P.length ≤ seg.launch.val := IsPartitionPrefix.length_le hP'
    have hlt : seg.launch.val < r.val := by
      rw [← hrec]
      exact lt_of_le_of_lt hpart.1 hpart.2.1
    simp only [List.length_append, List.length_singleton] at hlen
    have hPeql : P.length = seg.launch.val := by omega
    have hsucc : r.val = seg.launch.val + 1 := by omega
    have hPeql' := ih hP' hPeql
    have hparteq : seg.partNode = seg.launch := by
      have hklt : seg.partNode.val < r.val := by
        rw [← hrec]
        exact hpart.2.1
      have hik : seg.launch.val ≤ seg.partNode.val := hpart.1
      exact Fin.ext (by omega)
    have hseg : seg = ⟨seg.launch, seg.launch, r⟩ := by
      ext <;> simp [hparteq, hrec]
    rw [hPeql', hseg, truckOnlyPrefix_snoc n hsucc]

/-- A feasible full tour partition `P` has `n + 1` tuples if and only if `P` equals the canonical
truck-only tour partition `truckOnlyPartition n` (the truck performs all deliveries with the drone
idle). -/
theorem IsTourPartition.eq_truckOnlyPartition_iff_length_eq {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ}
    {P : List (PartitionSegment n)} (hP : IsTourPartition t d D E P) :
    P = truckOnlyPartition n ↔ P.length = n + 1 := by
  refine ⟨fun h ↦ by subst h; simp, fun hlen ↦ ?_⟩
  exact isPartitionPrefix_eq_truckOnlyPrefix_of_length_eq hP (by simpa using hlen)

/-- A shortest tour partition `P` has `n + 1` tuples if and only if `P = truckOnlyPartition n`. -/
theorem IsShortestTourPartition.eq_truckOnlyPartition_iff_length_eq {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ}
    {P : List (PartitionSegment n)} (hP : IsShortestTourPartition t d D E P) :
    P = truckOnlyPartition n ↔ P.length = n + 1 :=
  IsTourPartition.eq_truckOnlyPartition_iff_length_eq hP.1

end Papers.arxiv_2403_18091
