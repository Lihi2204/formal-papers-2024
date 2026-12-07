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

public import Papers.arxiv_2403_18091.ProblemDef

/-!
# Coordinated Arc Times and Partition Nodes

Formalization of subsequence edge sums, coordinated truck-and-drone arc times $c_{i,j}^k$,
partition nodes, optimal partition nodes, and minimum arc times $c_{i,j}$ along a re-indexed
TSP tour, from Schaumann et al. (`arXiv:2403.18091v4`).

## Main declarations

- `Papers.«arxiv-2403.18091».subseqEdgeSum`: sum of consecutive tour edge weights along `[a, b)`.
- `Papers.«arxiv-2403.18091».droneSortieFlightTime`,
  `Papers.«arxiv-2403.18091».truckSubrouteTime`,
  `Papers.«arxiv-2403.18091».coordArcTime`: coordinated arc time $c_{i,j}^k$.
- `Papers.«arxiv-2403.18091».IsPartitionNode`,
  `Papers.«arxiv-2403.18091».IsLiteralEq2PartitionNode`: partition-node predicates exempting or
  imposing the endurance bound $E$ at the carried index $k = i$.
- `Papers.«arxiv-2403.18091».IsOptimalPartitionNode`,
  `Papers.«arxiv-2403.18091».minArcTime`: optimal partition nodes $k^*$ and minimum arc time
  $c_{i,j} \in \mathrm{WithTop}\,\mathbb{R}$.

## Source correspondence

- `\label{def:partition_node}` (`02_Mainmatter/3_Heuristic.tex`, lines 66–68):
  `IsPartitionNode`, `IsLiteralEq2PartitionNode`.
- `\label{c_ijk}` (`02_Mainmatter/3_Heuristic.tex`, lines 208–213): `coordArcTime`,
  `coordArcTime_self`, `coordArcTime_of_lt_of_succ`, `coordArcTime_of_lt_of_gt_succ`.
- `\label{c_ij}` (`02_Mainmatter/3_Heuristic.tex`, line 214): `minArcTime`,
  `exists_isOptimalPartitionNode_minArcTime_eq`, `minArcTime_eq_of_isOptimalPartitionNode`.
- `\label{def:optimal_partition_node}` (`03_Backmatter/appendices.tex`, lines 22–24):
  `IsOptimalPartitionNode`, `exists_isOptimalPartitionNode`.

## Formalization notes

- **Equation (2) (`\label{c_ij}`) vs. Section 3 / Algorithm 1 (`\label{alg:1}`) at $k = i$**
  (`02_Mainmatter/3_Heuristic.tex`, lines 183–200 and 214–215; `arXiv:2403.18091v4`): When
  $k = i$, the drone is carried by the truck throughout $(i, \dots, j)$ with zero drone flight
  time, and Algorithm 1 executes its carried-transit relaxation (`Step 5`) unconditionally without
  checking $c_{i,i+1}^i \le E$. Equation (2) literally writes $c_{i,j}^k \le E$ inside the set
  comprehension without distinguishing $k = i$; when $t_{i,j} > E$, literal Equation (2)
  (`IsLiteralEq2PartitionNode`) excludes $k = i$, whereas `IsPartitionNode` follows Section 3 and
  Algorithm 1 by exempting $k = i$ from the drone endurance and drop-count bounds.
-/

@[expose] public section

namespace Papers.arxiv_2403_18091

/-! ### Subsequence Edge Sums and Coordinated Arc Times -/

/-- Sum of consecutive edge weights `∑ m ∈ {m | a ≤ m < b}, w m (m + 1)` along a TSP tour. -/
def subseqEdgeSum {n : ℕ} (w : Fin (n + 2) → Fin (n + 2) → ℝ) (a b : Fin (n + 2)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < b.val),
    w m.castSucc m.succ

theorem subseqEdgeSum_def {n : ℕ} (w : Fin (n + 2) → Fin (n + 2) → ℝ) (a b : Fin (n + 2)) :
    subseqEdgeSum w a b =
      ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < b.val),
        w m.castSucc m.succ :=
  rfl

@[simp, grind =]
theorem subseqEdgeSum_self {n : ℕ} (w : Fin (n + 2) → Fin (n + 2) → ℝ) (a : Fin (n + 2)) :
    subseqEdgeSum w a a = 0 := by
  rw [subseqEdgeSum_def]
  have hemp :
      (Finset.univ.filter fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < a.val) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hemp, Finset.sum_empty]

/-- When `b ≤ a`, the forward subsequence edge sum from `a` to `b` is zero. -/
theorem subseqEdgeSum_of_le {n : ℕ} (w : Fin (n + 2) → Fin (n + 2) → ℝ)
    {a b : Fin (n + 2)} (hba : b ≤ a) :
    subseqEdgeSum w a b = 0 := by
  rw [subseqEdgeSum_def]
  have hemp :
      (Finset.univ.filter fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < b.val) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have hbv : b.val ≤ a.val := hba
    omega
  rw [hemp, Finset.sum_empty]

/-- On an adjacent pair `b.val = a.val + 1`, `subseqEdgeSum w a b` equals the single edge weight
`w a b`. -/
theorem subseqEdgeSum_succ {n : ℕ} (w : Fin (n + 2) → Fin (n + 2) → ℝ)
    {a b : Fin (n + 2)} (hab : b.val = a.val + 1) :
    subseqEdgeSum w a b = w a b := by
  rw [subseqEdgeSum_def]
  let m₀ : Fin (n + 1) := ⟨a.val, by omega⟩
  have hsing :
      (Finset.univ.filter fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < b.val) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, m₀]
    omega
  rw [hsing, Finset.sum_singleton]
  have haeq : m₀.castSucc = a := Fin.ext rfl
  have hbeq : m₀.succ = b := Fin.ext (by simp [m₀, hab])
  rw [haeq, hbeq]

/-- Splitting identity `subseqEdgeSum w a c = subseqEdgeSum w a b + subseqEdgeSum w b c` for
`a ≤ b ≤ c`. -/
theorem subseqEdgeSum_add_split {n : ℕ} (w : Fin (n + 2) → Fin (n + 2) → ℝ)
    {a b c : Fin (n + 2)} (hab : a ≤ b) (hbc : b ≤ c) :
    subseqEdgeSum w a c = subseqEdgeSum w a b + subseqEdgeSum w b c := by
  rw [subseqEdgeSum_def, subseqEdgeSum_def, subseqEdgeSum_def]
  have hdisj :
      Disjoint
        (Finset.univ.filter fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < b.val)
        (Finset.univ.filter fun m : Fin (n + 1) ↦ b.val ≤ m.val ∧ m.val < c.val) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
    omega
  have hunion :
      (Finset.univ.filter fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < c.val) =
        (Finset.univ.filter fun m : Fin (n + 1) ↦ a.val ≤ m.val ∧ m.val < b.val) ∪
          (Finset.univ.filter fun m : Fin (n + 1) ↦ b.val ≤ m.val ∧ m.val < c.val) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have habv : a.val ≤ b.val := hab
    have hbcv : b.val ≤ c.val := hbc
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Summing consecutive edge weights from `0` to `Fin.last (n + 1)` recovers
`tspTourCompletionTime w`. -/
theorem subseqEdgeSum_zero_last {n : ℕ} (w : Fin (n + 2) → Fin (n + 2) → ℝ) :
    subseqEdgeSum w 0 (Fin.last (n + 1)) = tspTourCompletionTime w := by
  rw [subseqEdgeSum_def, tspTourCompletionTime_def]
  have huniv :
      (Finset.univ.filter fun m : Fin (n + 1) ↦
          (0 : Fin (n + 2)).val ≤ m.val ∧ m.val < (Fin.last (n + 1)).val) = Finset.univ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_zero, Nat.zero_le, Fin.val_last,
      true_and, iff_true]
    exact m.isLt
  rw [huniv]

/-- Total drone flight time for launching at position `i`, dropping sequentially at `i + 1, ..., k`,
and recovering at position `j`: `∑_{m=i}^{k-1} d_{m,m+1} + d_{k,j}`. -/
def droneSortieFlightTime {n : ℕ} (d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i k j : Fin (n + 2)) : ℝ :=
  subseqEdgeSum d i k + d k j

theorem droneSortieFlightTime_def {n : ℕ} (d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i k j : Fin (n + 2)) :
    droneSortieFlightTime d i k j = subseqEdgeSum d i k + d k j :=
  rfl

/-- Truck travel time from launch position `i` to recovery position `j` skipping interior
drone drops `i + 1, ..., k`: `t_{i,j}` if `j = k + 1`, and `t_{i,k+1} + ∑_{m=k+1}^{j-1} t_{m,m+1}`
if `j > k + 1`. -/
def truckSubrouteTime {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i k j : Fin (n + 2)) : ℝ :=
  if h : k.val + 1 < n + 2 then
    if j.val = k.val + 1 then t i j
    else t i ⟨k.val + 1, h⟩ + subseqEdgeSum t ⟨k.val + 1, h⟩ j
  else t i j

theorem truckSubrouteTime_def {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i k j : Fin (n + 2)) :
    truckSubrouteTime t i k j =
      if h : k.val + 1 < n + 2 then
        if j.val = k.val + 1 then t i j
        else t i ⟨k.val + 1, h⟩ + subseqEdgeSum t ⟨k.val + 1, h⟩ j
      else t i j :=
  rfl

/-- Unified formula for `truckSubrouteTime t i k j` whenever `k < j`. -/
theorem truckSubrouteTime_eq_of_lt {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ)
    {i k j : Fin (n + 2)} (hkj : k < j) :
    truckSubrouteTime t i k j =
      t i ⟨k.val + 1, by omega⟩ + subseqEdgeSum t ⟨k.val + 1, by omega⟩ j := by
  have hk1 : k.val + 1 < n + 2 := by omega
  rw [truckSubrouteTime_def]
  simp only [hk1, ↓reduceDIte]
  by_cases hj : j.val = k.val + 1
  · have hjeq : j = ⟨k.val + 1, hk1⟩ := Fin.ext hj
    simp [hjeq]
  · simp [hj]

/-- Coordinated tandem arc time `c_{i,j}^k` from launch position `i` to recovery position `j`
under partition node `k`: truck-only traversal when `k = i`, and `max` of drone sortie flight
time and truck subroute time when `k > i`. -/
def coordArcTime {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i k j : Fin (n + 2)) : ℝ :=
  if k = i then subseqEdgeSum t i j
  else max (droneSortieFlightTime d i k j) (truckSubrouteTime t i k j)

theorem coordArcTime_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i k j : Fin (n + 2)) :
    coordArcTime t d i k j =
      if k = i then subseqEdgeSum t i j
      else max (droneSortieFlightTime d i k j) (truckSubrouteTime t i k j) :=
  rfl

@[simp, grind =]
theorem coordArcTime_self {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i j : Fin (n + 2)) :
    coordArcTime t d i i j = subseqEdgeSum t i j := by
  simp [coordArcTime_def]

/-- Second branch of coordinated arc time: when `i < k` and `j = k + 1`, the truck travels
directly from `i` to `j` while the drone visits `i + 1, ..., k`. -/
theorem coordArcTime_of_lt_of_succ {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    {i k j : Fin (n + 2)} (hik : i < k) (hkj : j.val = k.val + 1) :
    coordArcTime t d i k j = max (subseqEdgeSum d i k + d k j) (t i j) := by
  have hki : k ≠ i := hik.ne'
  have hk1 : k.val + 1 < n + 2 := by omega
  simp [coordArcTime_def, hki, droneSortieFlightTime_def, truckSubrouteTime_def, hk1, hkj]

/-- Third branch of coordinated arc time: when `i < k` and `j > k + 1`, the truck skips directly
from `i` to `k + 1` and traverses `k + 1, ..., j`. -/
theorem coordArcTime_of_lt_of_gt_succ {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    {i k j : Fin (n + 2)} (hik : i < k) (hkj : k.val + 1 < j.val) :
    coordArcTime t d i k j =
      max (subseqEdgeSum d i k + d k j)
        (t i ⟨k.val + 1, by omega⟩ + subseqEdgeSum t ⟨k.val + 1, by omega⟩ j) := by
  have hki : k ≠ i := hik.ne'
  have hk1 : k.val + 1 < n + 2 := by omega
  have hne : j.val ≠ k.val + 1 := by omega
  simp [coordArcTime_def, hki, droneSortieFlightTime_def, truckSubrouteTime_def, hk1, hne]

/-! ### Partition Nodes, Optimal Partition Nodes, and Minimum Arc Times -/

/-- Partition-node feasibility along subsequence `(i, ..., j)`: `i ≤ k < j`, and either `k = i`
(drone carried by the truck throughout `(i, ..., j)`, exempt from drone endurance `E` and drop
limit `D`) or `k ≤ i + D` and `coordArcTime t d i k j ≤ E`. -/
def IsPartitionNode {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i k j : Fin (n + 2)) : Prop :=
  i ≤ k ∧ k < j ∧ (k = i ∨ (k.val ≤ i.val + D ∧ coordArcTime t d i k j ≤ E))

theorem isPartitionNode_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i k j : Fin (n + 2)) :
    IsPartitionNode t d D E i k j ↔
      i ≤ k ∧ k < j ∧ (k = i ∨ (k.val ≤ i.val + D ∧ coordArcTime t d i k j ≤ E)) :=
  Iff.rfl

@[simp, grind =]
theorem isPartitionNode_self_iff {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i j : Fin (n + 2)) :
    IsPartitionNode t d D E i i j ↔ i < j := by
  simp [isPartitionNode_def]

/-- For every forward pair `i < j`, `k = i` (carried transit) is a feasible partition node. -/
theorem isPartitionNode_succ {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) {i j : Fin (n + 2)} (hij : i < j) :
    IsPartitionNode t d D E i i j :=
  (isPartitionNode_self_iff t d D E i j).mpr hij

/-- Literal comprehension condition `i ≤ k < j ∧ k ≤ i + D ∧ c_{i,j}^k ≤ E` without exempting
the carried transit `k = i` from the drone flight endurance bound `E`. -/
def IsLiteralEq2PartitionNode {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i k j : Fin (n + 2)) : Prop :=
  i ≤ k ∧ k < j ∧ k.val ≤ i.val + D ∧ coordArcTime t d i k j ≤ E

theorem isLiteralEq2PartitionNode_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i k j : Fin (n + 2)) :
    IsLiteralEq2PartitionNode t d D E i k j ↔
      i ≤ k ∧ k < j ∧ k.val ≤ i.val + D ∧ coordArcTime t d i k j ≤ E :=
  Iff.rfl

/-- Every literal-comprehension partition node satisfies `IsPartitionNode`. -/
theorem IsLiteralEq2PartitionNode.isPartitionNode {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ} {i k j : Fin (n + 2)}
    (h : IsLiteralEq2PartitionNode t d D E i k j) :
    IsPartitionNode t d D E i k j :=
  ⟨h.1, h.2.1, Or.inr h.2.2⟩

/-- When the carried transit satisfies `coordArcTime t d i i j ≤ E`, `IsLiteralEq2PartitionNode`
and `IsPartitionNode` coincide. -/
theorem isLiteralEq2PartitionNode_iff_isPartitionNode {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ} {i k j : Fin (n + 2)}
    (hcarry : coordArcTime t d i i j ≤ E) :
    IsLiteralEq2PartitionNode t d D E i k j ↔ IsPartitionNode t d D E i k j := by
  refine ⟨IsLiteralEq2PartitionNode.isPartitionNode, fun ⟨hik, hkj, hopt⟩ ↦ ?_⟩
  rcases hopt with rfl | hrest
  · exact ⟨hik, hkj, by omega, hcarry⟩
  · exact ⟨hik, hkj, hrest⟩

/-- Optimal partition node `kStar` for subsequence `(i, ..., j)`: `kStar` is a partition node
minimizing `coordArcTime t d i · j` among all partition nodes for `(i, j)`. -/
def IsOptimalPartitionNode {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i kStar j : Fin (n + 2)) : Prop :=
  IsPartitionNode t d D E i kStar j ∧
    ∀ k : Fin (n + 2), IsPartitionNode t d D E i k j →
      coordArcTime t d i kStar j ≤ coordArcTime t d i k j

theorem isOptimalPartitionNode_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i kStar j : Fin (n + 2)) :
    IsOptimalPartitionNode t d D E i kStar j ↔
      IsPartitionNode t d D E i kStar j ∧
        ∀ k : Fin (n + 2), IsPartitionNode t d D E i k j →
          coordArcTime t d i kStar j ≤ coordArcTime t d i k j :=
  Iff.rfl

/-- Finite set of partition nodes for subsequence `(i, ..., j)`. -/
noncomputable def partitionNodeFinset {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (i j : Fin (n + 2)) :
    Finset (Fin (n + 2)) := by
  classical
  exact Finset.univ.filter fun k ↦ IsPartitionNode t d D E i k j

theorem mem_partitionNodeFinset {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) (i j k : Fin (n + 2)) :
    k ∈ partitionNodeFinset t d D E i j ↔ IsPartitionNode t d D E i k j := by
  classical
  simp [partitionNodeFinset]

/-- Whenever `i < j`, the set of partition nodes for `(i, j)` is nonempty (`i` belongs to it). -/
theorem partitionNodeFinset_nonempty {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ) {i j : Fin (n + 2)}
    (hij : i < j) :
    (partitionNodeFinset t d D E i j).Nonempty :=
  ⟨i, (mem_partitionNodeFinset t d D E i j i).mpr (isPartitionNode_succ t d D E hij)⟩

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

/-- Every forward subsequence `(i, ..., j)` with `i < j` admits an optimal partition node. -/
theorem exists_isOptimalPartitionNode {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) {i j : Fin (n + 2)} (hij : i < j) :
    ∃ kStar : Fin (n + 2), IsOptimalPartitionNode t d D E i kStar j := by
  let S := partitionNodeFinset t d D E i j
  have hS : S.Nonempty := partitionNodeFinset_nonempty t d D E hij
  obtain ⟨kStar, hkStar, heq⟩ := finset_exists_mem_eq_inf' hS (fun k ↦ coordArcTime t d i k j)
  refine ⟨kStar, (mem_partitionNodeFinset t d D E i j kStar).mp hkStar, fun k hk ↦ ?_⟩
  rw [← heq]
  exact Finset.inf'_le (fun k ↦ coordArcTime t d i k j)
    ((mem_partitionNodeFinset t d D E i j k).mpr hk)

/-- Minimum coordinated arc time `c_{i,j}` over all partition nodes `k` for `(i, j)`,
returning `⊤` in `WithTop ℝ` when `¬ i < j`. -/
noncomputable def minArcTime {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i j : Fin (n + 2)) : WithTop ℝ :=
  if hij : i < j then
    WithTop.some ((partitionNodeFinset t d D E i j).inf' (partitionNodeFinset_nonempty t d D E hij)
      (fun k ↦ coordArcTime t d i k j))
  else ⊤

theorem minArcTime_def {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) (i j : Fin (n + 2)) :
    minArcTime t d D E i j =
      if hij : i < j then
        WithTop.some ((partitionNodeFinset t d D E i j).inf'
          (partitionNodeFinset_nonempty t d D E hij) (fun k ↦ coordArcTime t d i k j))
      else ⊤ :=
  rfl

@[simp, grind =]
theorem minArcTime_eq_top_of_le {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) {i j : Fin (n + 2)} (hji : j ≤ i) :
    minArcTime t d D E i j = ⊤ := by
  simp [minArcTime_def, not_lt.mpr hji]

/-- For every partition node `k` of `(i, j)`, `minArcTime t d D E i j ≤ coordArcTime t d i k j`. -/
theorem minArcTime_le_of_isPartitionNode {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    (D : ℕ) (E : ℝ) {i k j : Fin (n + 2)} (hk : IsPartitionNode t d D E i k j) :
    minArcTime t d D E i j ≤ (coordArcTime t d i k j : WithTop ℝ) := by
  have hij : i < j := lt_of_le_of_lt hk.1 hk.2.1
  rw [minArcTime_def]
  simp only [hij, ↓reduceDIte, WithTop.coe_le_coe]
  exact Finset.inf'_le (fun m ↦ coordArcTime t d i m j)
    ((mem_partitionNodeFinset t d D E i j k).mpr hk)

/-- Whenever `i < j`, an optimal partition node `kStar` attains `minArcTime t d D E i j`. -/
theorem exists_isOptimalPartitionNode_minArcTime_eq {n : ℕ}
    (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ)
    {i j : Fin (n + 2)} (hij : i < j) :
    ∃ kStar : Fin (n + 2), IsOptimalPartitionNode t d D E i kStar j ∧
      minArcTime t d D E i j = (coordArcTime t d i kStar j : WithTop ℝ) := by
  let S := partitionNodeFinset t d D E i j
  have hS : S.Nonempty := partitionNodeFinset_nonempty t d D E hij
  obtain ⟨kStar, hkStar, heq⟩ := finset_exists_mem_eq_inf' hS (fun k ↦ coordArcTime t d i k j)
  refine ⟨kStar, ⟨(mem_partitionNodeFinset t d D E i j kStar).mp hkStar, fun k hk ↦ ?_⟩, ?_⟩
  · rw [← heq]
    exact Finset.inf'_le (fun m ↦ coordArcTime t d i m j)
      ((mem_partitionNodeFinset t d D E i j k).mpr hk)
  · rw [minArcTime_def]
    simp only [hij, ↓reduceDIte]
    exact congrArg WithTop.some heq

/-- Any optimal partition node `kStar` satisfies
`minArcTime t d D E i j = coordArcTime t d i kStar j`. -/
theorem minArcTime_eq_of_isOptimalPartitionNode {n : ℕ}
    {t d : Fin (n + 2) → Fin (n + 2) → ℝ} {D : ℕ} {E : ℝ}
    {i kStar j : Fin (n + 2)} (hopt : IsOptimalPartitionNode t d D E i kStar j) :
    minArcTime t d D E i j = (coordArcTime t d i kStar j : WithTop ℝ) := by
  have hij : i < j := lt_of_le_of_lt hopt.1.1 hopt.1.2.1
  refine le_antisymm (minArcTime_le_of_isPartitionNode t d D E hopt.1) ?_
  rw [minArcTime_def]
  simp only [hij, ↓reduceDIte, WithTop.coe_le_coe]
  refine Finset.le_inf' _ _ fun k hk ↦ ?_
  exact hopt.2 k ((mem_partitionNodeFinset t d D E i j k).mp hk)

end Papers.arxiv_2403_18091
