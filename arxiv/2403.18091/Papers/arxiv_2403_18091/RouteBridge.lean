module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Schaumann, Abhishake Kundu, Juan
   C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis,
   "The flying sidekick traveling salesman problem with multiple drops: A simple and effective
   heuristic approach", arXiv:2403.18091 (v1), https://arxiv.org/abs/2403.18091. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18091.ShortestPath

/-!
# Translation Bridge from MD-SPP Tour Partitions to Synchronized FSTSP-MD Routes

Exact translation from feasible MD-SPP tour partitions `IsTourPartition` to synchronized
truck-drone tandem routes `IsFeasibleFstspRoute`, proving preservation of total completion time,
exact customer visitation order, uniqueness of the generating TSP tour, leg-level capacity and
endurance feasibility, route chaining, and strict physical endpoint distinctness, from
Schaumann et al. (`arXiv:2403.18091v1`).

## Main declarations

- `Papers.«arxiv-2403.18091».PartitionSegment.toFstspLegs`,
  `Papers.«arxiv-2403.18091».partitionToFstspRoute`: translation of segments and tour partitions
  along $\sigma$ into `FstspLeg.carried` and `FstspLeg.sortie` legs.
- `Papers.«arxiv-2403.18091».fstspRouteCompletionTime_partitionToFstspRoute`: exact equality
  between FSTSP-MD route completion time and MD-SPP partition completion time.
- `Papers.«arxiv-2403.18091».orderedCustomers_partitionToFstspRoute`,
  `Papers.«arxiv-2403.18091».eq_of_partitionToFstspRoute_eq`: exact customer visitation sequence
  `(List.finRange n).map σ` and uniqueness of the generating TSP tour $\sigma$.
- `Papers.«arxiv-2403.18091».isFeasibleFstspRoute_partitionToFstspRoute`,
  `Papers.«arxiv-2403.18091».hasDistinctEndpoints_of_mem_partitionToFstspRoute`,
  `Papers.«arxiv-2403.18091».hasDistinctEndpoints_of_two_le_length`: full route feasibility and
  strict physical endpoint distinctness outside single-segment depot-to-depot sorties.

## Source correspondence

- `\label{def:partition_node}` and `\label{prob:SPP}` (`02_Mainmatter/3_Heuristic.tex`,
  lines 66–68 and 136–138): `PartitionSegment.toFstspLegs`, `partitionToFstspRoute`,
  `fstspRouteCompletionTime_partitionToFstspRoute`, `orderedCustomers_partitionToFstspRoute`,
  `isFeasibleFstspRoute_partitionToFstspRoute`.
- Unique generating TSP tour property (`02_Mainmatter/3_Heuristic.tex`, line 97):
  `eq_of_partitionToFstspRoute_eq`.
- `\label{sec:problem_definition}` vs. `\label{alg:1}` (`02_Mainmatter/2_Literature_Review.tex`,
  lines 61–63, and `02_Mainmatter/3_Heuristic.tex`, lines 172–204):
  `hasDistinctEndpoints_of_mem_partitionToFstspRoute`, `hasDistinctEndpoints_of_two_le_length`.

## Formalization notes

- **Depot-to-depot sortie endpoints (`\label{sec:problem_definition}` vs. `\label{alg:1}`)**
  (`02_Mainmatter/2_Literature_Review.tex`, lines 61–63, and `02_Mainmatter/3_Heuristic.tex`,
  lines 172–204; `arXiv:2403.18091v1`): Positions `0` and `n + 1` both denote depot `0`.
  `isFeasibleFstspRoute_partitionToFstspRoute` translates every MD-SPP tour partition to a feasible
  FSTSP-MD route, while `hasDistinctEndpoints_of_mem_partitionToFstspRoute` and
  `hasDistinctEndpoints_of_two_le_length` establish `FstspLeg.HasDistinctEndpoints` whenever no
  sortie spans `(0, ..., n + 1)` (in particular when `2 ≤ P.length`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18091

/-! ### Route Translation from Tour Partitions to `FstspLeg` -/

/-- Expand a partition segment `seg` along permutation `σ` into `FstspLeg`s: when
`seg.partNode = seg.launch` (carried by the truck), emits one unit-step `FstspLeg.carried` per
consecutive pair `(m, m + 1)` from `seg.launch` to `seg.recovery`; otherwise emits a single
`FstspLeg.sortie` with drone drops `seg.launch + 1 .. seg.partNode` and truck intermediate stops
`seg.partNode + 1 .. seg.recovery - 1`. -/
def PartitionSegment.toFstspLegs {n : ℕ} (σ : Equiv.Perm (Fin n)) (seg : PartitionSegment n) :
    List (FstspLeg n) :=
  if seg.partNode = seg.launch then
    (List.range (seg.recovery.val - seg.launch.val)).attach.map fun k ↦
      if hk : seg.launch.val + k.1 + 1 < n + 2 then
        let m : Fin (n + 2) := ⟨seg.launch.val + k.1, by omega⟩
        let m' : Fin (n + 2) := ⟨seg.launch.val + k.1 + 1, hk⟩
        FstspLeg.carried (tspTourLoc σ m) (tspTourLoc σ m')
      else
        FstspLeg.carried 0 0
  else
    match n with
    | 0 => []
    | m + 1 =>
      let σ' : Equiv.Perm (Fin (m + 1)) := σ
      let drops : List (Fin (m + 1)) :=
        (List.range (seg.partNode.val - seg.launch.val)).attach.map fun k ↦
          if hk : seg.launch.val + k.1 < m + 1 then
            σ' ⟨seg.launch.val + k.1, hk⟩
          else σ' ⟨0, Nat.zero_lt_succ m⟩
      let truckMid : List (Fin (m + 1)) :=
        (List.range (seg.recovery.val - seg.partNode.val - 1)).attach.map fun k ↦
          if hk : seg.partNode.val + k.1 < m + 1 then
            σ' ⟨seg.partNode.val + k.1, hk⟩
          else σ' ⟨0, Nat.zero_lt_succ m⟩
      [FstspLeg.sortie (tspTourLoc σ' seg.launch) (tspTourLoc σ' seg.recovery) drops truckMid]

/-- Translate an entire tour partition `P` along permutation `σ` into a list of FSTSP-MD legs. -/
def partitionToFstspRoute {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : List (PartitionSegment n)) :
    List (FstspLeg n) :=
  P.flatMap (PartitionSegment.toFstspLegs σ)

theorem partitionToFstspRoute_def {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : List (PartitionSegment n)) :
    partitionToFstspRoute σ P = P.flatMap (PartitionSegment.toFstspLegs σ) :=
  rfl

@[simp, grind =]
theorem partitionToFstspRoute_nil {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    partitionToFstspRoute σ [] = [] :=
  rfl

@[simp]
theorem partitionToFstspRoute_singleton {n : ℕ} (σ : Equiv.Perm (Fin n))
    (seg : PartitionSegment n) :
    partitionToFstspRoute σ [seg] = seg.toFstspLegs σ :=
  List.flatMap_singleton _ _

@[simp]
theorem partitionToFstspRoute_append {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P Q : List (PartitionSegment n)) :
    partitionToFstspRoute σ (P ++ Q) =
      partitionToFstspRoute σ P ++ partitionToFstspRoute σ Q :=
  List.flatMap_append

/-! ### Internal Slice Helpers and Completion-Time Equivalence -/

private lemma list_attach_map_eq_map {α β : Type*} (l : List α) (f : {x : α // x ∈ l} → β)
    (g : α → β) (hfg : ∀ x (hx : x ∈ l), f ⟨x, hx⟩ = g x) :
    l.attach.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg₂ (· :: ·) (hfg a List.mem_cons_self)
      (ih (fun x ↦ f ⟨x.1, List.mem_cons_of_mem a x.2⟩)
        fun x hx ↦ hfg x (List.mem_cons_of_mem a hx))

private def carriedStepLegs {n : ℕ} (σ : Equiv.Perm (Fin n)) (start len : ℕ) :
    List (FstspLeg n) :=
  (List.range len).map fun k ↦
    if hk : start + k + 1 < n + 2 then
      FstspLeg.carried (tspTourLoc σ ⟨start + k, by omega⟩)
        (tspTourLoc σ ⟨start + k + 1, hk⟩)
    else FstspLeg.carried 0 0

private def tourCustomerSlice {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (start len : ℕ) :
    List (Fin (m + 1)) :=
  (List.range len).map fun k ↦
    if hk : start + k < m + 1 then σ ⟨start + k, hk⟩
    else σ ⟨0, Nat.zero_lt_succ m⟩

private lemma carriedStepLegs_succ {n : ℕ} (σ : Equiv.Perm (Fin n))
    {start : ℕ} (h : start + 1 < n + 2) (len : ℕ) :
    carriedStepLegs σ start (len + 1) =
      FstspLeg.carried (tspTourLoc σ ⟨start, by omega⟩) (tspTourLoc σ ⟨start + 1, h⟩) ::
        carriedStepLegs σ (start + 1) len := by
  simp only [carriedStepLegs, List.range_succ_eq_map, List.map_cons, List.map_map,
    add_zero, h, ↓reduceDIte]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply, show start + (k + 1) = start + 1 + k by omega]

private lemma tourCustomerSlice_succ {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {start : ℕ} (h : start < m + 1) (len : ℕ) :
    tourCustomerSlice σ start (len + 1) =
      σ ⟨start, h⟩ :: tourCustomerSlice σ (start + 1) len := by
  simp only [tourCustomerSlice, List.range_succ_eq_map, List.map_cons, List.map_map,
    add_zero, h, ↓reduceDIte]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply, show start + (k + 1) = start + 1 + k by omega]

private lemma tourCustomerSlice_add {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (start len₁ len₂ : ℕ) :
    tourCustomerSlice σ start (len₁ + len₂) =
      tourCustomerSlice σ start len₁ ++ tourCustomerSlice σ (start + len₁) len₂ := by
  simp only [tourCustomerSlice, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply, show start + (len₁ + k) = start + len₁ + k by omega]

private lemma partNode_eq_launch_of_isPartitionNode_zero
    {t d : Fin 2 → Fin 2 → ℝ} {D : ℕ} {E : ℝ} (seg : PartitionSegment 0)
    (hpart : IsPartitionNode t d D E seg.launch seg.partNode seg.recovery) :
    seg.partNode = seg.launch := by
  have hl := hpart.1; have hr := hpart.2.1; exact Fin.ext (by omega)

private lemma partitionSegment_toFstspLegs_carried_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (seg : PartitionSegment n) (heq : seg.partNode = seg.launch) :
    seg.toFstspLegs σ =
      carriedStepLegs σ seg.launch.val (seg.recovery.val - seg.launch.val) := by
  unfold PartitionSegment.toFstspLegs carriedStepLegs
  simp only [heq, ↓reduceIte]
  exact list_attach_map_eq_map _ _ _ fun _ _ ↦ rfl

private lemma partitionSegment_toFstspLegs_sortie_eq {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (seg : PartitionSegment (m + 1)) (hne : seg.partNode ≠ seg.launch) :
    seg.toFstspLegs σ =
      [FstspLeg.sortie (tspTourLoc σ seg.launch) (tspTourLoc σ seg.recovery)
        (tourCustomerSlice σ seg.launch.val (seg.partNode.val - seg.launch.val))
        (tourCustomerSlice σ seg.partNode.val (seg.recovery.val - seg.partNode.val - 1))] := by
  unfold PartitionSegment.toFstspLegs tourCustomerSlice
  simp only [hne, ↓reduceIte]
  congr 2 <;> exact list_attach_map_eq_map _ _ _ fun _ _ ↦ rfl

private lemma succ_apply_eq_tspTourLoc {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {k : ℕ} (hk : k < m + 1) :
    (σ ⟨k, hk⟩).succ = tspTourLoc σ ⟨k + 1, by omega⟩ := by
  simpa using (tspTourLoc_succ_castSucc σ ⟨k, hk⟩).symm

private lemma pathTravelTime_tourCustomerSlice {m : ℕ} (w : Fin (m + 2) → Fin (m + 2) → ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) (b : Fin (m + 3)) :
    ∀ (d : ℕ) (u : Fin (m + 2)) (x y : Fin (m + 3))
      (hyx : y.val = x.val + (d + 1)) (hy : y.val ≤ m + 1),
      pathTravelTime w u (tourCustomerSlice σ x.val (d + 1)) (tspTourLoc σ b) =
        w u (tspTourLoc σ ⟨x.val + 1, by omega⟩) +
          subseqEdgeSum (tourTime w σ) ⟨x.val + 1, by omega⟩ y +
          tourTime w σ y b := by
  intro d
  induction d with
  | zero =>
    intro u x y hyx hy
    have hx : x.val < m + 1 := by omega
    rw [tourCustomerSlice_succ σ hx 0]
    simp only [tourCustomerSlice, List.range_zero, List.map_nil, pathTravelTime_cons,
      pathTravelTime_nil, succ_apply_eq_tspTourLoc σ hx]
    have hxy : (⟨x.val + 1, by omega⟩ : Fin (m + 3)) = y := Fin.ext (by simp; omega)
    rw [hxy, subseqEdgeSum_self, add_zero, tourTime_apply]
  | succ d' ih =>
    intro u x y hyx hy
    have hx : x.val < m + 1 := by omega
    let x₁ : Fin (m + 3) := ⟨x.val + 1, by omega⟩
    let x₂ : Fin (m + 3) := ⟨x.val + 2, by omega⟩
    rw [tourCustomerSlice_succ σ hx (d' + 1), pathTravelTime_cons, succ_apply_eq_tspTourLoc σ hx]
    have hih := ih (tspTourLoc σ x₁) x₁ y (by simp [x₁]; omega) hy
    dsimp only [x₁] at hih
    rw [hih]
    have hsplit := subseqEdgeSum_add_split (tourTime w σ)
      (a := x₁) (b := x₂) (c := y) (Fin.mk_le_mk.mpr (Nat.le_succ _))
      (Fin.mk_le_mk.mpr (by omega))
    have hsucc := subseqEdgeSum_succ (tourTime w σ) (a := x₁) (b := x₂) rfl
    rw [hsplit, hsucc]
    simp only [tourTime_apply]
    dsimp only [x₁, x₂]
    ring

private lemma fstspRouteCompletionTime_carriedStepLegs {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n)) (b : Fin (n + 2)) :
    ∀ (d : ℕ) (a : Fin (n + 2)), a.val + d = b.val →
      fstspRouteCompletionTime tLoc dLoc (carriedStepLegs σ a.val d) =
        subseqEdgeSum (tourTime tLoc σ) a b := by
  intro d
  induction d with
  | zero =>
    intro a had
    simp [carriedStepLegs, show a = b from Fin.ext had]
  | succ d' ih =>
    intro a had
    have ha1 : a.val + 1 < n + 2 := by have := b.isLt; omega
    let a' : Fin (n + 2) := ⟨a.val + 1, ha1⟩
    rw [carriedStepLegs_succ σ ha1 d', fstspRouteCompletionTime_cons,
      FstspLeg.duration_carried, ih a' (by simp [a']; omega)]
    have hsplit := subseqEdgeSum_add_split (tourTime tLoc σ)
      (a := a) (b := a') (c := b) (Fin.mk_le_mk.mpr (Nat.le_succ _))
      (Fin.mk_le_mk.mpr (by omega))
    rw [hsplit, subseqEdgeSum_succ (tourTime tLoc σ) (a := a) (b := a') rfl, tourTime_apply]

private lemma coordArcTime_partitionSegment_toFstspLegs {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    {D : ℕ} {E : ℝ} (seg : PartitionSegment n)
    (hpart : IsPartitionNode (tourTime tLoc σ) (tourTime dLoc σ) D E
      seg.launch seg.partNode seg.recovery) :
    fstspRouteCompletionTime tLoc dLoc (seg.toFstspLegs σ) =
      coordArcTime (tourTime tLoc σ) (tourTime dLoc σ) seg.launch seg.partNode seg.recovery := by
  have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
  by_cases heq : seg.partNode = seg.launch
  · rw [partitionSegment_toFstspLegs_carried_eq σ seg heq, heq, coordArcTime_self]
    exact fstspRouteCompletionTime_carriedStepLegs tLoc dLoc σ seg.recovery
      (seg.recovery.val - seg.launch.val) seg.launch (by omega)
  · cases n with
    | zero => exact absurd (partNode_eq_launch_of_isPartitionNode_zero seg hpart) heq
    | succ m =>
      have hlt_k : seg.launch < seg.partNode := lt_of_le_of_ne hpart.1 (Ne.symm heq)
      have hlt_kj : seg.partNode < seg.recovery := hpart.2.1
      rw [partitionSegment_toFstspLegs_sortie_eq σ seg heq, fstspRouteCompletionTime_cons,
        fstspRouteCompletionTime_nil, add_zero, FstspLeg.duration_sortie,
        FstspLeg.droneFlightTime_sortie, FstspLeg.truckTravelTime_sortie]
      have hdr :
          pathTravelTime dLoc (tspTourLoc σ seg.launch)
            (tourCustomerSlice σ seg.launch.val (seg.partNode.val - seg.launch.val))
            (tspTourLoc σ seg.recovery) =
            droneSortieFlightTime (tourTime dLoc σ) seg.launch seg.partNode seg.recovery := by
        obtain ⟨d, hd⟩ : ∃ d, seg.partNode.val - seg.launch.val = d + 1 :=
          ⟨seg.partNode.val - seg.launch.val - 1, by omega⟩
        have hpn_le : seg.partNode.val ≤ m + 1 := by
          have := seg.recovery.isLt; have : seg.partNode.val < seg.recovery.val := hlt_kj; omega
        rw [hd, pathTravelTime_tourCustomerSlice dLoc σ seg.recovery d
          (tspTourLoc σ seg.launch) seg.launch seg.partNode
          (by have : seg.launch.val < seg.partNode.val := hlt_k; omega) hpn_le]
        let i₁ : Fin (m + 3) := ⟨seg.launch.val + 1, by omega⟩
        rw [droneSortieFlightTime_def, subseqEdgeSum_add_split (tourTime dLoc σ)
          (a := seg.launch) (b := i₁) (c := seg.partNode) (Fin.mk_le_mk.mpr (Nat.le_succ _))
          (Fin.mk_le_mk.mpr hlt_k),
          subseqEdgeSum_succ (tourTime dLoc σ) (a := seg.launch) (b := i₁) rfl, tourTime_apply]
        rfl
      have htr :
          pathTravelTime tLoc (tspTourLoc σ seg.launch)
            (tourCustomerSlice σ seg.partNode.val (seg.recovery.val - seg.partNode.val - 1))
            (tspTourLoc σ seg.recovery) =
            truckSubrouteTime (tourTime tLoc σ) seg.launch seg.partNode seg.recovery := by
        rw [truckSubrouteTime_eq_of_lt (tourTime tLoc σ) hlt_kj]
        by_cases hsucc : seg.recovery.val = seg.partNode.val + 1
        · simp [show seg.recovery.val - seg.partNode.val - 1 = 0 by omega, tourCustomerSlice,
            show (⟨seg.partNode.val + 1, by omega⟩ : Fin (m + 3)) = seg.recovery from
              Fin.ext hsucc.symm]
        · obtain ⟨d, hd⟩ : ∃ d, seg.recovery.val - seg.partNode.val - 1 = d + 1 :=
            ⟨seg.recovery.val - seg.partNode.val - 2, by omega⟩
          let y : Fin (m + 3) := ⟨seg.recovery.val - 1, by omega⟩
          let k₁ : Fin (m + 3) := ⟨seg.partNode.val + 1, by omega⟩
          rw [hd, pathTravelTime_tourCustomerSlice tLoc σ seg.recovery d
            (tspTourLoc σ seg.launch) seg.partNode y
            (by simp [y]; omega) (by have := seg.recovery.isLt; simp [y]; omega),
            subseqEdgeSum_add_split (tourTime tLoc σ) (a := k₁) (b := y) (c := seg.recovery)
              (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (Nat.sub_le _ _)),
            subseqEdgeSum_succ (tourTime tLoc σ) (a := y) (b := seg.recovery) (by simp [y]; omega)]
          simp only [tourTime_apply, k₁]
          ring
      simp [hdr, htr, coordArcTime_def, heq]

/-- The FSTSP-MD route completion time of `partitionToFstspRoute σ P` equals the MD-SPP
partition completion time of `P` for every feasible partition prefix `P`. -/
theorem fstspRouteCompletionTime_partitionToFstspRoute {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    {D : ℕ} {E : ℝ} {r : Fin (n + 2)} {P : List (PartitionSegment n)}
    (hP : IsPartitionPrefix (tourTime tLoc σ) (tourTime dLoc σ) D E r P) :
    fstspRouteCompletionTime tLoc dLoc (partitionToFstspRoute σ P) =
      partitionCompletionTime (tourTime tLoc σ) (tourTime dLoc σ) P := by
  induction P using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton P' seg ih =>
    rw [isPartitionPrefix_snoc] at hP
    rcases hP with ⟨hP', _, hpart⟩
    simp only [partitionToFstspRoute_append, partitionToFstspRoute_singleton,
      fstspRouteCompletionTime_append, partitionCompletionTime_append,
      partitionCompletionTime_cons, partitionCompletionTime_nil, add_zero]
    rw [ih hP', coordArcTime_partitionSegment_toFstspLegs tLoc dLoc σ seg hpart]

/-! ### Ordered Customer Visitation and Tour Uniqueness -/

private lemma tspTourLoc_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n + 2)) :
    tspTourLoc σ i = 0 ↔ i.val = 0 ∨ i.val = n + 1 := by
  by_cases h0 : i.val = 0
  · simp [show i = 0 from Fin.ext h0]
  · by_cases hn : i.val = n + 1
    · simp [show i = Fin.last (n + 1) from Fin.ext hn]
    · let c : Fin n := ⟨i.val - 1, by omega⟩
      have hic : i = c.succ.castSucc := Fin.ext (by simp [c]; omega)
      rw [hic, tspTourLoc_succ_castSucc]
      simp [Fin.succ_ne_zero, c.isLt.ne]

private lemma tspTourLoc_inj_interior {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i j : Fin (n + 2)} (hi0 : i.val ≠ 0) (hin : i.val ≠ n + 1)
    (hj0 : j.val ≠ 0) (hjn : j.val ≠ n + 1)
    (heq : tspTourLoc σ i = tspTourLoc σ j) : i = j := by
  let ci : Fin n := ⟨i.val - 1, by omega⟩
  let cj : Fin n := ⟨j.val - 1, by omega⟩
  have hie : i = ci.succ.castSucc := Fin.ext (by simp [ci]; omega)
  have hje : j = cj.succ.castSucc := Fin.ext (by simp [cj]; omega)
  rw [hie, hje, tspTourLoc_succ_castSucc, tspTourLoc_succ_castSucc] at heq
  rw [hie, hje, σ.injective (Fin.succ_injective _ heq)]

private lemma tspTourLoc_eq_of_lt_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i j : Fin (n + 2)} (hij : i < j) :
    tspTourLoc σ i = tspTourLoc σ j ↔ i = 0 ∧ j = Fin.last (n + 1) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hi, hj⟩ ↦ by simp [hi, hj]⟩
  by_cases h0 : tspTourLoc σ i = 0
  · have hj0 : tspTourLoc σ j = 0 := heq.symm.trans h0
    rw [tspTourLoc_eq_zero_iff] at h0 hj0
    have hlt : i.val < j.val := hij
    have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hj1 : j = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    exact ⟨hi0, hj1⟩
  · have hj0 : ¬ tspTourLoc σ j = 0 := fun h ↦ h0 (heq.trans h)
    rw [tspTourLoc_eq_zero_iff, not_or] at h0 hj0
    exact absurd (tspTourLoc_inj_interior σ h0.1 h0.2 hj0.1 hj0.2 heq) hij.ne

private lemma locToCustomerList_tspTourLoc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (n + 2)) (hi0 : 0 < i.val) :
    locToCustomerList (tspTourLoc σ i) =
      if hi : i.val < n + 1 then [σ ⟨i.val - 1, by omega⟩] else [] := by
  by_cases hi : i.val < n + 1
  · let c : Fin n := ⟨i.val - 1, by omega⟩
    have hie : i = c.succ.castSucc := Fin.ext (by simp [c]; omega)
    have hloc : tspTourLoc σ i = (σ c).succ := by rw [hie, tspTourLoc_succ_castSucc]
    rw [hloc, locToCustomerList_succ]
    simp only [hi, ↓reduceDIte]
    rfl
  · have hlast : i = Fin.last (n + 1) := Fin.ext (by have := i.isLt; simp; omega)
    have hloc : tspTourLoc σ i = 0 := by rw [hlast, tspTourLoc_last]
    rw [hloc, locToCustomerList_zero]
    simp only [hi, ↓reduceDIte]

private lemma orderedCustomers_carriedStepLegs {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (b : Fin (m + 3)) :
    ∀ (d : ℕ) (a : Fin (m + 3)), a.val + d = b.val →
      (carriedStepLegs σ a.val d).flatMap FstspLeg.orderedCustomers =
        tourCustomerSlice σ a.val (min b.val (m + 1) - a.val) := by
  intro d
  induction d with
  | zero =>
    intro a had
    have hzero : min b.val (m + 1) - a.val = 0 := by omega
    simp [carriedStepLegs, tourCustomerSlice, hzero]
  | succ d' ih =>
    intro a had
    have ha1 : a.val + 1 < m + 3 := by have := b.isLt; omega
    let a' : Fin (m + 3) := ⟨a.val + 1, ha1⟩
    rw [carriedStepLegs_succ σ ha1 d', List.flatMap_cons, ih a' (by simp [a']; omega)]
    have hhead :
        (FstspLeg.carried (tspTourLoc σ ⟨a.val, by omega⟩) (tspTourLoc σ a')).orderedCustomers =
          locToCustomerList (tspTourLoc σ a') := rfl
    rw [hhead, locToCustomerList_tspTourLoc σ a' (by simp [a'])]
    by_cases ha_lt : a.val < m + 1
    · have ha'lt : a'.val < m + 2 := by simp [a']; omega
      have hmin : min b.val (m + 1) - a.val = (min b.val (m + 1) - a'.val) + 1 := by
        simp [a']; omega
      rw [hmin, tourCustomerSlice_succ σ ha_lt]
      simp [ha'lt, a']
    · have ha'nlt : ¬ a'.val < m + 2 := by simp [a']; omega
      have hz1 : min b.val (m + 1) - a'.val = 0 := by simp [a']; omega
      have hz2 : min b.val (m + 1) - a.val = 0 := by omega
      simp [ha'nlt, hz1, hz2, tourCustomerSlice]

private lemma partitionSegment_toFstspLegs_orderedCustomers_succ {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) {tLoc dLoc : Fin (m + 2) → Fin (m + 2) → ℝ}
    {D : ℕ} {E : ℝ} (seg : PartitionSegment (m + 1))
    (hpart : IsPartitionNode (tourTime tLoc σ) (tourTime dLoc σ) D E
      seg.launch seg.partNode seg.recovery) :
    (seg.toFstspLegs σ).flatMap FstspLeg.orderedCustomers =
      tourCustomerSlice σ seg.launch.val (min seg.recovery.val (m + 1) - seg.launch.val) := by
  have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
  by_cases heq : seg.partNode = seg.launch
  · rw [partitionSegment_toFstspLegs_carried_eq σ seg heq]
    exact orderedCustomers_carriedStepLegs σ seg.recovery
      (seg.recovery.val - seg.launch.val) seg.launch (by omega)
  · have hlt_k : seg.launch < seg.partNode := lt_of_le_of_ne hpart.1 (Ne.symm heq)
    have hb : seg.launch.val < seg.partNode.val ∧ seg.partNode.val < seg.recovery.val ∧
        seg.recovery.val < m + 3 := ⟨hlt_k, hpart.2.1, seg.recovery.isLt⟩
    rw [partitionSegment_toFstspLegs_sortie_eq σ seg heq, List.flatMap_singleton]
    change tourCustomerSlice σ seg.launch.val (seg.partNode.val - seg.launch.val) ++
        tourCustomerSlice σ seg.partNode.val (seg.recovery.val - seg.partNode.val - 1) ++
        locToCustomerList (tspTourLoc σ seg.recovery) = _
    have hmerge :
        tourCustomerSlice σ seg.launch.val (seg.partNode.val - seg.launch.val) ++
          tourCustomerSlice σ seg.partNode.val (seg.recovery.val - seg.partNode.val - 1) =
          tourCustomerSlice σ seg.launch.val (seg.recovery.val - 1 - seg.launch.val) := by
      have hadd := tourCustomerSlice_add σ seg.launch.val
        (seg.partNode.val - seg.launch.val) (seg.recovery.val - seg.partNode.val - 1)
      rw [show seg.partNode.val - seg.launch.val + (seg.recovery.val - seg.partNode.val - 1) =
          seg.recovery.val - 1 - seg.launch.val by omega,
        show seg.launch.val + (seg.partNode.val - seg.launch.val) = seg.partNode.val by omega]
        at hadd
      exact hadd.symm
    rw [hmerge, locToCustomerList_tspTourLoc σ seg.recovery (by omega)]
    by_cases hr : seg.recovery.val < m + 2
    · have hrc : seg.recovery.val - 1 < m + 1 := by omega
      have hsing : [σ ⟨seg.recovery.val - 1, hrc⟩] =
          tourCustomerSlice σ (seg.recovery.val - 1) 1 := (tourCustomerSlice_succ σ hrc 0).symm
      simp only [hr, ↓reduceDIte, hsing,
        show min seg.recovery.val (m + 1) - seg.launch.val =
          (seg.recovery.val - 1 - seg.launch.val) + 1 by omega,
        tourCustomerSlice_add,
        show seg.launch.val + (seg.recovery.val - 1 - seg.launch.val) =
          seg.recovery.val - 1 by omega]
    · simp [hr, show min seg.recovery.val (m + 1) - seg.launch.val =
        seg.recovery.val - 1 - seg.launch.val by omega]

/-- Every feasible full tour partition `P` along permutation `σ` translates to an FSTSP-MD route
whose ordered customer visitation sequence equals `(List.finRange n).map σ`. -/
theorem orderedCustomers_partitionToFstspRoute {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    {D : ℕ} {E : ℝ} {P : List (PartitionSegment n)}
    (hP : IsTourPartition (tourTime tLoc σ) (tourTime dLoc σ) D E P) :
    (partitionToFstspRoute σ P).flatMap FstspLeg.orderedCustomers =
      (List.finRange n).map σ := by
  cases n with
  | zero =>
    cases P using List.reverseRecOn with
    | nil =>
      rw [isTourPartition_def, isPartitionPrefix_nil] at hP
      exact absurd (congrArg Fin.val hP) Nat.one_ne_zero
    | append_singleton P' seg =>
      rw [isTourPartition_def, isPartitionPrefix_snoc] at hP
      rcases hP with ⟨hP', hrec, hpart⟩
      have heq := partNode_eq_launch_of_isPartitionNode_zero seg hpart
      have hlt : seg.launch.val < seg.recovery.val := lt_of_le_of_lt hpart.1 hpart.2.1
      have hl0 : seg.launch = 0 := Fin.ext (by simp; omega)
      have hP'0 : P' = [] := isPartitionPrefix_zero_iff.mp (hl0 ▸ hP')
      subst hP'0
      rw [List.nil_append, partitionToFstspRoute_singleton,
        partitionSegment_toFstspLegs_carried_eq σ seg heq, hl0, hrec]
      change (carriedStepLegs σ 0 1).flatMap FstspLeg.orderedCustomers = []
      rw [carriedStepLegs_succ σ (by decide) 0]
      simp only [carriedStepLegs, List.range_zero, List.map_nil, List.flatMap_singleton,
        FstspLeg.orderedCustomers_carried, dite_eq_left_iff]
      exact fun h ↦ absurd (tspTourLoc_last σ) h
  | succ m =>
    have hgen :
        ∀ (r : Fin (m + 3)) (Q : List (PartitionSegment (m + 1))),
          IsPartitionPrefix (tourTime tLoc σ) (tourTime dLoc σ) D E r Q →
          (partitionToFstspRoute σ Q).flatMap FstspLeg.orderedCustomers =
            tourCustomerSlice σ 0 (min r.val (m + 1)) := by
      intro r Q hQ
      induction Q using List.reverseRecOn generalizing r with
      | nil =>
        rw [isPartitionPrefix_nil] at hQ
        subst hQ
        simp [tourCustomerSlice]
      | append_singleton Q' seg ih =>
        rw [isPartitionPrefix_snoc] at hQ
        rcases hQ with ⟨hQ', rfl, hpart⟩
        rw [partitionToFstspRoute_append, partitionToFstspRoute_singleton, List.flatMap_append,
          ih seg.launch hQ', partitionSegment_toFstspLegs_orderedCustomers_succ σ seg hpart]
        have hlt : seg.launch.val < seg.recovery.val := lt_of_le_of_lt hpart.1 hpart.2.1
        by_cases hln : seg.launch.val ≤ m + 1
        · have hmin1 : min seg.launch.val (m + 1) = seg.launch.val := min_eq_left hln
          have hadd : seg.launch.val + (min seg.recovery.val (m + 1) - seg.launch.val) =
              min seg.recovery.val (m + 1) := by omega
          rw [hmin1, ← hadd, tourCustomerSlice_add, zero_add, Nat.add_sub_cancel_left]
        · simp [min_eq_right (show m + 1 ≤ seg.launch.val by omega),
            min_eq_right (show m + 1 ≤ seg.recovery.val by omega),
            show m + 1 - seg.launch.val = 0 by omega, tourCustomerSlice]
    rw [hgen (Fin.last (m + 2)) P hP, show min (Fin.last (m + 2)).val (m + 1) = m + 1 by simp]
    refine List.ext_getElem (by simp [tourCustomerSlice]) fun i h₁ _ ↦ ?_
    have hi : i < m + 1 := by simpa [tourCustomerSlice] using h₁
    simp only [tourCustomerSlice, List.getElem_map, List.getElem_range, List.getElem_finRange,
      zero_add, hi, ↓reduceDIte]
    rfl

/-- Each FSTSP-MD route generated via partition nodes determines its underlying customer
permutation `σ` uniquely: if two feasible tour partitions along `σ₁` and `σ₂` translate to the
same FSTSP-MD route, then `σ₁ = σ₂`. -/
theorem eq_of_partitionToFstspRoute_eq {n : ℕ}
    {tLoc₁ dLoc₁ tLoc₂ dLoc₂ : Fin (n + 1) → Fin (n + 1) → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {D₁ D₂ : ℕ} {E₁ E₂ : ℝ}
    {P₁ P₂ : List (PartitionSegment n)}
    (hP₁ : IsTourPartition (tourTime tLoc₁ σ₁) (tourTime dLoc₁ σ₁) D₁ E₁ P₁)
    (hP₂ : IsTourPartition (tourTime tLoc₂ σ₂) (tourTime dLoc₂ σ₂) D₂ E₂ P₂)
    (hroute : partitionToFstspRoute σ₁ P₁ = partitionToFstspRoute σ₂ P₂) :
    σ₁ = σ₂ := by
  have hcust : (List.finRange n).map σ₁ = (List.finRange n).map σ₂ := by
    rw [← orderedCustomers_partitionToFstspRoute tLoc₁ dLoc₁ σ₁ hP₁,
      ← orderedCustomers_partitionToFstspRoute tLoc₂ dLoc₂ σ₂ hP₂, hroute]
  refine Equiv.ext fun c ↦ ?_
  exact List.map_eq_map_iff.mp hcust c (List.mem_finRange c)

/-! ### Route Chaining, Full Feasibility, and Distinct Physical Endpoints -/

private lemma partitionSegment_toFstspLegs_endpoints_chain {n : ℕ} (σ : Equiv.Perm (Fin n))
    {tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ} {D : ℕ} {E : ℝ} (seg : PartitionSegment n)
    (hpart : IsPartitionNode (tourTime tLoc σ) (tourTime dLoc σ) D E
      seg.launch seg.partNode seg.recovery) :
    ∃ hne : seg.toFstspLegs σ ≠ [],
      ((seg.toFstspLegs σ).head hne).startLoc = tspTourLoc σ seg.launch ∧
      ((seg.toFstspLegs σ).getLast hne).endLoc = tspTourLoc σ seg.recovery ∧
      (seg.toFstspLegs σ).IsChain (fun l₁ l₂ ↦ l₁.endLoc = l₂.startLoc) := by
  have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
  by_cases heq : seg.partNode = seg.launch
  · obtain ⟨d, hd⟩ : ∃ d, seg.recovery.val - seg.launch.val = d + 1 :=
      ⟨seg.recovery.val - seg.launch.val - 1, by omega⟩
    have hcar := partitionSegment_toFstspLegs_carried_eq σ seg heq
    have hne : seg.toFstspLegs σ ≠ [] := by simp [hcar, hd, carriedStepLegs]
    refine ⟨hne, ?_, ?_, ?_⟩
    · have hl1 : seg.launch.val + 1 < n + 2 := by omega
      have hhead : (seg.toFstspLegs σ).head hne =
          FstspLeg.carried (tspTourLoc σ seg.launch) (tspTourLoc σ ⟨seg.launch.val + 1, hl1⟩) := by
        simp [hcar, hd, carriedStepLegs_succ σ hl1 d]
      rw [hhead, FstspLeg.startLoc_carried]
    · rw [List.getLast_eq_getElem]
      have hmem :
          (seg.toFstspLegs σ)[(seg.toFstspLegs σ).length - 1]'(Nat.sub_lt
              (List.length_pos_iff.mpr hne) Nat.zero_lt_one) =
            FstspLeg.carried (tspTourLoc σ ⟨seg.launch.val + d, by omega⟩)
              (tspTourLoc σ seg.recovery) := by
        simp only [hcar, hd, carriedStepLegs, List.length_map, List.length_range,
          Nat.add_sub_cancel, List.getElem_map, List.getElem_range]
        have hld : seg.launch.val + d + 1 < n + 2 := by omega
        simp only [hld, ↓reduceDIte]
        exact congrArg _ (congrArg _ (Fin.ext (by simp; omega)))
      rw [hmem, FstspLeg.endLoc_carried]
    · rw [hcar, List.isChain_iff_getElem]
      intro i hi
      simp only [carriedStepLegs, List.length_map, List.length_range] at hi
      have hi1 : seg.launch.val + i + 1 < n + 2 := by omega
      have hi2 : seg.launch.val + (i + 1) + 1 < n + 2 := by omega
      simp only [carriedStepLegs, List.getElem_map, List.getElem_range, hi1, hi2, ↓reduceDIte,
        FstspLeg.endLoc_carried, FstspLeg.startLoc_carried]
      rfl
  · cases n with
    | zero => exact absurd (partNode_eq_launch_of_isPartitionNode_zero seg hpart) heq
    | succ m => simp [partitionSegment_toFstspLegs_sortie_eq σ seg heq]

private lemma partitionSegment_toFstspLegs_isFeasible {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    {D : ℕ} {E : ℝ} (seg : PartitionSegment n)
    (hpart : IsPartitionNode (tourTime tLoc σ) (tourTime dLoc σ) D E
      seg.launch seg.partNode seg.recovery)
    (hdis : tspTourLoc σ seg.launch ≠ tspTourLoc σ seg.recovery ∨ tspTourLoc σ seg.launch = 0) :
    ∀ leg ∈ seg.toFstspLegs σ, leg.IsFeasible tLoc dLoc D E := by
  by_cases heq : seg.partNode = seg.launch
  · rw [partitionSegment_toFstspLegs_carried_eq σ seg heq]
    simp only [carriedStepLegs, List.mem_map, List.mem_range]
    rintro leg ⟨k, _, rfl⟩
    split_ifs <;> simp
  · cases n with
    | zero => exact absurd (partNode_eq_launch_of_isPartitionNode_zero seg hpart) heq
    | succ m =>
      have hlt_k : seg.launch < seg.partNode := lt_of_le_of_ne hpart.1 (Ne.symm heq)
      rcases hpart.2.2 with h1 | ⟨hD, hcoord⟩
      · exact absurd h1 heq
      · have hdur := coordArcTime_partitionSegment_toFstspLegs tLoc dLoc σ seg hpart
        rw [partitionSegment_toFstspLegs_sortie_eq σ seg heq] at hdur ⊢
        simp only [List.mem_singleton]
        rintro leg rfl
        rw [fstspRouteCompletionTime_cons, fstspRouteCompletionTime_nil, add_zero] at hdur
        refine ⟨?_, by simp only [tourCustomerSlice, List.length_map, List.length_range]; omega,
          hdur.le.trans hcoord, hdis⟩
        simp only [tourCustomerSlice, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
        have : seg.launch.val < seg.partNode.val := hlt_k
        omega

/-- Every feasible full tour partition `P` along permutation `σ` translates to a feasible
synchronized FSTSP-MD route. -/
theorem isFeasibleFstspRoute_partitionToFstspRoute {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    {D : ℕ} {E : ℝ} {P : List (PartitionSegment n)}
    (hP : IsTourPartition (tourTime tLoc σ) (tourTime dLoc σ) D E P) :
    IsFeasibleFstspRoute tLoc dLoc D E (partitionToFstspRoute σ P) := by
  have hnonempty_head_last :
      ∀ (r : Fin (n + 2)) (Q : List (PartitionSegment n)),
        IsPartitionPrefix (tourTime tLoc σ) (tourTime dLoc σ) D E r Q →
        Q ≠ [] →
        ∃ h : partitionToFstspRoute σ Q ≠ [],
          ((partitionToFstspRoute σ Q).head h).startLoc = 0 ∧
          ((partitionToFstspRoute σ Q).getLast h).endLoc = tspTourLoc σ r ∧
          (partitionToFstspRoute σ Q).IsChain (fun l₁ l₂ ↦ l₁.endLoc = l₂.startLoc) := by
    intro r Q hQ hQne
    induction Q using List.reverseRecOn generalizing r with
    | nil => exact absurd rfl hQne
    | append_singleton Q' seg ih =>
      rw [isPartitionPrefix_snoc] at hQ
      rcases hQ with ⟨hQ', rfl, hpart⟩
      obtain ⟨hseg_ne, hseg_head, hseg_last, hseg_chain⟩ :=
        partitionSegment_toFstspLegs_endpoints_chain σ seg hpart
      cases Q' with
      | nil =>
        rw [isPartitionPrefix_nil] at hQ'
        have hr_eq : partitionToFstspRoute σ ([] ++ [seg]) = seg.toFstspLegs σ := by simp
        exact ⟨hr_eq ▸ hseg_ne, by simp [hseg_head, hQ'], by simp [hseg_last], hr_eq ▸ hseg_chain⟩
      | cons a Q'' =>
        obtain ⟨hQ'ne, hQ'head, hQ'last, hQ'chain⟩ := ih seg.launch hQ' (List.cons_ne_nil a Q'')
        have hr_eq :
            partitionToFstspRoute σ ((a :: Q'') ++ [seg]) =
              partitionToFstspRoute σ (a :: Q'') ++ seg.toFstspLegs σ := by
          rw [partitionToFstspRoute_append, partitionToFstspRoute_singleton]
        have hne_app : partitionToFstspRoute σ ((a :: Q'') ++ [seg]) ≠ [] := by
          rw [hr_eq]
          exact List.append_ne_nil_of_right_ne_nil _ hseg_ne
        refine ⟨hne_app, ?_, ?_, ?_⟩
        · simp only [hr_eq]; rw [List.head_append_of_ne_nil hQ'ne]; exact hQ'head
        · simp only [hr_eq]; rw [List.getLast_append_of_ne_nil (by simp [hseg_ne])]; exact hseg_last
        · simp only [hr_eq, List.isChain_append]
          refine ⟨hQ'chain, hseg_chain, fun x hx y hy ↦ ?_⟩
          rw [List.getLast?_eq_some_getLast hQ'ne, Option.mem_some_iff] at hx
          rw [List.head?_eq_some_head hseg_ne, Option.mem_some_iff] at hy
          rw [← hx, ← hy, hQ'last, hseg_head]
  have hPne : P ≠ [] := by
    rintro rfl
    rw [isTourPartition_def, isPartitionPrefix_nil] at hP
    exact absurd (congrArg Fin.val hP) (Nat.succ_ne_zero n)
  obtain ⟨hne, hhead, hlast, hchain⟩ := hnonempty_head_last (Fin.last (n + 1)) P hP hPne
  rw [tspTourLoc_last] at hlast
  refine ⟨⟨hne, hhead, hlast⟩, hchain, ?_, ?_⟩
  · intro leg hleg
    rw [partitionToFstspRoute_def, List.mem_flatMap] at hleg
    rcases hleg with ⟨seg, hsegP, hlegseg⟩
    have hpart := isPartitionNode_of_mem_isPartitionPrefix hP seg hsegP
    have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
    have hdis :
        tspTourLoc σ seg.launch ≠ tspTourLoc σ seg.recovery ∨ tspTourLoc σ seg.launch = 0 := by
      by_cases heqLoc : tspTourLoc σ seg.launch = tspTourLoc σ seg.recovery
      · exact Or.inr (by rw [((tspTourLoc_eq_of_lt_iff σ hlt).mp heqLoc).1, tspTourLoc_zero])
      · exact Or.inl heqLoc
    exact partitionSegment_toFstspLegs_isFeasible tLoc dLoc σ seg hpart hdis leg hlegseg
  · rw [orderedCustomers_partitionToFstspRoute tLoc dLoc σ hP, List.perm_iff_count]
    intro c
    rw [List.Nodup.count ((List.nodup_finRange n).map σ.injective),
      List.Nodup.count (List.nodup_finRange n)]
    simp [List.mem_map.mpr ⟨σ.symm c, List.mem_finRange _, σ.apply_symm_apply c⟩]

/-- Every leg of `partitionToFstspRoute σ P` has strictly distinct physical endpoints
(`FstspLeg.HasDistinctEndpoints`) whenever no sortie segment in `P` spans the entire tour from `0`
to `Fin.last (n + 1)`. -/
theorem hasDistinctEndpoints_of_mem_partitionToFstspRoute {n : ℕ}
    {tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ} {σ : Equiv.Perm (Fin n)}
    {D : ℕ} {E : ℝ} {P : List (PartitionSegment n)}
    (hP : IsTourPartition (tourTime tLoc σ) (tourTime dLoc σ) D E P)
    (hspan : ∀ s ∈ P, s.partNode ≠ s.launch → ¬ (s.launch = 0 ∧ s.recovery = Fin.last (n + 1)))
    {leg : FstspLeg n} (hleg : leg ∈ partitionToFstspRoute σ P) :
    leg.HasDistinctEndpoints := by
  rw [partitionToFstspRoute_def, List.mem_flatMap] at hleg
  rcases hleg with ⟨seg, hsegP, hlegseg⟩
  have hpart := isPartitionNode_of_mem_isPartitionPrefix hP seg hsegP
  have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
  by_cases heq : seg.partNode = seg.launch
  · rw [partitionSegment_toFstspLegs_carried_eq σ seg heq] at hlegseg
    simp only [carriedStepLegs, List.mem_map, List.mem_range] at hlegseg
    rcases hlegseg with ⟨k, _, rfl⟩
    split_ifs <;> simp
  · cases n with
    | zero => exact absurd (partNode_eq_launch_of_isPartitionNode_zero seg hpart) heq
    | succ m =>
      rw [partitionSegment_toFstspLegs_sortie_eq σ seg heq, List.mem_singleton] at hlegseg
      subst hlegseg
      rw [FstspLeg.hasDistinctEndpoints_sortie, ne_eq, tspTourLoc_eq_of_lt_iff σ hlt]
      exact hspan seg hsegP heq

/-- Whenever a feasible tour partition `P` contains at least two segments (`2 ≤ P.length`), every
leg of `partitionToFstspRoute σ P` has strictly distinct physical endpoints. -/
theorem hasDistinctEndpoints_of_two_le_length {n : ℕ}
    {tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ} {σ : Equiv.Perm (Fin n)}
    {D : ℕ} {E : ℝ} {P : List (PartitionSegment n)}
    (hP : IsTourPartition (tourTime tLoc σ) (tourTime dLoc σ) D E P)
    (hlen : 2 ≤ P.length) {leg : FstspLeg n}
    (hleg : leg ∈ partitionToFstspRoute σ P) :
    leg.HasDistinctEndpoints := by
  refine hasDistinctEndpoints_of_mem_partitionToFstspRoute hP (fun s hs _ hspan ↦ ?_) hleg
  cases P using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton P' seg =>
    rw [isTourPartition_def, isPartitionPrefix_snoc] at hP
    rcases hP with ⟨hP', hrec, hpart⟩
    have hlt : seg.launch < seg.recovery := lt_of_le_of_lt hpart.1 hpart.2.1
    rw [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · have hle := (isPartitionPrefix_strict_mono hP').2 s hs
      exact (lt_of_le_of_lt hle (lt_of_lt_of_eq hlt hrec)).ne hspan.2
    · have hP'0 : P' = [] := isPartitionPrefix_zero_iff.mp (hspan.1 ▸ hP')
      subst hP'0
      simp at hlen

end Papers.arxiv_2403_18091
