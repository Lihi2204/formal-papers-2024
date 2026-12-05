module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.AVDReps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Approximate Voronoi Diagram (`arXiv:2402.14604`, Section 8, Theorem `th:nn2`)

This module assembles the discrete approximate Voronoi diagram (AVD) data structure (`DiscreteAVD`),
its preprocessing algorithm (`buildDiscreteAVDM`), its query algorithm (`queryDiscreteAVDM`), and
proves **Theorem `th:nn2`** (`discrete_avd_theorem`, `main.tex:1213-1222`): for any dimension
`D : ℕ` and any finite nonempty point set $P \subset \mathcal{D}^D$, constructs in
$2^{O(D)} n \log n$ Word-RAM time an AVD partitioning all of $\mathcal{D}^D$ into $2^{O(D)} n$
regions, each storing at most $3^{D-1} + 2$ representatives from $P$, supporting
$2^{O(D)} + O(\log n)$-time exact $d_2$ (hence $+2$-additive $d_1$) near-neighbor queries.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Forest-level table builders -/

/-- A refined compressed quadtree paired with its precomputed per-node representative lists. -/
abbrev RefTable (D : ℕ) := CompressedQuadtree D × Array (List (DiscPoint D))

/-- Computes `(h_P(ν), hStrict_P(ν))` tables for every base tree in `ts`. -/
def buildBaseTablesM {D : ℕ} (baseForest : List (CompressedQuadtree D)) :
    List (CompressedQuadtree D) → TimeM ℕ (List (BaseTable D))
  | [] => pure []
  | T :: ts => do
    let arr ← computeHighestTreeM baseForest T
    let rest ← buildBaseTablesM baseForest ts
    pure ((T, arr) :: rest)

private theorem buildBaseTablesM_spec {D : ℕ} {P : Finset (DiscPoint D)}
    (baseForest ts : List (CompressedQuadtree D)) (n : ℕ)
    (hpts_card : ∀ S ∈ baseForest, S.points.card ≤ n)
    (hinP : ∀ x, (isInBasePM baseForest x).ret = true ↔ x ∈ P)
    (hP_sub : ∀ T ∈ ts, ∀ p ∈ P, DiscPoint.IsAncestorOrEq T.root p → p ∈ T.nodes) :
    let out := (buildBaseTablesM baseForest ts).ret
    out.map Prod.fst = ts ∧
    (buildBaseTablesM baseForest ts).time ≤
      (2 * (ts.map fun T => T.nodes.card).sum + ts.length) *
        (baseForest.length + Nat.clog 2 (n + 1) + 2) ∧
    ∀ e ∈ out,
      e.2.size = e.1.sortedNodes.size ∧
      ∀ i (hi : i < e.1.sortedNodes.size) (hi' : i < e.2.size),
        IsHighestIn P (fun p => DiscPoint.IsAncestorOrEq (e.1.sortedNodes[i]'hi).pt p)
          (e.2[i]'hi').1 ∧
        IsHighestIn P (fun p => DiscPoint.IsAncestor (e.1.sortedNodes[i]'hi).pt p)
          (e.2[i]'hi').2 := by
  set C := baseForest.length + Nat.clog 2 (n + 1) + 2
  induction ts with
  | nil => simp [buildBaseTablesM]
  | cons T ts ih =>
    simp only [buildBaseTablesM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      List.map_cons, List.sum_cons, List.length_cons]
    have h1 := computeHighestTreeM_spec baseForest T n hpts_card hinP
      (hP_sub T (List.mem_cons_self ..))
    have h2 := ih (fun S hS => hP_sub S (List.mem_cons_of_mem _ hS))
    dsimp only at h1 h2
    have htm1 : (computeHighestTreeM baseForest T).time ≤ (2 * T.nodes.card + 1) * C := h1.2.1
    have hmul : (2 * (T.nodes.card + (ts.map fun T => T.nodes.card).sum) + (ts.length + 1)) * C =
        (2 * T.nodes.card + 1) * C + (2 * (ts.map fun T => T.nodes.card).sum + ts.length) * C := by
      ring
    refine ⟨by rw [h2.1], by omega, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨h1.1, h1.2.2⟩
    · exact h2.2.2 e he'

/-- Computes the representative-list table for every refined compressed quadtree in `ts`. -/
noncomputable def buildRefTablesM {D : ℕ} (baseForest : List (CompressedQuadtree D))
    (baseTables : List (BaseTable D)) :
    List (CompressedQuadtree D) → TimeM ℕ (List (RefTable D))
  | [] => pure []
  | T' :: ts => do
    let hArr ← computeHighestTreeM baseForest T'
    let rArr ← computeRepsTreeM baseTables T' hArr
    let rest ← buildRefTablesM baseForest baseTables ts
    pure ((T', rArr) :: rest)

private theorem buildRefTablesM_spec {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {n N : ℕ}
    (baseForest : List (CompressedQuadtree D)) (baseTables : List (BaseTable D))
    (ts : List (CompressedQuadtree D))
    (hpts_card : ∀ S ∈ baseForest, S.points.card ≤ n)
    (hinP : ∀ x, (isInBasePM baseForest x).ret = true ↔ x ∈ P)
    (hb : BaseTablesSpec P M N baseTables)
    (href : ∀ T' ∈ ts, RefinedTreeSpec P M baseTables T') :
    let out := (buildRefTablesM baseForest baseTables ts).ret
    out.map Prod.fst = ts ∧
    (buildRefTablesM baseForest baseTables ts).time ≤
      (2 * (ts.map fun T' => T'.nodes.card).sum + 2 * ts.length) *
        ((baseForest.length + Nat.clog 2 (n + 1) + 2) +
          (2 * 3 ^ (D - 1) * (baseTables.length + 3 * Nat.clog 2 (N + 1) + 2) +
            baseTables.length + Nat.clog 2 (N + 1) + 4)) ∧
    ∀ rt ∈ out,
      rt.2.size = rt.1.sortedNodes.size ∧
      ∀ i (hi : i < rt.1.sortedNodes.size) (hi' : i < rt.2.size),
        let reps := rt.2[i]'hi'
        reps.length ≤ 3 ^ (D - 1) + 2 ∧
        (∀ r ∈ reps, r ∈ P) ∧
        (P.Nonempty → reps ≠ []) ∧
        (∀ q ∈ rt.1.discRegion (rt.1.sortedNodes[i]'hi).pt,
          ∀ p ∈ P, ∃ r ∈ reps, d2 q r ≤ d2 q p) := by
  set C1 := baseForest.length + Nat.clog 2 (n + 1) + 2
  set C2 := 2 * 3 ^ (D - 1) * (baseTables.length + 3 * Nat.clog 2 (N + 1) + 2) +
    baseTables.length + Nat.clog 2 (N + 1) + 4
  induction ts with
  | nil => simp [buildRefTablesM]
  | cons T' ts ih =>
    simp only [buildRefTablesM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      List.map_cons, List.sum_cons, List.length_cons]
    have href0 := href T' (List.mem_cons_self ..)
    have h1 := computeHighestTreeM_spec baseForest T' n hpts_card hinP
      (refinedTreeSpec_iff.mp href0).2.1
    dsimp only at h1
    have h2 := computeRepsTreeM_spec hb href0 h1.1 (fun i hi hi' => (h1.2.2 i hi hi').2)
    dsimp only at h2
    have h3 := ih (fun S hS => href S (List.mem_cons_of_mem _ hS))
    dsimp only at h3
    have htm1 : (computeHighestTreeM baseForest T').time ≤ (2 * T'.nodes.card + 2) * C1 :=
      h1.2.1.trans (Nat.mul_le_mul_right C1 (by omega))
    have htm2 : (computeRepsTreeM baseTables T' (computeHighestTreeM baseForest T').ret).time ≤
        (2 * T'.nodes.card + 2) * C2 := h2.2.1
    have hmul : (2 * (T'.nodes.card + (ts.map fun S => S.nodes.card).sum) +
          2 * (ts.length + 1)) * (C1 + C2) =
        (2 * T'.nodes.card + 2) * C1 + (2 * T'.nodes.card + 2) * C2 +
        (2 * (ts.map fun S => S.nodes.card).sum + 2 * ts.length) * (C1 + C2) := by ring
    refine ⟨by rw [h3.1], by omega, fun rt hrt => ?_⟩
    rcases List.mem_cons.mp hrt with rfl | hrt'
    · exact ⟨h2.1, h2.2.2⟩
    · exact h3.2.2 rt hrt'

/-! ### Discrete Approximate Voronoi Diagram (`DiscreteAVD`) and Partition Indexing -/

/-- Total number of interior discrete regions across a list of refined tables. -/
def interiorCount {D : ℕ} (rts : List (RefTable D)) : ℕ :=
  (rts.map fun rt => rt.1.sortedNodes.size).sum

private theorem interiorCount_cons {D : ℕ} (rt : RefTable D) (rest : List (RefTable D)) :
    interiorCount (rt :: rest) = rt.1.sortedNodes.size + interiorCount rest := rfl

/-- Maps an interior region index `k < interiorCount rts` to `(rt, i)` with `rt ∈ rts` and
`i < rt.1.sortedNodes.size`. -/
def lookupRegionAux {D : ℕ} : List (RefTable D) → ℕ → Option (RefTable D × ℕ)
  | [], _ => none
  | rt :: rest, k =>
    if k < rt.1.sortedNodes.size then some (rt, k)
    else lookupRegionAux rest (k - rt.1.sortedNodes.size)

private theorem lookupRegionAux_some_of_lt {D : ℕ} (rts : List (RefTable D)) {k : ℕ}
    (hk : k < interiorCount rts) :
    ∃ rt ∈ rts, ∃ (i : ℕ) (_hi : i < rt.1.sortedNodes.size),
      lookupRegionAux rts k = some (rt, i) := by
  induction rts generalizing k with
  | nil => simp [interiorCount] at hk
  | cons rt rest ih =>
    rw [interiorCount_cons] at hk
    unfold lookupRegionAux
    split_ifs with hlt
    · exact ⟨rt, List.mem_cons_self .., k, hlt, rfl⟩
    · obtain ⟨rt', hmem, i, hi, heq⟩ := ih (k := k - rt.1.sortedNodes.size) (by omega)
      exact ⟨rt', List.mem_cons_of_mem _ hmem, i, hi, heq⟩

private theorem lookupRegionAux_mem_of_some {D : ℕ} {rts : List (RefTable D)} {k : ℕ}
    {rt : RefTable D} {i : ℕ} (h : lookupRegionAux rts k = some (rt, i)) :
    k < interiorCount rts ∧ rt ∈ rts ∧ i < rt.1.sortedNodes.size := by
  induction rts generalizing k with
  | nil => simp [lookupRegionAux] at h
  | cons a rest ih =>
    simp only [lookupRegionAux] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by rw [interiorCount_cons]; omega, List.mem_cons_self .., hlt⟩
    · obtain ⟨hk', hmem, hi⟩ := ih h
      exact ⟨by rw [interiorCount_cons]; omega, List.mem_cons_of_mem _ hmem, hi⟩

/-- The discrete region indexed by `k < interiorCount rts`. -/
noncomputable def interiorRegion {D : ℕ} (rts : List (RefTable D)) (k : ℕ) : Set (DiscPoint D) :=
  match lookupRegionAux rts k with
  | none => ∅
  | some (rt, i) =>
    if hi : i < rt.1.sortedNodes.size then rt.1.discRegion (rt.1.sortedNodes[i]'hi).pt else ∅

private theorem interiorRegion_exists_unique {D : ℕ} {M : ℤ} (rts : List (RefTable D))
    (hlev : ∀ rt ∈ rts, rt.1.root.level = M)
    (hnd : (rts.map fun rt => rt.1.root).Nodup) (q : DiscPoint D) :
    ((∃ rt ∈ rts, DiscPoint.IsAncestorOrEq rt.1.root q) →
      ∃! k, k < interiorCount rts ∧ q ∈ interiorRegion rts k) ∧
    ((∀ rt ∈ rts, ¬ DiscPoint.IsAncestorOrEq rt.1.root q) →
      ∀ k, q ∉ interiorRegion rts k) := by
  constructor
  · induction rts with
    | nil => rintro ⟨_, hm, _⟩; simp at hm
    | cons a rest ih =>
      intro hex
      have hnd' : a.1.root ∉ rest.map (fun rt => rt.1.root) ∧
          (rest.map (fun rt => rt.1.root)).Nodup := List.nodup_cons.mp hnd
      have ha_lev := hlev a (List.mem_cons_self ..)
      have hrest_lev : ∀ rt ∈ rest, rt.1.root.level = M :=
        fun rt hrt => hlev rt (List.mem_cons_of_mem _ hrt)
      have hdisj_root : ∀ rt ∈ rest, DiscPoint.IsAncestorOrEq a.1.root q →
          ¬ DiscPoint.IsAncestorOrEq rt.1.root q := by
        intro rt hrt haq hrtq
        have heq := DiscPoint.IsAncestorOrEq.antisymm
          (isAncestorOrEq_of_common_desc hrtq haq (by rw [ha_lev, hrest_lev rt hrt]))
          (isAncestorOrEq_of_common_desc haq hrtq (by rw [ha_lev, hrest_lev rt hrt]))
        exact hnd'.1 (List.mem_map.mpr ⟨rt, hrt, heq.symm⟩)
      by_cases haq : DiscPoint.IsAncestorOrEq a.1.root q
      · obtain ⟨ν, ⟨hν_mem, hν_reg⟩, hν_uniq⟩ := a.1.discRegion_partition haq
        obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp ((a.1.sortedNodes_mem ⟨ν⟩).mpr hν_mem)
        have hi_lt' : i < a.1.sortedNodes.size := by simpa using hi_lt
        have hi_eq' : a.1.sortedNodes[i]'hi_lt' = ⟨ν⟩ := by simpa using hi_eq
        have hi_pt : (a.1.sortedNodes[i]'hi_lt').pt = ν := congrArg ZOrderKey.pt hi_eq'
        refine ⟨i, ⟨by rw [interiorCount_cons]; omega, ?_⟩, fun k ⟨_, hk_mem⟩ => ?_⟩
        · simp only [interiorRegion, lookupRegionAux, hi_lt', ↓reduceIte, ↓reduceDIte, hi_pt]
          exact hν_reg
        · simp only [interiorRegion, lookupRegionAux] at hk_mem
          split_ifs at hk_mem with hk_a
          · simp only [hk_a, ↓reduceDIte] at hk_mem
            have hmem_k : (a.1.sortedNodes[k]'hk_a).pt ∈ a.1.nodes :=
              (a.1.sortedNodes_mem _).mp (Array.getElem_mem_toList hk_a)
            have heq_pt : (a.1.sortedNodes[k]'hk_a).pt = ν := hν_uniq _ ⟨hmem_k, hk_mem⟩
            have heq_key : a.1.sortedNodes[k]'hk_a = a.1.sortedNodes[i]'hi_lt' := by
              rw [hi_eq']; cases hsk : a.1.sortedNodes[k]'hk_a
              simp only [ZOrderKey.mk.injEq]; rw [hsk] at heq_pt; exact heq_pt
            have hpw := a.1.sortedNodes_strict
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hlt_k : a.1.sortedNodes[k]'hk_a < a.1.sortedNodes[i]'hi_lt' := by
                have := (List.pairwise_iff_getElem.mp hpw) k i hk_a hi_lt' hlt
                simpa using this
              rw [heq_key] at hlt_k; exact lt_irrefl _ hlt_k
            · have hgt_k : a.1.sortedNodes[i]'hi_lt' < a.1.sortedNodes[k]'hk_a := by
                have := (List.pairwise_iff_getElem.mp hpw) i k hi_lt' hk_a hgt
                simpa using this
              rw [heq_key] at hgt_k; exact lt_irrefl _ hgt_k
          · cases hlk : lookupRegionAux rest (k - a.1.sortedNodes.size) with
            | none => rw [hlk] at hk_mem; exact False.elim hk_mem
            | some pair =>
              rcases pair with ⟨rt, j⟩
              rw [hlk] at hk_mem
              obtain ⟨-, hrt_mem, hj⟩ := lookupRegionAux_mem_of_some hlk
              simp only [hj, ↓reduceDIte] at hk_mem
              have hdeep := rt.1.mem_discRegion_iff_deepest.mp hk_mem
              exact False.elim (hdisj_root rt hrt_mem haq
                ((rt.1.nodes_sub hdeep.1).trans hdeep.2.1))
      · have hex_rest : ∃ rt ∈ rest, DiscPoint.IsAncestorOrEq rt.1.root q := by
          obtain ⟨rt, hrt, hrtq⟩ := hex
          rcases List.mem_cons.mp hrt with rfl | hrt'
          · exact absurd hrtq haq
          · exact ⟨rt, hrt', hrtq⟩
        obtain ⟨k₀, ⟨hk₀_lt, hk₀_mem⟩, hk₀_uniq⟩ := ih hrest_lev hnd'.2 hex_rest
        refine ⟨a.1.sortedNodes.size + k₀, ⟨by rw [interiorCount_cons]; omega, ?_⟩,
          fun k ⟨hk_lt, hk_mem⟩ => ?_⟩
        · have hnot_lt : ¬ a.1.sortedNodes.size + k₀ < a.1.sortedNodes.size := by omega
          simp only [interiorRegion, lookupRegionAux, hnot_lt, ↓reduceIte,
            Nat.add_sub_cancel_left]
          exact hk₀_mem
        · simp only [interiorRegion, lookupRegionAux] at hk_mem
          split_ifs at hk_mem with hk_a
          · simp only [hk_a, ↓reduceDIte] at hk_mem
            have hdeep := a.1.mem_discRegion_iff_deepest.mp hk_mem
            exact False.elim (haq ((a.1.nodes_sub hdeep.1).trans hdeep.2.1))
          · have hk_sub_lt : k - a.1.sortedNodes.size < interiorCount rest := by
              rw [interiorCount_cons] at hk_lt; omega
            have heq := hk₀_uniq (k - a.1.sortedNodes.size) ⟨hk_sub_lt, hk_mem⟩
            omega
  · intro hnone k hk_mem
    unfold interiorRegion at hk_mem
    cases hlk : lookupRegionAux rts k with
    | none => rw [hlk] at hk_mem; exact hk_mem
    | some pair =>
      rcases pair with ⟨rt, j⟩
      rw [hlk] at hk_mem
      obtain ⟨-, hrt_mem, hj⟩ := lookupRegionAux_mem_of_some hlk
      simp only [hj, ↓reduceDIte] at hk_mem
      have hdeep := rt.1.mem_discRegion_iff_deepest.mp hk_mem
      exact hnone rt hrt_mem ((rt.1.nodes_sub hdeep.1).trans hdeep.2.1)

/-- **Discrete Approximate Voronoi Diagram (`arXiv:2402.14604`, Section 8)**:
stores the refined compressed quadtrees paired with per-node representative lists (of length
`≤ 3^{D-1} + 2`) plus the `≤ 2^{D-1}` exterior representatives covering cells outside all refined
tree roots. -/
structure DiscreteAVD (D : ℕ) where
  /-- Refined compressed quadtrees paired with per-node representative lists. -/
  refTables : List (RefTable D)
  /-- Representatives (`h_P(T.root)` for each base tree) for the single exterior region. -/
  extReps : List (DiscPoint D)

/-- Total number of regions in the AVD partition (all refined tree regions plus 1 exterior). -/
def DiscreteAVD.regionCount {D : ℕ} (avd : DiscreteAVD D) : ℕ :=
  interiorCount avd.refTables + 1

/-- The `idx`-th region of `avd` in `𝒟^D`. -/
noncomputable def DiscreteAVD.regionOf {D : ℕ} (avd : DiscreteAVD D) (idx : Fin avd.regionCount) :
    Set (DiscPoint D) :=
  if idx.1 < interiorCount avd.refTables then interiorRegion avd.refTables idx.1
  else { q | ∀ rt ∈ avd.refTables, ¬ DiscPoint.IsAncestorOrEq rt.1.root q }

/-- The stored representative list of length `≤ 3^{D-1} + 2` attached to region `idx`. -/
def DiscreteAVD.repsOf {D : ℕ} (avd : DiscreteAVD D) (idx : Fin avd.regionCount) :
    List (DiscPoint D) :=
  if idx.1 < interiorCount avd.refTables then
    match lookupRegionAux avd.refTables idx.1 with
    | none => []
    | some (rt, i) => if hi : i < rt.2.size then rt.2[i]'hi else []
  else
    avd.extReps

/-! ### AVD Construction and Query Algorithms (`TimeM ℕ`) -/

/-- Builds the discrete approximate Voronoi diagram for `P : Finset (DiscPoint D)` in
`2^{O(D)} n log n` Word-RAM ticks (`main.tex:1213-1222`). -/
noncomputable def buildDiscreteAVDM {D : ℕ} (P : Finset (DiscPoint D)) :
    TimeM ℕ (DiscreteAVD D) := do
  let M := boundingLevel P
  let baseForest ← buildAVDForestM P.toList (orthantRoots D M).toList
  let baseTables ← buildBaseTablesM baseForest baseForest
  let refPtsRaw ← collectRefPtsM baseForest
  let refKeysSorted ← TimeM.mergeSort (refPtsRaw.map ZOrderKey.mk)
  let refKeysDedup ← dedupSortedM refKeysSorted
  let refForest ← buildAVDForestM (refKeysDedup.map ZOrderKey.pt).toFinset.toList
    (refRoots D M).toList
  let refTables ← buildRefTablesM baseForest baseTables refForest
  TimeM.tick baseTables.length
  let extReps := baseTables.filterMap fun e =>
    if h : 0 < e.2.size then (e.2[0]'h).1 else none
  pure { refTables := refTables, extReps := extReps }

/-- Locates the representative list for `q` across `refTables`, falling back to `extReps`. -/
def locateRepsAuxM {D : ℕ} (q : DiscPoint D) :
    List (RefTable D) → List (DiscPoint D) → TimeM ℕ (List (DiscPoint D))
  | [], extReps => pure extReps
  | (T', rArr) :: rest, extReps => do
    TimeM.tick 1
    if DiscPoint.IsAncestorOrEq T'.root q then
      let oν' ← T'.cellQueryUpperM q
      match oν' with
      | none => pure extReps
      | some ν' => do
        let oidx ← binarySearchIndexM T'.sortedNodes ⟨ν'⟩
        match oidx with
        | none => pure extReps
        | some idx => pure (if h : idx.1 < rArr.size then rArr[idx.1]'h else extReps)
    else
      locateRepsAuxM q rest extReps

private theorem locateRepsAuxM_time {D : ℕ} (q : DiscPoint D) (rts : List (RefTable D))
    (extReps : List (DiscPoint D)) (N' : ℕ)
    (hcard : ∀ rt ∈ rts, rt.1.nodes.card ≤ N') :
    (locateRepsAuxM q rts extReps).time ≤ rts.length + 3 * Nat.clog 2 (N' + 1) + 1 := by
  induction rts with
  | nil => simp [locateRepsAuxM]
  | cons rt rest ih =>
    rcases rt with ⟨T', rArr⟩
    simp only [locateRepsAuxM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs with hanc
    · have hN : T'.nodes.card ≤ N' := hcard (T', rArr) (List.mem_cons_self ..)
      have hcl : Nat.clog 2 (T'.nodes.card + 1) ≤ Nat.clog 2 (N' + 1) :=
        Nat.clog_mono_right 2 (by omega)
      have h1 : (T'.cellQueryUpperM q).time ≤ 2 * Nat.clog 2 (N' + 1) + 1 := by
        have := T'.cellQueryUpperM_time q; omega
      simp only [TimeM.time_bind]
      cases (T'.cellQueryUpperM q).ret with
      | none => simp only [TimeM.time_pure]; omega
      | some ν' =>
        simp only [TimeM.time_bind]
        have h2 : (binarySearchIndexM T'.sortedNodes ⟨ν'⟩).time ≤ Nat.clog 2 (N' + 1) := by
          have hsz : T'.sortedNodes.size = T'.nodes.card := T'.sortedNodes_size
          have hcl' : Nat.clog 2 (T'.sortedNodes.size + 1) ≤ Nat.clog 2 (N' + 1) := by
            rw [hsz]; exact hcl
          exact (binarySearchIndexM_time T'.sortedNodes ⟨ν'⟩).trans hcl'
        cases (binarySearchIndexM T'.sortedNodes ⟨ν'⟩).ret with
        | none => simp only [TimeM.time_pure]; omega
        | some idx => simp only [TimeM.time_pure]; omega
    · have hih := ih (fun x hx => hcard x (List.mem_cons_of_mem _ hx))
      omega

private theorem locateRepsAuxM_ret {D : ℕ} {M : ℤ} (q : DiscPoint D)
    (rts : List (RefTable D)) (extReps : List (DiscPoint D))
    (hlev : ∀ rt ∈ rts, rt.1.root.level = M)
    (hnd : (rts.map fun rt => rt.1.root).Nodup)
    (hsz : ∀ rt ∈ rts, rt.2.size = rt.1.sortedNodes.size) :
    ((∀ rt ∈ rts, ¬ DiscPoint.IsAncestorOrEq rt.1.root q) →
      (locateRepsAuxM q rts extReps).ret = extReps) ∧
    (∀ (k : ℕ), k < interiorCount rts → q ∈ interiorRegion rts k →
      ∃ rt ∈ rts, ∃ (i : ℕ) (hi : i < rt.2.size),
        lookupRegionAux rts k = some (rt, i) ∧
        (locateRepsAuxM q rts extReps).ret = rt.2[i]'hi) := by
  induction rts with
  | nil =>
    exact ⟨fun _ => rfl, fun k hk _ => by simp [interiorCount] at hk⟩
  | cons a rest ih =>
    rcases a with ⟨T', rArr⟩
    have hnd' : T'.root ∉ rest.map (fun rt => rt.1.root) ∧
        (rest.map (fun rt => rt.1.root)).Nodup := List.nodup_cons.mp hnd
    have hT'_lev : T'.root.level = M := hlev (T', rArr) (List.mem_cons_self ..)
    have hrest_lev : ∀ rt ∈ rest, rt.1.root.level = M :=
      fun rt hrt => hlev rt (List.mem_cons_of_mem _ hrt)
    have hrest_sz : ∀ rt ∈ rest, rt.2.size = rt.1.sortedNodes.size :=
      fun rt hrt => hsz rt (List.mem_cons_of_mem _ hrt)
    have hih := ih hrest_lev hnd'.2 hrest_sz
    constructor
    · intro hnone
      have hnot : ¬ DiscPoint.IsAncestorOrEq T'.root q := hnone (T', rArr) (List.mem_cons_self ..)
      simp only [locateRepsAuxM, TimeM.ret_bind, hnot, ↓reduceIte]
      exact hih.1 (fun rt hrt => hnone rt (List.mem_cons_of_mem _ hrt))
    · intro k hk hq_reg
      simp only [locateRepsAuxM, TimeM.ret_bind]
      simp only [interiorRegion, lookupRegionAux] at hq_reg
      split_ifs at hq_reg with hk_a
      · simp only [hk_a, ↓reduceDIte] at hq_reg
        have hdeep := T'.mem_discRegion_iff_deepest.mp hq_reg
        have hroot_q : DiscPoint.IsAncestorOrEq T'.root q :=
          (T'.nodes_sub hdeep.1).trans hdeep.2.1
        simp only [hroot_q, ↓reduceIte, TimeM.ret_bind]
        obtain ⟨ν', hq_ret, hν'_mem, hν'_reg⟩ := T'.cellQueryUpperM_correct hroot_q
        obtain ⟨_, _, huniq⟩ := T'.discRegion_partition hroot_q
        have heq_ν' : ν' = (T'.sortedNodes[k]'hk_a).pt :=
          (huniq ν' ⟨hν'_mem, hν'_reg⟩).trans (huniq _ ⟨hdeep.1, hq_reg⟩).symm
        obtain ⟨idx, hidx_ret, hidx_get⟩ := binarySearchIndexM_some_of_mem T'.sortedNodes
          T'.sortedNodes_strict ((T'.sortedNodes_mem ⟨ν'⟩).mpr hν'_mem)
        have hidx_get' : T'.sortedNodes[idx.1]'idx.2 = ⟨ν'⟩ := hidx_get
        have hidx_eq : idx.1 = k := by
          have hget_eq : T'.sortedNodes[idx.1]'idx.2 = T'.sortedNodes[k]'hk_a := by
            rw [hidx_get']
            cases hsk : T'.sortedNodes[k]'hk_a
            simp only [ZOrderKey.mk.injEq]; rw [hsk] at heq_ν'; exact heq_ν'
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_k : T'.sortedNodes[idx.1]'idx.2 < T'.sortedNodes[k]'hk_a := by
              have := (List.pairwise_iff_getElem.mp T'.sortedNodes_strict) idx.1 k idx.2 hk_a hlt
              simpa using this
            rw [hget_eq] at hlt_k; exact lt_irrefl _ hlt_k
          · have hgt_k : T'.sortedNodes[k]'hk_a < T'.sortedNodes[idx.1]'idx.2 := by
              have := (List.pairwise_iff_getElem.mp T'.sortedNodes_strict) k idx.1 hk_a idx.2 hgt
              simpa using this
            rw [hget_eq] at hgt_k; exact lt_irrefl _ hgt_k
        have hsz_a : rArr.size = T'.sortedNodes.size := hsz (T', rArr) (List.mem_cons_self ..)
        have hi' : k < rArr.size := by omega
        refine ⟨(T', rArr), List.mem_cons_self .., k, hi', by simp [lookupRegionAux, hk_a], ?_⟩
        simp only [hq_ret, TimeM.ret_bind, hidx_ret, TimeM.ret_pure, hidx_eq, hi', ↓reduceDIte]
      · cases hlk : lookupRegionAux rest (k - T'.sortedNodes.size) with
        | none => rw [hlk] at hq_reg; exact False.elim hq_reg
        | some pair =>
          rcases pair with ⟨rt0, j⟩
          rw [hlk] at hq_reg
          obtain ⟨hk_sub, hrt_mem, hj⟩ := lookupRegionAux_mem_of_some hlk
          simp only [hj, ↓reduceDIte] at hq_reg
          have hdeep := rt0.1.mem_discRegion_iff_deepest.mp hq_reg
          have hrt_q : DiscPoint.IsAncestorOrEq rt0.1.root q :=
            (rt0.1.nodes_sub hdeep.1).trans hdeep.2.1
          have hnot_a : ¬ DiscPoint.IsAncestorOrEq T'.root q := by
            intro haq
            have heq := DiscPoint.IsAncestorOrEq.antisymm
              (isAncestorOrEq_of_common_desc hrt_q haq (by rw [hT'_lev, hrest_lev rt0 hrt_mem]))
              (isAncestorOrEq_of_common_desc haq hrt_q (by rw [hT'_lev, hrest_lev rt0 hrt_mem]))
            exact hnd'.1 (List.mem_map.mpr ⟨rt0, hrt_mem, heq.symm⟩)
          simp only [hnot_a, ↓reduceIte]
          have hq_rest : q ∈ interiorRegion rest (k - T'.sortedNodes.size) := by
            simp only [interiorRegion, hlk, hj, ↓reduceDIte]; exact hq_reg
          obtain ⟨rt, hrt_in, i, hi, hlk', hret'⟩ := hih.2 (k - T'.sortedNodes.size) hk_sub hq_rest
          refine ⟨rt, List.mem_cons_of_mem _ hrt_in, i, hi, ?_, hret'⟩
          simp only [lookupRegionAux, hk_a, ↓reduceIte, hlk']

/-- Answers a near-neighbor query on `avd` for `q ∈ 𝒟^D` in `2^{O(D)} + O(log n)` ticks. -/
noncomputable def queryDiscreteAVDM {D : ℕ} (avd : DiscreteAVD D) (q : DiscPoint D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  let reps ← locateRepsAuxM q avd.refTables avd.extReps
  pickMinD2M q reps

/-! ### Factored Preprocessing Time Bound -/

private theorem clog2_add_two_le (n : ℕ) : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (n + 1) + 2 := by
  have h1 : n + 2 ≤ 2 * (n + 1) := by omega
  have h2 := (Nat.clog_monotone 2 h1).trans (clog2_mul_le_add 2 (n + 1))
  have h3 : Nat.clog 2 2 = 1 := by decide
  omega

private theorem clog2_six_pow2_le (D n : ℕ) :
    Nat.clog 2 (6 * (2 ^ D) ^ 2 * n + 1) ≤ 6 * D + (Nat.clog 2 (n + 1) + 1) + 10 := by
  set A := 2 ^ D
  have hA2_pos : 1 ≤ A ^ 2 := Nat.pow_pos (Nat.one_le_pow D 2 (by omega))
  have hsz : 6 * A ^ 2 * n + 1 ≤ 8 * A ^ 2 * (n + 1) := by
    have h1 : 6 * A ^ 2 * n ≤ 8 * A ^ 2 * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by omega))
    have h2 : 8 * A ^ 2 * (n + 1) = 8 * A ^ 2 * n + 8 * A ^ 2 := by ring
    omega
  have h1 := (Nat.clog_monotone 2 hsz).trans (clog2_mul_le_add (8 * A ^ 2) (n + 1))
  have h2 := clog2_mul_le_add 8 (A ^ 2)
  have h8 : Nat.clog 2 8 = 3 := by decide
  have hA2 : Nat.clog 2 (A ^ 2) = 2 * D := by
    rw [show A ^ 2 = 2 ^ (2 * D) from by dsimp only [A]; rw [← pow_mul, Nat.mul_comm]]
    exact Nat.clog_pow 2 (2 * D) one_lt_two
  omega

private theorem clog2_le_of_six_pow4 (D n m : ℕ) (hm : m ≤ 6 * (2 ^ D) ^ 4 * n) :
    Nat.clog 2 (m + 1) ≤ 6 * D + (Nat.clog 2 (n + 1) + 1) + 10 := by
  set A := 2 ^ D
  have hA4_pos : 1 ≤ A ^ 4 := Nat.pow_pos (Nat.one_le_pow D 2 (by omega))
  have hsz : m + 1 ≤ 8 * A ^ 4 * (n + 1) := by
    have h1 : 6 * A ^ 4 * n ≤ 8 * A ^ 4 * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by omega))
    have h2 : 8 * A ^ 4 * (n + 1) = 8 * A ^ 4 * n + 8 * A ^ 4 := by ring
    omega
  have h1 := (Nat.clog_monotone 2 hsz).trans (clog2_mul_le_add (8 * A ^ 4) (n + 1))
  have h2 := clog2_mul_le_add 8 (A ^ 4)
  have h8 : Nat.clog 2 8 = 3 := by decide
  have hA4 : Nat.clog 2 (A ^ 4) = 4 * D := by
    rw [show A ^ 4 = 2 ^ (4 * D) from by dsimp only [A]; rw [← pow_mul, Nat.mul_comm]]
    exact Nat.clog_pow 2 (4 * D) one_lt_two
  omega

private theorem clog2_add_two_of_six_pow4 (D n m : ℕ) (hm : m ≤ 6 * (2 ^ D) ^ 4 * n) :
    Nat.clog 2 (m + 2) ≤ 4 * D + (Nat.clog 2 (n + 1) + 1) + 4 := by
  set A := 2 ^ D
  have hA4_pos : 1 ≤ A ^ 4 := Nat.pow_pos (Nat.one_le_pow D 2 (by omega))
  have hsz : m + 2 ≤ 16 * A ^ 4 * (n + 1) := by
    have h1 : 6 * A ^ 4 * n ≤ 16 * A ^ 4 * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by omega))
    have h2 : 16 * A ^ 4 * (n + 1) = 16 * A ^ 4 * n + 16 * A ^ 4 := by ring
    omega
  have h1 := (Nat.clog_monotone 2 hsz).trans (clog2_mul_le_add (16 * A ^ 4) (n + 1))
  have h2 := clog2_mul_le_add 16 (A ^ 4)
  have h16 : Nat.clog 2 16 = 4 := by decide
  have hA4 : Nat.clog 2 (A ^ 4) = 4 * D := by
    rw [show A ^ 4 = 2 ^ (4 * D) from by dsimp only [A]; rw [← pow_mul, Nat.mul_comm]]
    exact Nat.clog_pow 2 (4 * D) one_lt_two
  omega

/-- Pure arithmetic aggregation lemma bounding the sum of all 7 preprocessing stages of
`buildDiscreteAVDM` by `2 ^ (9 * D + 15) * n * (c1 + 1)`. -/
private theorem avd_preproc_time_arith (D n : ℕ) (hn_pos : 1 ≤ n)
    (bLen btLen bPts bNodes rawLen qCard rLen rPts rNodes : ℕ)
    (c1 c2 cN craw cQ : ℕ)
    (t1 t2 t3 t4a t4b t5 t6 : ℕ)
    (hbLen : bLen ≤ 2 ^ (D - 1))
    (hbtLen : btLen ≤ 2 ^ (D - 1))
    (hbPts : bPts ≤ n)
    (hbNodes : bNodes ≤ 6 * (2 ^ D) ^ 2 * n)
    (hrawLen : rawLen ≤ 6 * (2 ^ D) ^ 4 * n)
    (hqCard : qCard ≤ 6 * (2 ^ D) ^ 4 * n)
    (hrLen : rLen ≤ 4 ^ (D - 1))
    (hrPts : rPts ≤ qCard)
    (hrNodes : rNodes ≤ 26 * (2 ^ D) ^ 5 * n)
    (hclog_n2 : c2 ≤ c1 + 2)
    (hclog_N : cN ≤ 6 * D + (c1 + 1) + 10)
    (hclog_raw : craw ≤ 6 * D + (c1 + 1) + 10)
    (hclog_Q' : cQ ≤ 4 * D + (c1 + 1) + 4)
    (ht1 : t1 ≤ 2 ^ (D - 1) * n +
      12 * (2 ^ (D - 1) + 1) * (bPts + 2 ^ (D - 1)) * (D + c2 + 4))
    (ht2 : t2 ≤ (2 * bNodes + bLen) * (bLen + c1 + 2))
    (ht3 : t3 = bNodes * 3 ^ (D - 1))
    (ht4a : t4a ≤ rawLen * craw)
    (ht4b : t4b ≤ rawLen)
    (ht5 : t5 ≤ 4 ^ (D - 1) * qCard +
      12 * (2 ^ (D - 1) + 1) * (rPts + 4 ^ (D - 1)) * (D + cQ + 4))
    (ht6 : t6 ≤ (2 * rNodes + 2 * rLen) *
      ((bLen + c1 + 2) +
        (2 * 3 ^ (D - 1) * (btLen + 3 * cN + 2) + btLen + cN + 4))) :
    t1 + (t2 + (t3 + (t4a + (t4b + (t5 + (t6 + (btLen + 0))))))) ≤
      2 ^ (9 * D + 15) * n * (c1 + 1) := by
  set A := 2 ^ D
  have hA_pos : 1 ≤ A := Nat.one_le_pow D 2 (by omega)
  have h2D : 2 ^ (D - 1) ≤ A := Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1)
  have h4D_eq : 4 ^ D = A ^ 2 := by
    dsimp only [A]; rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have h4D : 4 ^ (D - 1) ≤ A ^ 2 :=
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1)).trans h4D_eq.le
  have h3D : 3 ^ (D - 1) ≤ A ^ 2 := (Nat.pow_le_pow_left (by omega) _).trans h4D
  set L0 := c1 + 1
  have hL0_pos : 1 ≤ L0 := by omega
  have hD_le_A : D ≤ A := Nat.lt_two_pow_self.le
  set L := 6 * D + L0 + 10
  have hL_ge : 10 ≤ L := by omega
  have hL_le : L ≤ 20 * A * L0 := by
    set AL0 := A * L0
    have hAL0_pos : 1 ≤ AL0 := Nat.mul_pos hA_pos hL0_pos
    have h1 : 6 * D ≤ 6 * AL0 := by
      calc 6 * D ≤ 6 * A := Nat.mul_le_mul_left 6 hD_le_A
        _ ≤ 6 * A * L0 := Nat.le_mul_of_pos_right _ hL0_pos
        _ = 6 * AL0 := by ring
    have h2 : L0 ≤ AL0 := Nat.le_mul_of_pos_left L0 hA_pos
    have h20 : 20 * A * L0 = 20 * AL0 := by ring
    omega
  set U := A ^ 8 * n * L
  have hApow : ∀ k ≤ 8, A ^ k ≤ A ^ 8 := fun k hk => Nat.pow_le_pow_right hA_pos hk
  have hs1 : t1 ≤ 50 * U := by
    have h1 : 2 ^ (D - 1) * n ≤ U := by
      have hA1 : A ≤ A ^ 8 := by simpa using hApow 1 (by omega)
      calc 2 ^ (D - 1) * n ≤ A * n := Nat.mul_le_mul_right n h2D
        _ ≤ A ^ 8 * n := Nat.mul_le_mul_right n hA1
        _ ≤ U := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 12 * (2 ^ (D - 1) + 1) * (bPts + 2 ^ (D - 1)) * (D + c2 + 4) ≤ 48 * U := by
      have ha : 2 ^ (D - 1) + 1 ≤ 2 * A := by omega
      have hb : bPts + 2 ^ (D - 1) ≤ 2 * A * n := by
        have hAn : 2 ^ (D - 1) ≤ A * n := h2D.trans (Nat.le_mul_of_pos_right A hn_pos)
        have hnn : n ≤ A * n := Nat.le_mul_of_pos_left n hA_pos
        have h2eq : 2 * A * n = A * n + A * n := by ring
        omega
      have hc : D + c2 + 4 ≤ L := by omega
      have hA2 : A ^ 2 ≤ A ^ 8 := hApow 2 (by omega)
      calc _ ≤ 12 * (2 * A) * (2 * A * n) * L :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12 ha) hb) hc
        _ = 48 * A ^ 2 * n * L := by ring
        _ ≤ 48 * A ^ 8 * n * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 hA2))
        _ = 48 * U := by ring
    omega
  have hs2 : t2 ≤ 30 * U := by
    have ha : 2 * bNodes + bLen ≤ 13 * A ^ 2 * n := by
      have h12 : 2 * (6 * A ^ 2 * n) = 12 * A ^ 2 * n := by ring
      have h13 : 13 * A ^ 2 * n = 12 * A ^ 2 * n + A ^ 2 * n := by ring
      have hA12 : A ≤ A ^ 2 := by simpa using Nat.pow_le_pow_right hA_pos (show 1 ≤ 2 by omega)
      have hbL : bLen ≤ A ^ 2 * n :=
        (hbLen.trans (h2D.trans hA12)).trans (Nat.le_mul_of_pos_right _ hn_pos)
      omega
    have hb : bLen + c1 + 2 ≤ 2 * A * L := by
      have h1 : bLen ≤ A * L := (hbLen.trans h2D).trans (Nat.le_mul_of_pos_right A (by omega))
      have h2 : c1 + 2 ≤ A * L :=
        (show c1 + 2 ≤ L by omega).trans (Nat.le_mul_of_pos_left L hA_pos)
      have h2eq : 2 * A * L = A * L + A * L := by ring
      omega
    have hA3 : A ^ 3 ≤ A ^ 8 := hApow 3 (by omega)
    calc t2 ≤ (2 * bNodes + bLen) * (bLen + c1 + 2) := ht2
      _ ≤ (13 * A ^ 2 * n) * (2 * A * L) := Nat.mul_le_mul ha hb
      _ = 26 * A ^ 3 * n * L := by ring
      _ ≤ 26 * A ^ 8 * n * L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 26 hA3))
      _ = 26 * U := by dsimp only [U]; ring
      _ ≤ 30 * U := by omega
  have hs3 : t3 ≤ 6 * U := by
    have hA4 : A ^ 4 ≤ A ^ 8 := hApow 4 (by omega)
    calc t3 = bNodes * 3 ^ (D - 1) := ht3
      _ ≤ (6 * A ^ 2 * n) * A ^ 2 := Nat.mul_le_mul hbNodes h3D
      _ = 6 * A ^ 4 * n := by ring
      _ ≤ 6 * A ^ 8 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 6 hA4)
      _ ≤ 6 * A ^ 8 * n * L := Nat.le_mul_of_pos_right _ (by omega)
      _ = 6 * U := by dsimp only [U]; ring
  have hs4 : t4a + t4b ≤ 12 * U := by
    have hA4 : A ^ 4 ≤ A ^ 8 := hApow 4 (by omega)
    have h1 : t4a ≤ 6 * U := by
      calc t4a ≤ rawLen * craw := ht4a
        _ ≤ (6 * A ^ 4 * n) * L := Nat.mul_le_mul hrawLen hclog_raw
        _ ≤ (6 * A ^ 8 * n) * L :=
            Nat.mul_le_mul_right L (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 6 hA4))
        _ = 6 * U := by dsimp only [U]; ring
    have h2 : t4b ≤ 6 * U := by
      calc t4b ≤ rawLen := ht4b
        _ ≤ 6 * A ^ 4 * n := hrawLen
        _ ≤ 6 * A ^ 8 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 6 hA4)
        _ ≤ 6 * A ^ 8 * n * L := Nat.le_mul_of_pos_right _ (by omega)
        _ = 6 * U := by dsimp only [U]; ring
    omega
  have hs5 : t5 ≤ 180 * U := by
    have h1 : 4 ^ (D - 1) * qCard ≤ 6 * U := by
      have hA6 : A ^ 6 ≤ A ^ 8 := hApow 6 (by omega)
      calc 4 ^ (D - 1) * qCard ≤ A ^ 2 * (6 * A ^ 4 * n) := Nat.mul_le_mul h4D hqCard
        _ = 6 * A ^ 6 * n := by ring
        _ ≤ 6 * A ^ 8 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 6 hA6)
        _ ≤ 6 * A ^ 8 * n * L := Nat.le_mul_of_pos_right _ (by omega)
        _ = 6 * U := by dsimp only [U]; ring
    have h2 : 12 * (2 ^ (D - 1) + 1) * (rPts + 4 ^ (D - 1)) * (D + cQ + 4) ≤ 168 * U := by
      have ha : 2 ^ (D - 1) + 1 ≤ 2 * A := by omega
      have hb : rPts + 4 ^ (D - 1) ≤ 7 * A ^ 4 * n := by
        have hA24 : A ^ 2 ≤ A ^ 4 := Nat.pow_le_pow_right hA_pos (by omega)
        have h4n : 4 ^ (D - 1) ≤ A ^ 4 * n :=
          (h4D.trans hA24).trans (Nat.le_mul_of_pos_right _ hn_pos)
        have h7eq : 7 * A ^ 4 * n = 6 * A ^ 4 * n + A ^ 4 * n := by ring
        omega
      have hc : D + cQ + 4 ≤ L := by omega
      have hA5 : A ^ 5 ≤ A ^ 8 := hApow 5 (by omega)
      calc _ ≤ 12 * (2 * A) * (7 * A ^ 4 * n) * L :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12 ha) hb) hc
        _ = 168 * A ^ 5 * n * L := by ring
        _ ≤ 168 * A ^ 8 * n * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 168 hA5))
        _ = 168 * U := by ring
    omega
  have hs6 : t6 ≤ 1100 * U := by
    have ha : 2 * rNodes + 2 * rLen ≤ 54 * A ^ 5 * n := by
      have hA25 : A ^ 2 ≤ A ^ 5 := Nat.pow_le_pow_right hA_pos (by omega)
      have hrl : rLen ≤ A ^ 5 * n :=
        (hrLen.trans (h4D.trans hA25)).trans (Nat.le_mul_of_pos_right _ hn_pos)
      have h54 : 54 * A ^ 5 * n = 2 * (26 * A ^ 5 * n) + 2 * (A ^ 5 * n) := by ring
      omega
    have hb : (bLen + c1 + 2) +
        (2 * 3 ^ (D - 1) * (btLen + 3 * cN + 2) + btLen + cN + 4) ≤ 20 * A ^ 3 * L := by
      have hbf : bLen ≤ A * L := (hbLen.trans h2D).trans (Nat.le_mul_of_pos_right A (by omega))
      have hbtl : btLen ≤ A * L := (hbtLen.trans h2D).trans (Nat.le_mul_of_pos_right A (by omega))
      have hLAL : L ≤ A * L := Nat.le_mul_of_pos_left L hA_pos
      have h1 : bLen + c1 + 2 ≤ 3 * (A * L) := by
        have : c1 + 2 ≤ L := by omega
        omega
      have h2 : btLen + 3 * cN + 2 ≤ 5 * (A * L) := by
        have h4L : 3 * cN + 2 ≤ 4 * L := by omega
        have h4AL : 4 * L ≤ 4 * (A * L) := Nat.mul_le_mul_left 4 hLAL
        omega
      have h3 : 2 * 3 ^ (D - 1) * (btLen + 3 * cN + 2) ≤ 10 * A ^ 3 * L := by
        calc _ ≤ (2 * A ^ 2) * (5 * (A * L)) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h3D) h2
          _ = 10 * A ^ 3 * L := by ring
      have h4 : btLen + cN + 4 ≤ 3 * (A * L) := by
        have h2L : cN + 4 ≤ 2 * L := by omega
        have h2AL : 2 * L ≤ 2 * (A * L) := Nat.mul_le_mul_left 2 hLAL
        omega
      have hA13 : A ≤ A ^ 3 := by simpa using Nat.pow_le_pow_right hA_pos (show 1 ≤ 3 by omega)
      have h6 : 6 * (A * L) ≤ 6 * A ^ 3 * L := by
        calc 6 * (A * L) ≤ 6 * (A ^ 3 * L) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right L hA13)
          _ = 6 * A ^ 3 * L := by ring
      have h20 : 20 * A ^ 3 * L = 6 * A ^ 3 * L + 10 * A ^ 3 * L + 4 * A ^ 3 * L := by ring
      omega
    calc t6 ≤ (2 * rNodes + 2 * rLen) * ((bLen + c1 + 2) +
            (2 * 3 ^ (D - 1) * (btLen + 3 * cN + 2) + btLen + cN + 4)) := ht6
      _ ≤ (54 * A ^ 5 * n) * (20 * A ^ 3 * L) := Nat.mul_le_mul ha hb
      _ = 1080 * A ^ 8 * n * L := by ring
      _ = 1080 * U := by dsimp only [U]; ring
      _ ≤ 1100 * U := by omega
  have hs7 : btLen ≤ U := by
    have hA1 : A ≤ A ^ 8 := by simpa using hApow 1 (by omega)
    calc btLen ≤ A := hbtLen.trans h2D
      _ ≤ A ^ 8 := hA1
      _ ≤ A ^ 8 * n := Nat.le_mul_of_pos_right _ hn_pos
      _ ≤ U := Nat.le_mul_of_pos_right _ (by omega)
  have hU_le : 1400 * U ≤ 2 ^ (9 * D + 15) * n * L0 := by
    have hpow : 2 ^ (9 * D + 15) = 32768 * (A ^ 8 * A) := by
      dsimp only [A]
      rw [pow_add, show 2 ^ 15 = 32768 by decide,
        show 2 ^ (9 * D) = (2 ^ D) ^ 8 * 2 ^ D from by
          rw [← pow_mul, ← pow_add, show 9 * D = D * 8 + D by ring]]
      ring
    rw [hpow]
    calc 1400 * U = 1400 * (A ^ 8 * n * L) := rfl
      _ ≤ 1400 * (A ^ 8 * n * (20 * A * L0)) :=
          Nat.mul_le_mul_left 1400 (Nat.mul_le_mul_left _ hL_le)
      _ = 28000 * ((A ^ 8 * A) * n * L0) := by ring
      _ ≤ 32768 * ((A ^ 8 * A) * n * L0) := Nat.mul_le_mul_right _ (by omega)
      _ = 32768 * (A ^ 8 * A) * n * L0 := by ring
  omega

/-! ### Theorem `th:nn2`: Discrete Approximate Voronoi Diagram (`main.tex:1213-1222`) -/

/-- **Theorem `th:nn2` (`main.tex:1213-1222`)**:
For any dimension `D : ℕ` and any finite nonempty point set $P \subset \mathcal{D}^D$,
`buildDiscreteAVDM P` constructs an approximate Voronoi diagram `avd : DiscreteAVD D` with:
1. at most $2^{5D + 5} |P| = 2^{O(D)} n$ regions partitioning all of $\mathcal{D}^D$,
2. at most $3^{D-1} + 2 = O(3^D)$ representatives per region, all belonging to $P$,
3. preprocessing time at most
   $2^{9D + 15} |P| (\lceil \log_2(|P|+1) \rceil + 1) = 2^{O(D)} n \log n$,
4. query time at most $2^{2D + 6} + 3 \lceil \log_2(|P|+1) \rceil = 2^{O(D)} + O(\log n)$,
5. exact $d_2$ optimality on every region of the partition, and
6. `queryDiscreteAVDM avd q` returns an exact $d_2$-nearest neighbor $r \in P$ of $q$, hence
   $d_1(q, r) \le d_1(q, p) + 2$ for every $p \in P$. -/
theorem discrete_avd_theorem {D : ℕ} (P : Finset (DiscPoint D)) (hP : P.Nonempty) :
    let avd := (buildDiscreteAVDM P).ret
    avd.regionCount ≤ 2 ^ (5 * D + 5) * P.card ∧
    (∀ idx : Fin avd.regionCount,
      (avd.repsOf idx).length ≤ 3 ^ (D - 1) + 2 ∧ ∀ r ∈ avd.repsOf idx, r ∈ P) ∧
    (buildDiscreteAVDM P).time ≤ 2 ^ (9 * D + 15) * P.card * (Nat.clog 2 (P.card + 1) + 1) ∧
    (∀ q : DiscPoint D,
      (queryDiscreteAVDM avd q).time ≤ 2 ^ (2 * D + 6) + 3 * Nat.clog 2 (P.card + 1)) ∧
    (∀ q : DiscPoint D, ∃! idx : Fin avd.regionCount, q ∈ avd.regionOf idx) ∧
    (∀ (idx : Fin avd.regionCount) (q : DiscPoint D), q ∈ avd.regionOf idx →
      ∀ p ∈ P, ∃ r ∈ avd.repsOf idx, d2 q r ≤ d2 q p) ∧
    (∀ q : DiscPoint D, ∃ r ∈ P,
      (queryDiscreteAVDM avd q).ret = some r ∧
      (∀ p ∈ P, d2 q r ≤ d2 q p) ∧
      (∀ p ∈ P, d1 q r ≤ d1 q p + 2)) := by
  set M := boundingLevel P with hM_def
  set n := P.card with hn_def
  have hn_pos : 1 ≤ n := hP.card_pos
  set A := 2 ^ D with hA_def
  have hA_pos : 1 ≤ A := Nat.one_le_pow D 2 (by omega)
  have h2D : 2 ^ (D - 1) ≤ A := Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1)
  have h4D_eq : 4 ^ D = A ^ 2 := by
    dsimp only [A]; rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have h4D : 4 ^ (D - 1) ≤ A ^ 2 :=
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1)).trans h4D_eq.le
  have h3D : 3 ^ (D - 1) ≤ A ^ 2 := (Nat.pow_le_pow_left (by omega) _).trans h4D
  -- Stage 1: Base forest
  rcases hbf_def : buildAVDForestM P.toList (orthantRoots D M).toList with ⟨baseForest, t1⟩
  have hbase_spec := buildAVDForestM_level_spec P M (orthantRoots D M).toList
    (Finset.nodup_toList _) (fun r hr => orthantRoots_level (Finset.mem_toList.mp hr))
  have hbase_tm := buildAVDForestM_level_time P M (orthantRoots D M).toList
    (Finset.nodup_toList _) (fun r hr => orthantRoots_level (Finset.mem_toList.mp hr))
  dsimp only at hbase_spec hbase_tm
  rw [hbf_def] at hbase_spec hbase_tm
  dsimp only at hbase_spec hbase_tm
  have hbase_len : baseForest.length ≤ 2 ^ (D - 1) := by
    have := hbase_spec.2.2.1; rwa [Finset.length_toList, card_orthantRoots] at this
  have hbase_pts_le : ∀ T ∈ baseForest, T.points.card ≤ n := fun T hT => by
    have h := (hbase_spec.1 T hT).2.2.1
    rw [h]; exact Finset.card_filter_le _ _
  have hbase_cov : ∀ p ∈ P, ∃ T ∈ baseForest, DiscPoint.IsAncestorOrEq T.root p := by
    intro p hp
    have hr := ancestor_boundingLevel_mem_orthantRoots hp
    set r := p.ancestor (M - p.level).toNat
    have hrp : DiscPoint.IsAncestorOrEq r p := DiscPoint.isAncestorOrEq_of_ancestor p _
    obtain ⟨T, hT, hTr⟩ := hbase_spec.2.2.2 r (Finset.mem_toList.mpr hr)
      ⟨p, Finset.mem_filter.mpr ⟨hp, hrp⟩⟩
    exact ⟨T, hT, hTr.symm ▸ hrp⟩
  have hbase_inP : ∀ x, (isInBasePM baseForest x).ret = true ↔ x ∈ P :=
    isInBasePM_correct baseForest (fun T hT => (hbase_spec.1 T hT).2.2.1) hbase_cov
  have hbase_nodes_sum : (baseForest.map fun T => T.nodes.card).sum ≤ 6 * A ^ 2 * n := by
    have h1 := hbase_tm.2.2
    rw [Finset.length_toList, card_orthantRoots] at h1
    have h2 : 2 ^ (D - 1) + 1 ≤ 2 * A := by omega
    have h3 : 2 * n + 2 ^ (D - 1) ≤ 3 * A * n := by
      have hAn : 2 ^ (D - 1) ≤ A * n := h2D.trans (Nat.le_mul_of_pos_right A hn_pos)
      have h2n : 2 * n ≤ 2 * (A * n) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left n hA_pos)
      have h3eq : 3 * A * n = 2 * (A * n) + A * n := by ring
      omega
    calc (baseForest.map fun T => T.nodes.card).sum
        ≤ (2 ^ (D - 1) + 1) * (2 * n + 2 ^ (D - 1)) := h1
      _ ≤ (2 * A) * (3 * A * n) := Nat.mul_le_mul h2 h3
      _ = 6 * A ^ 2 * n := by ring
  set N := 6 * A ^ 2 * n with hN_def
  have hbase_each_N : ∀ T ∈ baseForest, T.nodes.card ≤ N := fun T hT =>
    (List.le_sum_of_mem (List.mem_map_of_mem hT)).trans hbase_nodes_sum
  -- Stage 2: Base tables
  rcases hbt_def : buildBaseTablesM baseForest baseForest with ⟨baseTables, t2⟩
  have hbt_spec := buildBaseTablesM_spec baseForest baseForest n hbase_pts_le hbase_inP
    (fun T hT p hp hTp => T.points_subset_nodes (by
      rw [(hbase_spec.1 T hT).2.2.1, Finset.mem_filter]; exact ⟨hp, hTp⟩))
  dsimp only at hbt_spec
  rw [hbt_def] at hbt_spec
  dsimp only at hbt_spec
  have hbt_fst : baseTables.map Prod.fst = baseForest := hbt_spec.1
  have hbt_len : baseTables.length ≤ 2 ^ (D - 1) := by
    have := congrArg List.length hbt_fst; simp only [List.length_map] at this; omega
  have hbt_mem_base : ∀ e ∈ baseTables, e.1 ∈ baseForest := fun e he =>
    hbt_fst ▸ List.mem_map_of_mem he
  have hbaseTablesSpec : BaseTablesSpec P M N baseTables := by
    rw [baseTablesSpec_iff]
    refine ⟨fun e he => (hbase_spec.1 e.1 (hbt_mem_base e he)).2.1, ?_, ?_,
      fun e he => (hbase_spec.1 e.1 (hbt_mem_base e he)).2.2.1,
      fun e he => hbase_each_N e.1 (hbt_mem_base e he), hbt_spec.2.2⟩
    · have hmap : (baseTables.map fun e => e.1.root) = baseForest.map CompressedQuadtree.root := by
        rw [← hbt_fst, List.map_map]; rfl
      rw [hmap]; exact hbase_spec.2.1
    · intro p hp
      obtain ⟨T, hT, hTp⟩ := hbase_cov p hp
      have hTm : T ∈ baseTables.map Prod.fst := hbt_fst.symm ▸ hT
      rw [List.mem_map] at hTm
      obtain ⟨e, he, rfl⟩ := hTm
      exact ⟨e, he, hTp⟩
  -- Stage 3 & 4: Refinement points collection and deduplication
  rcases hrp_def : collectRefPtsM baseForest with ⟨refPtsRaw, t3⟩
  have hrefRaw_spec := collectRefPtsM_spec baseForest
  rw [hrp_def] at hrefRaw_spec
  dsimp only at hrefRaw_spec
  have hrefRaw_len : refPtsRaw.length ≤ 6 * A ^ 4 * n := by
    calc refPtsRaw.length
        ≤ (baseForest.map fun T => T.nodes.card).sum * 3 ^ (D - 1) := hrefRaw_spec.1
      _ ≤ (6 * A ^ 2 * n) * A ^ 2 := Nat.mul_le_mul hbase_nodes_sum h3D
      _ = 6 * A ^ 4 * n := by ring
  rcases hks_def : TimeM.mergeSort (refPtsRaw.map ZOrderKey.mk) with ⟨refKeysSorted, t4a⟩
  rcases hkd_def : dedupSortedM refKeysSorted with ⟨refKeysDedup, t4b⟩
  obtain ⟨Q', hQ'_eq⟩ : ∃ S, (refKeysDedup.map ZOrderKey.pt).toFinset = S := ⟨_, rfl⟩
  have hQ'_mem : ∀ x, x ∈ Q' ↔ x ∈ refPtsRaw := by
    intro x
    rw [← hQ'_eq, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hkd := dedupSortedM_mem refKeysSorted k
      rw [hkd_def] at hkd
      have h1 : k ∈ refKeysSorted := hkd.mp hk
      have hks := (TimeM.mergeSort_perm (refPtsRaw.map ZOrderKey.mk)).mem_iff (a := k)
      rw [hks_def] at hks
      have h2 : k ∈ refPtsRaw.map ZOrderKey.mk := hks.mp h1
      rw [List.mem_map] at h2
      obtain ⟨y, hy, hyk⟩ := h2
      rwa [← congrArg ZOrderKey.pt hyk]
    · intro hx
      refine ⟨⟨x⟩, ?_, rfl⟩
      have hkd := dedupSortedM_mem refKeysSorted ⟨x⟩
      rw [hkd_def] at hkd
      rw [hkd]
      have hks := (TimeM.mergeSort_perm (refPtsRaw.map ZOrderKey.mk)).mem_iff (a := ⟨x⟩)
      rw [hks_def] at hks
      exact hks.mpr (List.mem_map_of_mem hx)
  have hQ'_card : Q'.card ≤ 6 * A ^ 4 * n := by
    have h1 : Q' = refPtsRaw.toFinset := by ext x; rw [hQ'_mem x, List.mem_toFinset]
    rw [h1]; exact (List.toFinset_card_le refPtsRaw).trans hrefRaw_len
  -- Stage 5: Refined forest
  rcases hrf_def : buildAVDForestM Q'.toList (refRoots D M).toList with ⟨refForest, t5⟩
  have href_spec := buildAVDForestM_level_spec Q' M (refRoots D M).toList
    (Finset.nodup_toList _) (fun r hr => refRoots_level (Finset.mem_toList.mp hr))
  have href_tm := buildAVDForestM_level_time Q' M (refRoots D M).toList
    (Finset.nodup_toList _) (fun r hr => refRoots_level (Finset.mem_toList.mp hr))
  dsimp only at href_spec href_tm
  rw [hrf_def] at href_spec href_tm
  dsimp only at href_spec href_tm
  have href_len : refForest.length ≤ 4 ^ (D - 1) := by
    have := href_spec.2.2.1; rwa [Finset.length_toList, card_refRoots] at this
  have href_nodes_sum : (refForest.map fun T' => T'.nodes.card).sum ≤ 26 * A ^ 5 * n := by
    have h1 := href_tm.2.2
    rw [Finset.length_toList, card_refRoots] at h1
    have h2 : 2 ^ (D - 1) + 1 ≤ 2 * A := by omega
    have h3 : 2 * Q'.card + 4 ^ (D - 1) ≤ 13 * A ^ 4 * n := by
      have hA24 : A ^ 2 ≤ A ^ 4 := Nat.pow_le_pow_right hA_pos (by omega)
      have h4n : 4 ^ (D - 1) ≤ A ^ 4 * n :=
        (h4D.trans hA24).trans (Nat.le_mul_of_pos_right _ hn_pos)
      have h13 : 13 * A ^ 4 * n = 2 * (6 * A ^ 4 * n) + A ^ 4 * n := by ring
      omega
    calc (refForest.map fun T' => T'.nodes.card).sum
        ≤ (2 ^ (D - 1) + 1) * (2 * Q'.card + 4 ^ (D - 1)) := h1
      _ ≤ (2 * A) * (13 * A ^ 4 * n) := Nat.mul_le_mul h2 h3
      _ = 26 * A ^ 5 * n := by ring
  have href_each_spec : ∀ T' ∈ refForest, RefinedTreeSpec P M baseTables T' := by
    intro T' hT'
    obtain ⟨-, hT'_lev, hT'_pts, -⟩ := href_spec.1 T' hT'
    rw [refinedTreeSpec_iff]
    refine ⟨hT'_lev, ?_, ?_, ?_⟩
    · intro p hp hT'p
      obtain ⟨T, hT, hTp⟩ := hbase_cov p hp
      have hp_nodes : p ∈ T.nodes := T.points_subset_nodes
        (by rw [(hbase_spec.1 T hT).2.2.1, Finset.mem_filter]; exact ⟨hp, hTp⟩)
      apply T'.points_subset_nodes
      rw [hT'_pts, Finset.mem_filter]
      exact ⟨(hQ'_mem p).mpr ((hrefRaw_spec.2.2 p).mpr ⟨T, hT, p, hp_nodes, Or.inl rfl⟩), hT'p⟩
    · intro e he u hu hT'u
      apply T'.points_subset_nodes
      rw [hT'_pts, Finset.mem_filter]
      exact ⟨(hQ'_mem u).mpr
        ((hrefRaw_spec.2.2 u).mpr ⟨e.1, hbt_mem_base e he, u, hu, Or.inl rfl⟩), hT'u⟩
    · intro e he u hu w hw hT'w
      apply T'.points_subset_nodes
      rw [hT'_pts, Finset.mem_filter]
      exact ⟨(hQ'_mem w).mpr ((hrefRaw_spec.2.2 w).mpr
        ⟨e.1, hbt_mem_base e he, u, hu, Or.inr (DiscPoint.mem_horizNeighborFinset_iff.mp hw)⟩),
        hT'w⟩
  -- Stage 6: Refined representative tables
  rcases hrt_def : buildRefTablesM baseForest baseTables refForest with ⟨refTables, t6⟩
  have hrt_spec := buildRefTablesM_spec baseForest baseTables refForest hbase_pts_le hbase_inP
    hbaseTablesSpec href_each_spec
  dsimp only at hrt_spec
  rw [hrt_def] at hrt_spec
  dsimp only at hrt_spec
  have hrt_fst : refTables.map Prod.fst = refForest := hrt_spec.1
  have hrt_mem_ref : ∀ rt ∈ refTables, rt.1 ∈ refForest := fun rt hrt =>
    hrt_fst ▸ List.mem_map_of_mem hrt
  have hrt_of_ref : ∀ T' ∈ refForest, ∃ rt ∈ refTables, rt.1 = T' := fun T' hT' =>
    List.mem_map.mp (hrt_fst.symm ▸ hT')
  have hrt_len : refTables.length ≤ 4 ^ (D - 1) := by
    have := congrArg List.length hrt_fst; simp only [List.length_map] at this; omega
  have hrt_lev : ∀ rt ∈ refTables, rt.1.root.level = M := fun rt hrt =>
    (href_spec.1 rt.1 (hrt_mem_ref rt hrt)).2.1
  have hrt_nodup : (refTables.map fun rt => rt.1.root).Nodup := by
    have hmap : (refTables.map fun rt => rt.1.root) = refForest.map CompressedQuadtree.root := by
      rw [← hrt_fst, List.map_map]; rfl
    rw [hmap]; exact href_spec.2.1
  have hrt_sz : ∀ rt ∈ refTables, rt.2.size = rt.1.sortedNodes.size := fun rt hrt =>
    (hrt_spec.2.2 rt hrt).1
  -- Stage 7: Exterior representatives
  obtain ⟨extReps, hext_eq⟩ : ∃ L,
      (baseTables.filterMap fun e => if h : 0 < e.2.size then (e.2[0]'h).1 else none) = L :=
    ⟨_, rfl⟩
  have hext_len : extReps.length ≤ 3 ^ (D - 1) + 2 := by
    have h1 : extReps.length ≤ baseTables.length := by
      rw [← hext_eq]; exact List.length_filterMap_le _ _
    have h2 : 2 ^ (D - 1) ≤ 3 ^ (D - 1) := Nat.pow_le_pow_left (by omega) _
    omega
  have hext_sub_P : ∀ r ∈ extReps, r ∈ P := by
    intro r hr
    rw [← hext_eq, List.mem_filterMap] at hr
    obtain ⟨e, he, hval⟩ := hr
    split_ifs at hval with h0
    obtain ⟨hsz, hspec⟩ := hbt_spec.2.2 e he
    obtain ⟨h0', hrt⟩ := e.1.sortedNodes_zero_eq_root
    have hhi := (hspec 0 h0' h0).1
    rw [hrt, hval] at hhi
    exact (isHighestIn_some_iff.mp hhi).1
  have hext_opt : ∀ q : DiscPoint D,
      (∀ rt ∈ refTables, ¬ DiscPoint.IsAncestorOrEq rt.1.root q) →
      ∀ p ∈ P, ∃ r ∈ extReps, d2 q r ≤ d2 q p := by
    intro q hq_ext p hp
    obtain ⟨T, hT, hTp⟩ := hbase_cov p hp
    have hT_orth : T.root ∈ orthantRoots D M := Finset.mem_toList.mp (hbase_spec.1 T hT).1
    have hT_lev : T.root.level = M := (hbase_spec.1 T hT).2.1
    have hroot_Q' : T.root ∈ Q' := (hQ'_mem T.root).mpr
      ((hrefRaw_spec.2.2 T.root).mpr ⟨T, hT, T.root, T.root_mem_nodes, Or.inl rfl⟩)
    have hq_not_T : ¬ DiscPoint.IsAncestorOrEq T.root q := by
      have hmem_ref : T.root ∈ (refRoots D M).toList :=
        Finset.mem_toList.mpr (orthantRoots_subset_refRoots D M hT_orth)
      obtain ⟨T', hT', hT'r⟩ := href_spec.2.2.2 T.root hmem_ref
        ⟨T.root, Finset.mem_filter.mpr ⟨hroot_Q', DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩⟩
      obtain ⟨rt, hrt, rfl⟩ := hrt_of_ref T' hT'
      rw [← hT'r]; exact hq_ext rt hrt
    have hq_not_nbr : ∀ w ∈ T.root.horizNeighborFinset, ¬ DiscPoint.IsAncestorOrEq w q := by
      intro w hw
      have hnbr := DiscPoint.mem_horizNeighborFinset_iff.mp hw
      have hw_Q' : w ∈ Q' := (hQ'_mem w).mpr
        ((hrefRaw_spec.2.2 w).mpr ⟨T, hT, T.root, T.root_mem_nodes, Or.inr hnbr⟩)
      have hw_ref : w ∈ refRoots D M := by
        have h1 := horizNeighbor_ancestor_mem_refRoots hT_orth
          (DiscPoint.isAncestorOrEq_of_ancestor T.root 0) hnbr
        have h0 : (M - w.level).toNat = 0 := by have := hnbr.1; omega
        rw [h0, DiscPoint.ancestor_zero] at h1; exact h1
      obtain ⟨T', hT', hT'r⟩ := href_spec.2.2.2 w (Finset.mem_toList.mpr hw_ref)
        ⟨w, Finset.mem_filter.mpr ⟨hw_Q', DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩⟩
      obtain ⟨rt, hrt, rfl⟩ := hrt_of_ref T' hT'
      rw [← hT'r]; exact hq_ext rt hrt
    have hT_bt : T ∈ baseTables.map Prod.fst := hbt_fst.symm ▸ hT
    rw [List.mem_map] at hT_bt
    obtain ⟨e, he, rfl⟩ := hT_bt
    obtain ⟨hsz, hspec⟩ := hbt_spec.2.2 e he
    obtain ⟨h0', hrt⟩ := e.1.sortedNodes_zero_eq_root
    have h0 : 0 < e.2.size := by omega
    have hhi := (hspec 0 h0' h0).1
    rw [hrt] at hhi
    cases hval : (e.2[0]'h0).1 with
    | none => rw [hval] at hhi; exact absurd hTp ((isHighestIn_none_iff.mp hhi) p hp)
    | some h =>
      rw [hval] at hhi
      obtain ⟨-, hTh, hmax⟩ := isHighestIn_some_iff.mp hhi
      refine ⟨h, hext_eq ▸ List.mem_filterMap.mpr ⟨e, he, by simp [h0, hval]⟩, ?_⟩
      exact d2_le_of_exterior_highest hT_lev hq_not_T hq_not_nbr hTp hTh (hmax p hp hTp)
  -- Assemble `avd`
  have havd_eq : (buildDiscreteAVDM P).ret = { refTables := refTables, extReps := extReps } := by
    unfold buildDiscreteAVDM
    simp only [TimeM.ret_bind, TimeM.ret_pure, ← hM_def, hbf_def, hbt_def, hrp_def, hks_def,
      hkd_def, hQ'_eq, hrf_def, hrt_def, hext_eq]
  have havd_time : (buildDiscreteAVDM P).time =
      t1 + (t2 + (t3 + (t4a + (t4b + (t5 + (t6 + (baseTables.length + 0))))))) := by
    unfold buildDiscreteAVDM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ← hM_def,
      hbf_def, hbt_def, hrp_def, hks_def, hkd_def, hQ'_eq, hrf_def, hrt_def]
  dsimp only
  rw [havd_eq]
  set avd : DiscreteAVD D := { refTables := refTables, extReps := extReps }
  have hint_eq : interiorCount refTables = (refForest.map fun T' => T'.nodes.card).sum := by
    have h1 : (refTables.map fun rt => rt.1.sortedNodes.size) =
        refForest.map (fun T' => T'.nodes.card) := by
      rw [← hrt_fst, List.map_map]
      apply List.map_congr_left
      intro rt _; exact rt.1.sortedNodes_size
    unfold interiorCount; rw [h1]
  -- (1) Region count bound
  have h1_rc : avd.regionCount ≤ 2 ^ (5 * D + 5) * P.card := by
    unfold DiscreteAVD.regionCount; dsimp only [avd]; rw [hint_eq]
    have hpow : 2 ^ (5 * D + 5) = 32 * A ^ 5 := by
      dsimp only [A]; rw [pow_add, show 5 * D = D * 5 by ring, pow_mul]; ring
    rw [hpow]
    have hA5n : 1 ≤ A ^ 5 * n := Nat.mul_pos (Nat.pow_pos hA_pos) hn_pos
    have h32 : 32 * A ^ 5 * n = 26 * A ^ 5 * n + 6 * (A ^ 5 * n) := by ring
    change (refForest.map fun T' => T'.nodes.card).sum + 1 ≤ 32 * A ^ 5 * n
    omega
  -- (2) Representative count & membership in `P`
  have h2_reps : ∀ idx : Fin avd.regionCount,
      (avd.repsOf idx).length ≤ 3 ^ (D - 1) + 2 ∧ ∀ r ∈ avd.repsOf idx, r ∈ P := by
    intro idx
    unfold DiscreteAVD.repsOf; dsimp only [avd]
    split_ifs with hlt
    · obtain ⟨rt, hrt, i, hi, hlk⟩ := lookupRegionAux_some_of_lt refTables hlt
      rw [hlk]
      have hsz := hrt_sz rt hrt
      have hi' : i < rt.2.size := by omega
      simp only [hi', ↓reduceDIte]
      have hsp := (hrt_spec.2.2 rt hrt).2 i hi hi'
      exact ⟨hsp.1, hsp.2.1⟩
    · exact ⟨hext_len, hext_sub_P⟩
  -- (3) Preprocessing time bound via `avd_preproc_time_arith`
  have h3_time : (buildDiscreteAVDM P).time ≤ 2 ^ (9 * D + 15) * n * (Nat.clog 2 (n + 1) + 1) := by
    rw [havd_time]
    obtain ⟨bPts, hbPts_eq⟩ : ∃ x, (baseForest.map fun T => T.points.card).sum = x := ⟨_, rfl⟩
    obtain ⟨bNodes, hbNodes_eq⟩ : ∃ x, (baseForest.map fun T => T.nodes.card).sum = x := ⟨_, rfl⟩
    obtain ⟨rPts, hrPts_eq⟩ : ∃ x, (refForest.map fun T => T.points.card).sum = x := ⟨_, rfl⟩
    obtain ⟨rNodes, hrNodes_eq⟩ : ∃ x, (refForest.map fun T => T.nodes.card).sum = x := ⟨_, rfl⟩
    obtain ⟨c1, hc1_eq⟩ : ∃ x, Nat.clog 2 (n + 1) = x := ⟨_, rfl⟩
    obtain ⟨c2, hc2_eq⟩ : ∃ x, Nat.clog 2 (n + 2) = x := ⟨_, rfl⟩
    obtain ⟨cN, hcN_eq⟩ : ∃ x, Nat.clog 2 (6 * (2 ^ D) ^ 2 * n + 1) = x := ⟨_, rfl⟩
    obtain ⟨craw, hcraw_eq⟩ : ∃ x, Nat.clog 2 (refPtsRaw.length + 1) = x := ⟨_, rfl⟩
    obtain ⟨cQ, hcQ_eq⟩ : ∃ x, Nat.clog 2 (Q'.card + 2) = x := ⟨_, rfl⟩
    rw [hc1_eq]
    have hbPts' : bPts ≤ n := by
      have h := hbase_tm.2.1; rwa [hbPts_eq, ← hn_def] at h
    have hbn' : bNodes ≤ 6 * (2 ^ D) ^ 2 * n := by
      have h := hbase_nodes_sum; rwa [hbNodes_eq, hN_def, hA_def] at h
    have hraw' : refPtsRaw.length ≤ 6 * (2 ^ D) ^ 4 * n := by
      have h := hrefRaw_len; rwa [hA_def] at h
    have hQ'c : Q'.card ≤ 6 * (2 ^ D) ^ 4 * n := by
      have h := hQ'_card; rwa [hA_def] at h
    have hrPts' : rPts ≤ Q'.card := by
      have h := href_tm.2.1; rwa [hrPts_eq] at h
    have hrn' : rNodes ≤ 26 * (2 ^ D) ^ 5 * n := by
      have h := href_nodes_sum; rwa [hrNodes_eq, hA_def] at h
    have hc2_le : c2 ≤ c1 + 2 := by
      rw [← hc1_eq, ← hc2_eq]; exact clog2_add_two_le n
    have hcN_le : cN ≤ 6 * D + (c1 + 1) + 10 := by
      rw [← hc1_eq, ← hcN_eq]; exact clog2_six_pow2_le D n
    have hcraw_le : craw ≤ 6 * D + (c1 + 1) + 10 := by
      rw [← hc1_eq, ← hcraw_eq]; exact clog2_le_of_six_pow4 D n refPtsRaw.length hraw'
    have hcQ_le : cQ ≤ 4 * D + (c1 + 1) + 4 := by
      rw [← hc1_eq, ← hcQ_eq]; exact clog2_add_two_of_six_pow4 D n Q'.card hQ'c
    have ht1' : t1 ≤ 2 ^ (D - 1) * n +
        12 * (2 ^ (D - 1) + 1) * (bPts + 2 ^ (D - 1)) * (D + c2 + 4) := by
      have h := hbase_tm.1
      rwa [Finset.length_toList, card_orthantRoots, hbPts_eq, ← hn_def, hc2_eq] at h
    have ht2' : t2 ≤ (2 * bNodes + baseForest.length) * (baseForest.length + c1 + 2) := by
      have h := hbt_spec.2.1; rwa [hbNodes_eq, hc1_eq] at h
    have ht3' : t3 = bNodes * 3 ^ (D - 1) := by
      have h := hrefRaw_spec.2.1; rwa [hbNodes_eq] at h
    have ht4a' : t4a ≤ refPtsRaw.length * craw := by
      have hm := TimeM.mergeSort_time (refPtsRaw.map ZOrderKey.mk)
      rw [hks_def, List.length_map] at hm
      rw [← hcraw_eq]
      exact hm.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Nat.le_succ _)))
    have ht4b' : t4b ≤ refPtsRaw.length := by
      have hd := dedupSortedM_time refKeysSorted
      rw [hkd_def] at hd
      have hlen := TimeM.mergeSort_same_length (refPtsRaw.map ZOrderKey.mk)
      rw [hks_def, List.length_map] at hlen
      rwa [hlen] at hd
    have ht5' : t5 ≤ 4 ^ (D - 1) * Q'.card +
        12 * (2 ^ (D - 1) + 1) * (rPts + 4 ^ (D - 1)) * (D + cQ + 4) := by
      have h := href_tm.1
      rwa [Finset.length_toList, card_refRoots, hrPts_eq, hcQ_eq] at h
    have ht6' : t6 ≤ (2 * rNodes + 2 * refForest.length) *
        ((baseForest.length + c1 + 2) +
          (2 * 3 ^ (D - 1) * (baseTables.length + 3 * cN + 2) + baseTables.length + cN + 4)) := by
      have h := hrt_spec.2.1
      rwa [hrNodes_eq, hN_def, hA_def, hc1_eq, hcN_eq] at h
    exact avd_preproc_time_arith D n hn_pos baseForest.length baseTables.length
      bPts bNodes refPtsRaw.length Q'.card refForest.length rPts rNodes
      c1 c2 cN craw cQ t1 t2 t3 t4a t4b t5 t6
      hbase_len hbt_len hbPts' hbn' hraw' hQ'c href_len hrPts' hrn'
      hc2_le hcN_le hcraw_le hcQ_le ht1' ht2' ht3' ht4a' ht4b' ht5' ht6'
  -- (5) Exact partition of `𝒟^D`
  have h5_part : ∀ q : DiscPoint D, ∃! idx : Fin avd.regionCount, q ∈ avd.regionOf idx := by
    intro q
    have hu := interiorRegion_exists_unique refTables hrt_lev hrt_nodup q
    by_cases hex : ∃ rt ∈ refTables, DiscPoint.IsAncestorOrEq rt.1.root q
    · obtain ⟨k, ⟨hk_lt, hk_mem⟩, hk_uniq⟩ := hu.1 hex
      have hk_rc : k < avd.regionCount := by unfold DiscreteAVD.regionCount; dsimp only [avd]; omega
      refine ⟨⟨k, hk_rc⟩, ?_, ?_⟩
      · unfold DiscreteAVD.regionOf; dsimp only [avd]; simp only [hk_lt, ↓reduceIte]; exact hk_mem
      · intro idx hidx
        unfold DiscreteAVD.regionOf at hidx; dsimp only [avd] at hidx
        split_ifs at hidx with hidx_lt
        · exact Fin.ext (hk_uniq idx.1 ⟨hidx_lt, hidx⟩)
        · obtain ⟨rt, hrt, hrtq⟩ := hex
          exact False.elim (hidx rt hrt hrtq)
    · push Not at hex
      have hlast : interiorCount refTables < avd.regionCount := by
        unfold DiscreteAVD.regionCount; dsimp only [avd]; omega
      refine ⟨⟨interiorCount refTables, hlast⟩, ?_, ?_⟩
      · unfold DiscreteAVD.regionOf; dsimp only [avd]; simp only [lt_irrefl, ↓reduceIte]; exact hex
      · intro idx hidx
        unfold DiscreteAVD.regionOf at hidx; dsimp only [avd] at hidx
        split_ifs at hidx with hidx_lt
        · exact False.elim (hu.2 hex idx.1 hidx)
        · have : idx.1 < interiorCount refTables + 1 := idx.2
          exact Fin.ext (show idx.1 = interiorCount refTables by omega)
  -- (6) Exact `d_2` optimality on every region
  have h6_opt : ∀ (idx : Fin avd.regionCount) (q : DiscPoint D), q ∈ avd.regionOf idx →
      ∀ p ∈ P, ∃ r ∈ avd.repsOf idx, d2 q r ≤ d2 q p := by
    intro idx q hq p hp
    unfold DiscreteAVD.regionOf at hq
    unfold DiscreteAVD.repsOf
    dsimp only [avd] at hq ⊢
    split_ifs at hq ⊢ with hlt
    · obtain ⟨rt, hrt, i, hi, hlk⟩ := lookupRegionAux_some_of_lt refTables hlt
      rw [hlk]
      simp only [interiorRegion, hlk, hi, ↓reduceDIte] at hq
      have hsz := hrt_sz rt hrt
      have hi' : i < rt.2.size := by omega
      simp only [hi', ↓reduceDIte]
      exact ((hrt_spec.2.2 rt hrt).2 i hi hi').2.2.2 q hq p hp
    · exact hext_opt q hq p hp
  -- (4) Query time & (7) Query correctness
  have hlocate_reps : ∀ q : DiscPoint D,
      ∃ idx : Fin avd.regionCount, q ∈ avd.regionOf idx ∧
        (locateRepsAuxM q refTables extReps).ret = avd.repsOf idx := by
    intro q
    obtain ⟨idx, hidx, -⟩ := h5_part q
    refine ⟨idx, hidx, ?_⟩
    have hlr := locateRepsAuxM_ret q refTables extReps hrt_lev hrt_nodup hrt_sz
    unfold DiscreteAVD.regionOf at hidx
    unfold DiscreteAVD.repsOf
    dsimp only [avd] at hidx ⊢
    split_ifs at hidx ⊢ with hlt
    · obtain ⟨rt, -, i, hi, hlk, hret⟩ := hlr.2 idx.1 hlt hidx
      rw [hlk, hret]; simp only [hi, ↓reduceDIte]
    · exact hlr.1 hidx
  have h4_qtime : ∀ q : DiscPoint D,
      (queryDiscreteAVDM avd q).time ≤ 2 ^ (2 * D + 6) + 3 * Nat.clog 2 (n + 1) := by
    intro q
    unfold queryDiscreteAVDM
    simp only [TimeM.time_bind]
    dsimp only [avd]
    set N' := 26 * A ^ 5 * n
    have hcard_rt : ∀ rt ∈ refTables, rt.1.nodes.card ≤ N' := fun rt hrt =>
      (List.le_sum_of_mem (List.mem_map_of_mem (hrt_mem_ref rt hrt))).trans href_nodes_sum
    have ht_loc := locateRepsAuxM_time q refTables extReps N' hcard_rt
    obtain ⟨idx, -, hrep_eq⟩ := hlocate_reps q
    have ht_pick : (pickMinD2M q (locateRepsAuxM q refTables extReps).ret).time ≤
        3 ^ (D - 1) + 2 := by
      rw [pickMinD2M_time, hrep_eq]; exact (h2_reps idx).1
    have hclog_N' : Nat.clog 2 (N' + 1) ≤ 5 + 5 * D + Nat.clog 2 (n + 1) := by
      have hA5_pos : 1 ≤ A ^ 5 := Nat.pow_pos hA_pos
      have hsz : N' + 1 ≤ 32 * A ^ 5 * (n + 1) := by
        have h1 : 26 * A ^ 5 * n ≤ 32 * A ^ 5 * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by omega))
        have h2 : 32 * A ^ 5 * (n + 1) = 32 * A ^ 5 * n + 32 * A ^ 5 := by ring
        dsimp only [N']; omega
      have h1 := (Nat.clog_monotone 2 hsz).trans (clog2_mul_le_add (32 * A ^ 5) (n + 1))
      have h2 := clog2_mul_le_add 32 (A ^ 5)
      have h32 : Nat.clog 2 32 = 5 := by decide
      have hA5 : Nat.clog 2 (A ^ 5) = 5 * D := by
        rw [show A ^ 5 = 2 ^ (5 * D) from by dsimp only [A]; rw [← pow_mul, Nat.mul_comm]]
        exact Nat.clog_pow 2 (5 * D) one_lt_two
      omega
    have hpow : 2 ^ (2 * D + 6) = 64 * A ^ 2 := by
      dsimp only [A]; rw [pow_add, show 2 * D = D * 2 by ring, pow_mul]; ring
    have hD_A2 : D ≤ A ^ 2 :=
      Nat.lt_two_pow_self.le.trans
        (by simpa using Nat.pow_le_pow_right hA_pos (show 1 ≤ 2 by omega))
    have h1_A2 : 1 ≤ A ^ 2 := Nat.pow_pos hA_pos
    rw [hpow]
    omega
  have h7_qcor : ∀ q : DiscPoint D, ∃ r ∈ P,
      (queryDiscreteAVDM avd q).ret = some r ∧
      (∀ p ∈ P, d2 q r ≤ d2 q p) ∧
      (∀ p ∈ P, d1 q r ≤ d1 q p + 2) := by
    intro q
    obtain ⟨idx, hq_reg, hrep_eq⟩ := hlocate_reps q
    unfold queryDiscreteAVDM
    simp only [TimeM.ret_bind]
    dsimp only [avd]
    rw [hrep_eq]
    obtain ⟨p₀, hp₀⟩ := hP
    obtain ⟨r₀, hr₀_mem, -⟩ := h6_opt idx q hq_reg p₀ hp₀
    cases hres : (pickMinD2M q (avd.repsOf idx)).ret with
    | none =>
      have hemp := (pickMinD2M_none_iff q (avd.repsOf idx)).mp hres
      rw [hemp] at hr₀_mem; simp at hr₀_mem
    | some r =>
      obtain ⟨hr_mem, hr_min⟩ := pickMinD2M_some_spec hres
      have hrP : r ∈ P := (h2_reps idx).2 r hr_mem
      have hd2_opt : ∀ p ∈ P, d2 q r ≤ d2 q p := fun p hp => by
        obtain ⟨c, hc_mem, hc_le⟩ := h6_opt idx q hq_reg p hp
        exact (hr_min c hc_mem).trans hc_le
      refine ⟨r, hrP, rfl, hd2_opt, fun p hp => ?_⟩
      have h1 := d1_le_d2_le_d1_add_two q r
      have h2 := d1_le_d2_le_d1_add_two q p
      have h3 := hd2_opt p hp
      omega
  exact ⟨h1_rc, h2_reps, h3_time, h4_qtime, h5_part, h6_opt, h7_qcor⟩

end Papers.arxiv_2402_14604
