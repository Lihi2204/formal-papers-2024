module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.ComplexityMostEnvious
public import Papers.arxiv_2409_01963.ComplexityReduction
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Executable Algorithm 2 Definitions, Loop Invariant, and Single-Step Analysis

This module defines the fully executable integer-valuation version of Algorithm 2
(`approxMMSandEFXStepRaw` and `approxMMSandEFXIterRaw`, parameterized by PTAS accuracy `k_mms` and
EFX threshold `p / q`) for Hannaneh Akrami and Nidhi Rathi, *Achieving Maximin Share and EFX/EF1
Guarantees Simultaneously* (`arXiv:2409.01963`), defines its loop invariant `Alg2Inv`, and proves
initialization (`initAlg2State_inv`) and single-step invariant preservation / strict progress
(`approxMMSandEFXStepRaw_spec`).

The companion module `Papers.arxiv_2409_01963.ComplexityAlg2` establishes the pseudo-polynomial
and polynomial termination bounds (`approxMMSandEFXIterRaw_pseudo_spec`,
`approxMMSandEFXIterRaw_poly_spec`), and `Papers.arxiv_2409_01963.ComplexityMain` certifies
`ComputableInPolyTime` and proves Theorems `thm:pseudo-poly`, `thm:poly`, and `thm:polyEF1`.

## Main definitions

* `Papers.arxiv_2409_01963.precomputeMMS`: runs `ptasMMSPartition` and `minBinLoad` for each
  agent row.
* `Papers.arxiv_2409_01963.shrinkBundle`: greedily trims a bundle until every proper subset has
  value `< (2/3) * hatM_j` for all remaining agents `j`.
* `Papers.arxiv_2409_01963.approxMMSandEFXStepRaw`,
  `Papers.arxiv_2409_01963.approxMMSandEFXIterRaw`: executable step and iterated Algorithm 2.
* `Papers.arxiv_2409_01963.fuelPseudo`, `Papers.arxiv_2409_01963.fuelPoly`: step budgets for
  pseudo-polynomial and polynomial regimes.
* `Papers.arxiv_2409_01963.Alg2Inv`: loop invariant of Algorithm 2.

## Main results

* `Papers.arxiv_2409_01963.precomputeMMS_props`: validity and load lower bounds of precomputed
  PTAS partitions.
* `Papers.arxiv_2409_01963.initAlg2State_inv`: initial state satisfies `Alg2Inv`.
* `Papers.arxiv_2409_01963.approxMMSandEFXStepRaw_spec`: single-step preservation of `Alg2Inv`
  and strict progress in Case 1 or Case 2.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.Complexity Cslib.GameTheory.FairDivision.Indivisible

section ExecutableAlg2Defs

/-- Precompute `(ptasMMSPartition k_mms (n, row), minBinLoad n row hatC)` for every agent row. -/
@[expose] def precomputeMMS (k_mms : ℕ) (V : RawInstance) : List (List ℕ × ℕ) :=
  V.map fun row =>
    let hatC := ptasMMSPartition k_mms (V.length, row)
    (hatC, minBinLoad V.length row hatC)

/-- One greedy shrinking step on bundle `B`: drop the first good `g ∈ B` such that some remaining
agent `j ∈ remA` still values `B \ {g}` at least `(2/3) * hatM_j`. -/
@[expose] def shrinkBundleStep (V : RawInstance) (pre : List (List ℕ × ℕ)) (remA : List ℕ)
    (B : List ℕ) : List ℕ :=
  match B.find? fun g =>
    remA.any fun j =>
      decide (2 * (pre.getD j ([], 0)).2 ≤
        3 * rawBundleVal (V.getD j []) (B.filter fun x => !(x == g)))
  with
  | none => B
  | some g => B.filter fun x => !(x == g)

/-- Shrink bundle `B` to an inclusion-minimal subset valued `≥ (2/3) * hatM_j` by some
`j ∈ remA`. -/
@[expose] def shrinkBundle (V : RawInstance) (pre : List (List ℕ × ℕ)) (remA : List ℕ)
    (B : List ℕ) : List ℕ :=
  (shrinkBundleStep V pre remA)^[B.length] B

/-- Case-1 allocation update: free `aStar`'s old bundle and assign `Z` to `aStar`. -/
@[expose] def reassignCase1Raw (pa : List (Option ℕ)) (aStar : ℕ) (Z : List ℕ) : List (Option ℕ) :=
  (List.range pa.length).map fun g =>
    if Z.any fun x => x == g then some aStar
    else if pa.getD g none == some aStar then none
    else pa.getD g none

/-- Build the row-major `n' × n'` bipartite threshold adjacency bitstring on `bs' × remA`. -/
@[expose] def buildThresholdBits (V : RawInstance) (pre : List (List ℕ × ℕ)) (remA : List ℕ)
    (bs' : List (List ℕ)) : List Bool :=
  ((List.range remA.length).map fun u =>
    (List.range remA.length).map fun v =>
      let a := remA.getD v 0
      decide (2 * (pre.getD a ([], 0)).2 ≤
        3 * rawBundleVal (V.getD a []) (bs'.getD u []))).flatten

/-- Case-2 allocation update: assign matched bundle `bs'[u]` to `remA[v]` for each `(u, v) ∈ M'`
and mark matched agents as allocated. -/
@[expose] def assignMatchingRaw (pa : List (Option ℕ)) (alloc : List Bool) (remA : List ℕ)
    (bs' : List (List ℕ)) (M' : List (ℕ × ℕ)) : List (Option ℕ) × List Bool :=
  let pa' := (List.range pa.length).map fun g =>
    match M'.find? fun e => (bs'.getD e.1 []).any fun x => x == g with
    | none => pa.getD g none
    | some e => some (remA.getD e.2 0)
  let alloc' := (List.range alloc.length).map fun i =>
    alloc.getD i false || M'.any fun e => remA.getD e.2 0 == i
  (pa', alloc')

/-- Initial state for Algorithm 2: all goods unallocated, and agents with `hatM_i = 0` already
marked allocated (holding `∅`, which achieves `≥ (2/3) * 0`). -/
@[expose] def initAlg2State (V : RawInstance) (pre : List (List ℕ × ℕ)) :
    List (Option ℕ) × List Bool :=
  (List.replicate (V.headD []).length none,
    (List.range V.length).map fun i => (pre.getD i ([], 0)).2 == 0)

/-- Single iteration step of executable Algorithm 2 (`approxMMSandEFX`) with EFX threshold
`p / q`. -/
@[expose] def approxMMSandEFXStepRaw (p q : ℕ) (V : RawInstance) (pre : List (List ℕ × ℕ))
    (st : List (Option ℕ) × List Bool) : List (Option ℕ) × List Bool :=
  let pa := st.1
  let alloc := st.2
  let n := V.length
  let remA := (List.range n).filter fun i => !(alloc.getD i false)
  match remA with
  | [] => st
  | i0 :: _ =>
    let allocA := (List.range n).filter fun i => alloc.getD i false
    let remMask := pa.map Option.isNone
    let pre0 := pre.getD i0 ([], 0)
    let bs := reductionPartitionFromC 3 n (V.getD i0 []) pre0.1 pre0.2 remMask remA.length
    let bs' := bs.map fun B => shrinkBundle V pre remA B
    match bs'.find? fun B => (findMostEnviousRaw p q V pa allocA B).isSome with
    | some B =>
      match findMostEnviousRaw p q V pa allocA B with
      | none => st
      | some (aStar, Z) => (reassignCase1Raw pa aStar Z, alloc)
    | none =>
      let w := buildThresholdBits V pre remA bs'
      let M' := findThresholdMatchingRaw w remA.length
      assignMatchingRaw pa alloc remA bs' M'

/-- Pseudo-polynomial step budget `n + ∑_i ∑_g V[i][g]`. -/
@[expose] def fuelPseudo (V : RawInstance) : ℕ :=
  V.length + (V.map List.sum).sum

/-- Polynomial step budget `n + n * (1 + q * (Nat.log 2 (∑_i ∑_g V[i][g] + 1) + 1))`. -/
@[expose] def fuelPoly (q : ℕ) (V : RawInstance) : ℕ :=
  V.length + V.length * (1 + q * (Nat.log 2 ((V.map List.sum).sum + 1) + 1))

/-- Iterated executable Algorithm 2 with parameters `(k_mms, p, q)` and step budget `steps`. -/
@[expose] def approxMMSandEFXIterRaw (k_mms p q : ℕ) (steps : RawInstance → ℕ) (V : RawInstance) :
    List (Option ℕ) :=
  let pre := precomputeMMS k_mms V
  ((approxMMSandEFXStepRaw p q V pre)^[steps V] (initAlg2State V pre)).1

/-- Number of agents currently marked as allocated in `alloc`. -/
@[expose] def allocCountRaw (alloc : List Bool) : ℕ :=
  (alloc.filter id).length

theorem precomputeMMS_getD (k_mms : ℕ) (V : RawInstance) {i : ℕ} (hi : i < V.length) :
    ((precomputeMMS k_mms V).getD i ([], 0)).2 =
      minBinLoad V.length (V[i]'hi) (ptasMMSPartition k_mms (V.length, V[i]'hi)) := by
  have hiP : i < (precomputeMMS k_mms V).length := by simp [precomputeMMS, hi]
  rw [List.getD_eq_getElem _ _ hiP]; simp [precomputeMMS]

theorem shrinkBundleStep_sublist (V : RawInstance) (pre : List (List ℕ × ℕ)) (remA L : List ℕ) :
    List.Sublist (shrinkBundleStep V pre remA L) L := by
  unfold shrinkBundleStep
  cases L.find? _ with
  | none => exact List.Sublist.refl _
  | some _ => exact List.filter_sublist

theorem shrinkBundleStep_eq_match (V : RawInstance) (pre : List (List ℕ × ℕ)) (remA B : List ℕ) :
    shrinkBundleStep V pre remA B =
      match B.find? fun g => remA.any fun j =>
        decide (2 * (pre.getD j ([], 0)).2 ≤
          3 * rawBundleVal (V.getD j []) (B.filter fun x => !(x == g)))
      with
      | none => B
      | some g => B.filter fun x => !(x == g) := rfl

theorem initAlg2State_size_props (V : RawInstance) (pre : List (List ℕ × ℕ)) :
    (initAlg2State V pre).1.length = (V.headD []).length ∧
      (∀ a, some a ∈ (initAlg2State V pre).1 → a ≤ V.length) ∧
      (initAlg2State V pre).2.length = V.length := by
  refine ⟨by simp [initAlg2State], fun a ha => ?_, by simp [initAlg2State]⟩
  simp only [initAlg2State] at ha; cases (List.mem_replicate.1 ha).2

theorem reassignCase1Raw_size_props (pa : List (Option ℕ)) (aStar : ℕ) (Z : List ℕ) :
    (reassignCase1Raw pa aStar Z).length = pa.length ∧
      ∀ a, some a ∈ reassignCase1Raw pa aStar Z → a = aStar ∨ some a ∈ pa := by
  refine ⟨by simp [reassignCase1Raw], fun a ha => ?_⟩
  obtain ⟨g, _, hget⟩ := List.mem_map.1 ha
  split_ifs at hget with h1 h2
  · injection hget with h; exact Or.inl h.symm
  · rcases lt_or_ge g pa.length with hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt] at hget; exact Or.inr (hget ▸ List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ hge] at hget; cases hget

theorem assignMatchingRaw_size_props (pa : List (Option ℕ)) (alloc : List Bool) (remA : List ℕ)
    (bs' : List (List ℕ)) (M' : List (ℕ × ℕ)) :
    (assignMatchingRaw pa alloc remA bs' M').1.length = pa.length ∧
      (assignMatchingRaw pa alloc remA bs' M').2.length = alloc.length ∧
      ∀ a, some a ∈ (assignMatchingRaw pa alloc remA bs' M').1 →
        some a ∈ pa ∨ a = 0 ∨ a ∈ remA := by
  refine ⟨by simp [assignMatchingRaw], by simp [assignMatchingRaw], fun a ha => ?_⟩
  obtain ⟨g, _, hget⟩ := List.mem_map.1 ha
  cases hf : M'.find? (fun e => (bs'.getD e.1 []).any fun x => x == g) with
  | none =>
    rw [hf] at hget
    rcases lt_or_ge g pa.length with hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt] at hget; exact Or.inl (hget ▸ List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ hge] at hget; cases hget
  | some e =>
    rw [hf] at hget; injection hget with h; rw [← h]
    rcases lt_or_ge e.2 remA.length with hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt]; exact Or.inr (Or.inr (List.getElem_mem hlt))
    · rw [List.getD_eq_default _ _ hge]; exact Or.inr (Or.inl rfl)

theorem approxMMSandEFXStepRaw_eq_match (p q : ℕ) (V : RawInstance) (pre : List (List ℕ × ℕ))
    (pa : List (Option ℕ)) (alloc : List Bool) :
    approxMMSandEFXStepRaw p q V pre (pa, alloc) =
      let remA := (List.range V.length).filter fun i => !(alloc.getD i false)
      match remA with
      | [] => (pa, alloc)
      | i0 :: _ =>
        let allocA := (List.range V.length).filter fun i => alloc.getD i false
        let pre0 := pre.getD i0 ([], 0)
        let bs := reductionPartitionFromC 3 V.length (V.getD i0 []) pre0.1 pre0.2
          (pa.map Option.isNone) remA.length
        let bs' := bs.map fun B => shrinkBundle V pre remA B
        match bs'.find? fun B => (findMostEnviousRaw p q V pa allocA B).isSome with
        | some B =>
          match findMostEnviousRaw p q V pa allocA B with
          | none => (pa, alloc)
          | some (aStar, Z) => (reassignCase1Raw pa aStar Z, alloc)
        | none =>
          assignMatchingRaw pa alloc remA bs'
            (findThresholdMatchingRaw (buildThresholdBits V pre remA bs') remA.length) := rfl

theorem fuelPseudo_eq (V : RawInstance) :
    fuelPseudo V = V.length + (V.map List.sum).sum := rfl

theorem fuelPoly_eq (q : ℕ) (V : RawInstance) :
    fuelPoly q V = V.length + V.length * (1 + q * (Nat.log 2 ((V.map List.sum).sum + 1) + 1)) := rfl

/-- Main loop invariant of executable Algorithm 2 with EFX threshold `p / q`. -/
structure Alg2Inv (p q n m : ℕ) (V : RawInstance) (pre : List (List ℕ × ℕ))
    (st : List (Option ℕ) × List Bool) : Prop where
  valid : IsValidPartialAlloc n m st.1
  allocLen : st.2.length = n
  ownConsistent : ∀ g < m, ∀ i, st.1.getD g none = some i → st.2.getD i false = true
  unallocPos : ∀ j < n, st.2.getD j false = false → 0 < (pre.getD j ([], 0)).2
  allocMMS : ∀ i < n, st.2.getD i false = true →
    2 * (pre.getD i ([], 0)).2 ≤ 3 * rawAllocVal (V.getD i []) st.1 i
  unallocBound : ∀ j < n, st.2.getD j false = false → ∀ i < n, st.2.getD i false = true →
    3 * rawAllocVal (V.getD j []) st.1 i < 2 * (pre.getD j ([], 0)).2
  allocEFX : ∀ a < n, st.2.getD a false = true → ∀ b < n, st.2.getD b false = true →
    ∀ g < m, st.1.getD g none = some b →
      p * rawBundleVal (V.getD a [])
        (((List.range m).filter fun x => st.1.getD x none == some b).erase g) ≤
      q * rawAllocVal (V.getD a []) st.1 a

-- ============================================================================
-- Helper lemmas on raw bundles, `shrinkBundle`, and `buildThresholdBits`
-- ============================================================================

private theorem rawBundleVal_le_of_nodup_subset (row : List ℕ) {a b : List ℕ}
    (ha : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) :
    rawBundleVal row a ≤ rawBundleVal row b := by
  have hgen : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
      rawBundleVal row l₁ ≤ rawBundleVal row l₂ := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x l₁ ih =>
      intro l₂ hnd hsub
      obtain ⟨hx_not, hl₁_nd⟩ := List.nodup_cons.1 hnd
      have hx_in : x ∈ l₂ := hsub x (List.mem_cons_self ..)
      have hsum_eq : rawBundleVal row l₂ = row.getD x 0 + rawBundleVal row (l₂.erase x) := by
        rw [rawBundleVal_perm row (List.perm_cons_erase hx_in), rawBundleVal_cons]
      have hsub' : ∀ y ∈ l₁, y ∈ l₂.erase x := fun y hy =>
        ((List.mem_erase_of_ne (fun h : y = x => hx_not (h ▸ hy))).2
          (hsub y (List.mem_cons_of_mem _ hy)))
      have ih' := ih (l₂.erase x) hl₁_nd hsub'
      rw [hsum_eq, rawBundleVal_cons]
      omega
  exact hgen a b ha hsub

/-- In a duplicate-free list, an element does not belong to `l.erase a`. -/
theorem nodup_notMem_erase {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hl : l.Nodup) (a : α) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.nodup_cons.1 hl
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simp [hx]
    · simp only [beq_false_of_ne hxa, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, ih hl'⟩

private theorem filter_ne_eq_erase_of_nodup {B : List ℕ} (hB : B.Nodup) (g : ℕ) :
    (B.filter fun x => !(x == g)) = B.erase g := by
  induction B with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.1 hB
    simp only [List.filter_cons, List.erase_cons]
    by_cases hag : a = g
    · subst hag
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hfilt_id : (l.filter fun x => !(x == a)) = l := by
        rw [List.filter_eq_self]
        intro x hx
        simp [beq_false_of_ne (fun h : x = a => ha_not (h ▸ hx))]
      exact hfilt_id
    · simp only [beq_false_of_ne hag, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact congrArg (a :: ·) (ih hl_nd)

private theorem rawBundleVal_filter_isSome_eq_sum {n m : ℕ} (row : List ℕ) (hrow : row.length = m)
    (pa : List (Option ℕ)) (hpa : IsValidPartialAlloc n m pa) (alloc : List Bool)
    (hown : ∀ g < m, ∀ i, pa.getD g none = some i → alloc.getD i false = true) :
    rawBundleVal row ((List.range row.length).filter fun g =>
        !((pa.map Option.isNone).getD g false)) =
      (((List.range n).filter fun i => alloc.getD i false).map fun i =>
        rawAllocVal row pa i).sum := by
  have hgen : ∀ (xs : List ℕ), (∀ g ∈ xs, g < m) →
      rawBundleVal row (xs.filter fun g => !((pa.map Option.isNone).getD g false)) =
      (((List.range n).filter fun i => alloc.getD i false).map fun i =>
        rawBundleVal row (xs.filter fun g => pa.getD g none == some i)).sum := by
    intro xs; induction xs with
    | nil => intro _; simp [rawBundleVal_nil]
    | cons g xs ih =>
      intro hxs
      have hg : g < m := hxs g (List.mem_cons_self ..)
      have hg_pa : g < pa.length := hpa.1.symm ▸ hg
      have hg_map : g < (pa.map Option.isNone).length := by simp [hg_pa]
      have hmask : (pa.map Option.isNone).getD g false = (pa.getD g none).isNone := by
        rw [List.getD_eq_getElem _ _ hg_map, List.getElem_map, List.getD_eq_getElem _ _ hg_pa]
      have hsplit : ∀ ys : List ℕ,
          (ys.map fun i =>
              rawBundleVal row ((g :: xs).filter fun x => pa.getD x none == some i)).sum =
            (ys.map fun i =>
              if pa.getD g none == some i then row.getD g 0 else 0).sum +
            (ys.map fun i =>
              rawBundleVal row (xs.filter fun x => pa.getD x none == some i)).sum := by
        intro ys; induction ys with
        | nil => simp
        | cons i ys iys =>
          simp only [List.map_cons, List.sum_cons]
          rw [iys, List.filter_cons]
          cases (pa.getD g none == some i) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true => simp only [↓reduceIte, rawBundleVal_cons]; omega
      rw [hsplit ((List.range n).filter fun i => alloc.getD i false), List.filter_cons, hmask]
      have hih := ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      cases hpg : pa.getD g none with
      | none =>
        have hzero : (((List.range n).filter fun i => alloc.getD i false).map fun i =>
            if ((none : Option ℕ) == some i) = true then row.getD g 0 else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro y hy
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
          rfl
        rw [hzero, Nat.zero_add, ← hih]
        rfl
      | some a =>
        have ha_lt : a < n := by
          have hmem : some a ∈ pa := by
            rw [List.getD_eq_getElem _ _ hg_pa] at hpg
            exact hpg ▸ List.getElem_mem hg_pa
          exact hpa.2 (some a) hmem a rfl
        have ha_alloc : alloc.getD a false = true := hown g hg a hpg
        have ha_mem : a ∈ (List.range n).filter fun i => alloc.getD i false :=
          List.mem_filter.2 ⟨List.mem_range.2 ha_lt, ha_alloc⟩
        have hnd : ((List.range n).filter fun i => alloc.getD i false).Nodup :=
          List.nodup_range.filter _
        have hsum_one : (((List.range n).filter fun i => alloc.getD i false).map fun i =>
            if (some a == some i) = true then row.getD g 0 else 0).sum = row.getD g 0 := by
          have haux : ∀ (l : List ℕ), l.Nodup → a ∈ l →
              (l.map fun i => if (some a == some i) = true then row.getD g 0 else 0).sum =
                row.getD g 0 := by
            intro l; induction l with
            | nil => intro _ hm; cases hm
            | cons x l ihl =>
              intro hl hm
              obtain ⟨hx_not, hl_nd⟩ := List.nodup_cons.1 hl
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.1 hm with rfl | hml
              · have hz : (l.map fun i =>
                    if (some a == some i) = true then row.getD g 0 else 0).sum = 0 := by
                  rw [List.sum_eq_zero_iff]
                  intro y hy
                  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
                  have hne : (some a == some i) = false :=
                    beq_false_of_ne fun h => hx_not (Option.some.inj h ▸ hi)
                  simp [hne]
                rw [hz]; simp
              · have hne : (some a == some x) = false :=
                  beq_false_of_ne fun h => hx_not (Option.some.inj h ▸ hml)
                rw [ihl hl_nd hml]; simp [hne]
          exact haux _ hnd ha_mem
        rw [hsum_one, ← hih]
        simp only [Option.isNone_some, Bool.not_false, ↓reduceIte, rawBundleVal_cons]
  have h1 := hgen (List.range row.length) fun g hg => hrow ▸ List.mem_range.1 hg
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [rawAllocVal_eq_rawBundleVal_filter row pa (hrow.trans hpa.1.symm) i, hpa.1, hrow]

private theorem shrinkBundle_spec (V : RawInstance) (pre : List (List ℕ × ℕ)) (remA : List ℕ)
    (hremA_pos : ∀ j ∈ remA, 0 < (pre.getD j ([], 0)).2)
    {B : List ℕ} (hBnd : B.Nodup)
    (hinit : ∃ j ∈ remA, 2 * (pre.getD j ([], 0)).2 ≤ 3 * rawBundleVal (V.getD j []) B) :
    let B' := shrinkBundle V pre remA B
    List.Sublist B' B ∧ B'.Nodup ∧
      (∃ j ∈ remA, 2 * (pre.getD j ([], 0)).2 ≤ 3 * rawBundleVal (V.getD j []) B') ∧
      (∀ j ∈ remA, ∀ g ∈ B',
        3 * rawBundleVal (V.getD j []) (B'.erase g) < 2 * (pre.getD j ([], 0)).2) := by
  have hstep : ∀ L : List ℕ, L.Nodup →
      (∃ j ∈ remA, 2 * (pre.getD j ([], 0)).2 ≤ 3 * rawBundleVal (V.getD j []) L) →
      let L' := shrinkBundleStep V pre remA L
      List.Sublist L' L ∧ L'.Nodup ∧
        (∃ j ∈ remA, 2 * (pre.getD j ([], 0)).2 ≤ 3 * rawBundleVal (V.getD j []) L') ∧
        ((L' = L ∧ ∀ j ∈ remA, ∀ g ∈ L,
            3 * rawBundleVal (V.getD j []) (L.erase g) < 2 * (pre.getD j ([], 0)).2) ∨
          L'.length + 1 = L.length) := by
    intro L hLnd hLex
    dsimp only
    unfold shrinkBundleStep
    cases hf : L.find? (fun g => remA.any fun j =>
        decide (2 * (pre.getD j ([], 0)).2 ≤
          3 * rawBundleVal (V.getD j []) (L.filter fun x => !(x == g)))) with
    | none =>
      refine ⟨List.Sublist.refl L, hLnd, hLex, Or.inl ⟨rfl, fun j hj g hg => ?_⟩⟩
      have hnone := List.find?_eq_none.1 hf g hg
      have hfalse : (remA.any fun j => decide (2 * (pre.getD j ([], 0)).2 ≤
          3 * rawBundleVal (V.getD j []) (L.filter fun x => !(x == g)))) = false := by
        cases hb : remA.any _ with
        | false => rfl
        | true => exact absurd hb hnone
      have hall := List.any_eq_false.1 hfalse j hj
      rw [filter_ne_eq_erase_of_nodup hLnd g] at hall
      by_contra hge
      have hle : 2 * (pre.getD j ([], 0)).2 ≤ 3 * rawBundleVal (V.getD j []) (L.erase g) := by
        omega
      exact hall (decide_eq_true hle)
    | some g =>
      dsimp only
      have hg_mem : g ∈ L := List.mem_of_find?_eq_some hf
      have hg_any := List.find?_some hf
      obtain ⟨j, hj, hdec⟩ := List.any_eq_true.1 hg_any
      have hge := of_decide_eq_true hdec
      refine ⟨List.filter_sublist, hLnd.filter _, ⟨j, hj, hge⟩, Or.inr ?_⟩
      rw [filter_ne_eq_erase_of_nodup hLnd g, List.length_erase_of_mem hg_mem]
      have hpos : 0 < L.length := List.length_pos_of_mem hg_mem
      omega
  have hiter : ∀ t : ℕ,
      let L := (shrinkBundleStep V pre remA)^[t] B
      List.Sublist L B ∧ L.Nodup ∧
        (∃ j ∈ remA, 2 * (pre.getD j ([], 0)).2 ≤ 3 * rawBundleVal (V.getD j []) L) ∧
        ((∀ j ∈ remA, ∀ g ∈ L,
            3 * rawBundleVal (V.getD j []) (L.erase g) < 2 * (pre.getD j ([], 0)).2) ∨
          L.length + t ≤ B.length) := by
    intro t; induction t with
    | zero => exact ⟨List.Sublist.refl B, hBnd, hinit, Or.inr (by simp)⟩
    | succ t ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set L := (shrinkBundleStep V pre remA)^[t] B
      obtain ⟨hsub, hnd, hex, hcase⟩ := ih
      obtain ⟨hsub', hnd', hex', hstep_case⟩ := hstep L hnd hex
      refine ⟨hsub'.trans hsub, hnd', hex', ?_⟩
      rcases hstep_case with ⟨heq, hmin⟩ | hlen_dec
      · exact Or.inl (heq.symm ▸ hmin)
      · rcases hcase with hmin | hlen_le
        · exfalso
          have hfix : shrinkBundleStep V pre remA L = L := by
            unfold shrinkBundleStep
            cases hf : L.find? _ with
            | none => rfl
            | some g =>
              exfalso
              have hg_mem := List.mem_of_find?_eq_some hf
              have hg_any := List.find?_some hf
              obtain ⟨j, hj, hdec⟩ := List.any_eq_true.1 hg_any
              have hge := of_decide_eq_true hdec
              rw [filter_ne_eq_erase_of_nodup hnd g] at hge
              have hlt := hmin j hj g hg_mem
              omega
          rw [hfix] at hlen_dec
          omega
        · exact Or.inr (by omega)
  obtain ⟨hsub, hnd, hex, hcase⟩ := hiter B.length
  dsimp only at hsub hnd hex hcase ⊢
  refine ⟨hsub, hnd, hex, ?_⟩
  rcases hcase with hmin | hlen0
  · exact hmin
  · exfalso
    have h0 : ((shrinkBundleStep V pre remA)^[B.length] B).length = 0 := by omega
    have hnil : (shrinkBundleStep V pre remA)^[B.length] B = [] := List.length_eq_zero_iff.1 h0
    obtain ⟨j, hj, hge⟩ := hex
    rw [hnil, rawBundleVal_nil] at hge
    have hpos := hremA_pos j hj
    omega

private theorem buildThresholdBits_adj (V : RawInstance) (pre : List (List ℕ × ℕ)) (remA : List ℕ)
    (bs' : List (List ℕ)) {u v : ℕ} (hu : u < remA.length) (hv : v < remA.length) :
    BipartitePerfectMatching.adj (buildThresholdBits V pre remA bs') remA.length u v =
      decide (2 * (pre.getD (remA.getD v 0) ([], 0)).2 ≤
        3 * rawBundleVal (V.getD (remA.getD v 0) []) (bs'.getD u [])) := by
  unfold BipartitePerfectMatching.adj buildThresholdBits
  set n' := remA.length
  let f : ℕ → ℕ → Bool := fun r c =>
    decide (2 * (pre.getD (remA.getD c 0) ([], 0)).2 ≤
      3 * rawBundleVal (V.getD (remA.getD c 0) []) (bs'.getD r []))
  have hgen : ∀ (k : ℕ) (u' : ℕ), u' < k →
      (((List.range k).map fun r => (List.range n').map fun c => f r c).flatten).getD
        (v + n' * u') false = f u' v := by
    intro k; induction k with
    | zero => intro _ hu'; cases hu'
    | succ k ih =>
      intro u' hu'
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
      have hlen_left : (((List.range k).map fun r =>
          (List.range n').map fun c => f r c).flatten).length = k * n' := by
        have haux : ∀ m : ℕ, (((List.range m).map fun r =>
            (List.range n').map fun c => f r c).flatten).length = m * n' := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
              List.flatten_singleton, List.length_append, ihm, List.length_map, List.length_range]
            ring
        exact haux k
      by_cases huk : u' < k
      · have hidx_lt : v + n' * u' <
            (((List.range k).map fun r => (List.range n').map fun c => f r c).flatten).length := by
          rw [hlen_left]
          have : u' + 1 ≤ k := huk
          have hmul : (u' + 1) * n' ≤ k * n' := Nat.mul_le_mul_right n' this
          have : (u' + 1) * n' = n' + n' * u' := by ring
          omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hidx_lt, ← List.getD_eq_getElem _ _ hidx_lt]
        exact ih u' huk
      · have hueq : u' = k := by omega
        subst hueq
        have hidx_ge :
            (((List.range u').map fun r => (List.range n').map fun c => f r c).flatten).length ≤
              v + n' * u' := by
          rw [hlen_left]; have : u' * n' = n' * u' := Nat.mul_comm ..; omega
        have hidx_lt : v + n' * u' <
            ((((List.range u').map fun r => (List.range n').map fun c => f r c).flatten) ++
              (List.range n').map fun c => f u' c).length := by
          rw [List.length_append, hlen_left, List.length_map, List.length_range]
          have : u' * n' = n' * u' := Nat.mul_comm ..; omega
        rw [List.getD_eq_getElem _ _ hidx_lt, List.getElem_append_right hidx_ge]
        have hsub : v + n' * u' -
            (((List.range u').map fun r => (List.range n').map fun c => f r c).flatten).length =
            v := by
          rw [hlen_left]; have : u' * n' = n' * u' := Nat.mul_comm ..; omega
        simp only [List.getElem_map, List.getElem_range]
        rw [hsub]
  exact hgen n' u hu

-- ============================================================================
-- Precomputation, Initialization, and Single-Step Theorem
-- ============================================================================

/-- Validity and minimum-bin-load bounds of `precomputeMMS k_mms V`. -/
theorem precomputeMMS_props {n m : ℕ} (hn : 0 < n) {k_mms : ℕ} (hk : 0 < k_mms)
    (V : RawInstance) (hV : IsValidInstance n m V) :
    let pre := precomputeMMS k_mms V
    pre.length = n ∧
      ∀ i < n,
        let pr := pre.getD i ([], 0)
        pr.1.length = m ∧ (∀ c ∈ pr.1, c < n) ∧
          (∀ c < n, pr.2 ≤ binLoad c (V.getD i []) pr.1) := by
  refine ⟨by simp [precomputeMMS, hV.1], fun i hi => ?_⟩
  have hiV : i < V.length := hV.1.symm ▸ hi
  have hiP : i < (precomputeMMS k_mms V).length := by simp [precomputeMMS, hiV]
  rw [List.getD_eq_getElem _ _ hiP]
  simp only [precomputeMMS, List.getElem_map, hV.1]
  have hrow_eq : V.getD i [] = V[i]'hiV := List.getD_eq_getElem _ _ hiV
  rw [hrow_eq]
  have hrow_len : (V[i]'hiV).length = m := hV.2 _ (List.getElem_mem hiV)
  have hspec := ptasMMSPartition_spec k_mms hk (n, V[i]'hiV)
  rcases hspec.1 with ⟨h0, _⟩ | ⟨_, hlen, hbd⟩
  · omega
  exact ⟨hlen.trans hrow_len, hbd, fun c hc => minBinLoad_le hn (V[i]'hiV) _ hc⟩

/-- The initial state `initAlg2State V pre` satisfies `Alg2Inv`. -/
theorem initAlg2State_inv {n m : ℕ} (p q : ℕ) (V : RawInstance)
    (hV : IsValidInstance n m V) (pre : List (List ℕ × ℕ)) (hn : 0 < n) :
    Alg2Inv p q n m V pre (initAlg2State V pre) := by
  have hhead_len : (V.headD []).length = m := by
    cases hVe : V with
    | nil => rw [hVe] at hV; have := hV.1; simp at this; omega
    | cons r rs => exact hV.2 r (hVe ▸ List.mem_cons_self ..)
  have hget_pa : ∀ g, ((initAlg2State V pre).1).getD g none = none := by
    intro g
    by_cases hg : g < (List.replicate (V.headD []).length (none : Option ℕ)).length
    · rw [initAlg2State, List.getD_eq_getElem _ _ hg, List.getElem_replicate]
    · rw [initAlg2State, List.getD_eq_default _ _ (Nat.le_of_not_lt hg)]
  have hval0 : ∀ (row : List ℕ) (i : ℕ), rawAllocVal row (initAlg2State V pre).1 i = 0 :=
    fun row i => rawAllocVal_replicate_none row (V.headD []).length i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by dsimp only [initAlg2State]; rw [List.length_replicate, hhead_len],
    fun o ho i heq => ?_⟩
    simp only [initAlg2State] at ho
    rw [(List.mem_replicate.1 ho).2] at heq
    cases heq
  · simp [initAlg2State, hV.1]
  · intro g _ i hget
    rw [hget_pa g] at hget
    cases hget
  · intro j hj hfalse
    have hj_len : j < ((initAlg2State V pre).2).length := by simp [initAlg2State, hV.1, hj]
    rw [List.getD_eq_getElem _ _ hj_len] at hfalse
    simp only [initAlg2State, List.getElem_map, List.getElem_range] at hfalse
    have hne : (pre.getD j ([], 0)).2 ≠ 0 := by
      intro h0; rw [h0] at hfalse; exact Bool.noConfusion hfalse
    omega
  · intro i hi htrue
    have hi_len : i < ((initAlg2State V pre).2).length := by simp [initAlg2State, hV.1, hi]
    rw [List.getD_eq_getElem _ _ hi_len] at htrue
    simp only [initAlg2State, List.getElem_map, List.getElem_range, beq_iff_eq] at htrue
    rw [htrue, hval0]
  · intro j hj hfalse i _ _
    have hj_len : j < ((initAlg2State V pre).2).length := by simp [initAlg2State, hV.1, hj]
    rw [List.getD_eq_getElem _ _ hj_len] at hfalse
    simp only [initAlg2State, List.getElem_map, List.getElem_range] at hfalse
    have hne : (pre.getD j ([], 0)).2 ≠ 0 := by
      intro h0; rw [h0] at hfalse; exact Bool.noConfusion hfalse
    rw [hval0]
    omega
  · intro _ _ _ _ _ _ g _ hget
    rw [hget_pa g] at hget
    cases hget

/-- **Single-step correctness and progress of `approxMMSandEFXStepRaw`**:
whenever `p ≤ q` and `st` satisfies `Alg2Inv`, either all agents are already allocated
(`allocCountRaw st.2 = n` and `st' = st`), or `st'` preserves `Alg2Inv` and makes strict progress:
* Case 1: `st'.2 = st.2`, one agent `aStar < n` strictly increases its value
  (`q * old < p * new`), and all other agents keep their exact bundle value; or
* Case 2: `allocCountRaw st.2 < allocCountRaw st'.2` and every agent's bundle value is
  non-decreasing (`old ≤ new`). -/
theorem approxMMSandEFXStepRaw_spec {p q n m : ℕ} (hpq : p ≤ q)
    (V : RawInstance) (hV : IsValidInstance n m V)
    (pre : List (List ℕ × ℕ))
    (hpre : ∀ i < n, let pr := pre.getD i ([], 0)
      pr.1.length = m ∧ (∀ c ∈ pr.1, c < n) ∧ (∀ c < n, pr.2 ≤ binLoad c (V.getD i []) pr.1))
    (st : List (Option ℕ) × List Bool) (hinv : Alg2Inv p q n m V pre st) :
    let st' := approxMMSandEFXStepRaw p q V pre st
    Alg2Inv p q n m V pre st' ∧
      ((allocCountRaw st.2 = n ∧ st' = st) ∨
        (st'.2 = st.2 ∧
          ∃ aStar < n,
            q * rawAllocVal (V.getD aStar []) st.1 aStar <
              p * rawAllocVal (V.getD aStar []) st'.1 aStar ∧
            ∀ i < n, i ≠ aStar →
              rawAllocVal (V.getD i []) st'.1 i = rawAllocVal (V.getD i []) st.1 i) ∨
        (allocCountRaw st.2 < allocCountRaw st'.2 ∧
          ∀ i < n, rawAllocVal (V.getD i []) st.1 i ≤ rawAllocVal (V.getD i []) st'.1 i)) := by
  rcases st with ⟨pa, alloc⟩
  dsimp only
  unfold approxMMSandEFXStepRaw
  dsimp only
  set remA := (List.range V.length).filter fun i => !(alloc.getD i false)
  set allocA := (List.range V.length).filter fun i => alloc.getD i false
  have hrow_len : ∀ i < n, (V.getD i []).length = m := by
    intro i hi
    have hiV : i < V.length := hV.1.symm ▸ hi
    rw [List.getD_eq_getElem _ _ hiV]
    exact hV.2 _ (List.getElem_mem hiV)
  have hpart_len : allocA.length + remA.length = n := by
    have hgen : ∀ l : List ℕ,
        (l.filter fun i => alloc.getD i false).length +
          (l.filter fun i => !(alloc.getD i false)).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.filter_cons, List.length_cons]
        cases alloc.getD x false with
        | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
    simpa [allocA, remA, hV.1] using hgen (List.range V.length)
  have halloc_cnt : allocCountRaw alloc = allocA.length := by
    have hgen : ∀ (k : ℕ) (hk : k ≤ alloc.length),
        ((alloc.take k).filter id).length =
          ((List.range k).filter fun i => alloc.getD i false).length := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by omega), List.filter_append, List.length_append,
          List.range_succ, List.filter_append, List.length_append, ih (by omega),
          List.filter_cons, List.filter_nil, List.filter_cons, List.filter_nil,
          List.getD_eq_getElem _ _ (by omega : k < alloc.length)]
        cases alloc[k]'(by omega) <;> simp
    have h1 := hgen alloc.length le_rfl
    rw [List.take_length, hinv.allocLen, ← hV.1] at h1
    exact h1
  cases hrem : remA with
  | nil =>
    have hrem0 : remA.length = 0 := by rw [hrem]; rfl
    refine ⟨hinv, Or.inl ⟨by omega, rfl⟩⟩
  | cons i0 remTail =>
    dsimp only
    rw [← hrem]
    have hrem_pos : 0 < remA.length := by rw [hrem]; simp
    have hrem_le : remA.length ≤ n := by omega
    have hrem_nd : remA.Nodup := List.nodup_range.filter _
    have hrem_mem : ∀ j, j ∈ remA ↔ j < n ∧ alloc.getD j false = false := by
      intro j
      simp only [remA, List.mem_filter, List.mem_range, Bool.not_eq_true', hV.1]
    have hallocA_mem : ∀ a, a ∈ allocA ↔ a < n ∧ alloc.getD a false = true := by
      intro a
      simp only [allocA, List.mem_filter, List.mem_range, hV.1]
    have hi0_mem : i0 ∈ remA := hrem ▸ List.mem_cons_self ..
    obtain ⟨hi0_lt, hi0_unalloc⟩ := (hrem_mem i0).1 hi0_mem
    have hremA_pos : ∀ j ∈ remA, 0 < (pre.getD j ([], 0)).2 := fun j hj =>
      hinv.unallocPos j ((hrem_mem j).1 hj).1 ((hrem_mem j).1 hj).2
    -- Apply `reductionPartitionFromC_two_thirds` for agent `i0`.
    set remMask := pa.map Option.isNone
    set pre0 := pre.getD i0 ([], 0)
    obtain ⟨hC0_len, hC0_bd, hhatM0⟩ := hpre i0 hi0_lt
    have hrow0_len : (V.getD i0 []).length = m := hrow_len i0 hi0_lt
    have hrem_bound : 3 * rawBundleVal (V.getD i0 []) ((List.range (V.getD i0 []).length).filter
        fun g => !(remMask.getD g false)) < 2 * (n - remA.length) * pre0.2 ∨
      rawBundleVal (V.getD i0 []) ((List.range (V.getD i0 []).length).filter
        fun g => !(remMask.getD g false)) = 0 ∨ pre0.2 = 0 := by
      rw [rawBundleVal_filter_isSome_eq_sum (V.getD i0 []) hrow0_len pa hinv.valid alloc
        hinv.ownConsistent]
      have hsub_eq : n - remA.length = allocA.length := by omega
      rw [hsub_eq, ← hV.1]
      change 3 * (allocA.map fun i => rawAllocVal (V.getD i0 []) pa i).sum <
          2 * allocA.length * pre0.2 ∨
        (allocA.map fun i => rawAllocVal (V.getD i0 []) pa i).sum = 0 ∨ pre0.2 = 0
      by_cases hemp : allocA = []
      · right; left; rw [hemp]; rfl
      · left
        have hsum_lt : ∀ l : List ℕ, l ≠ [] →
            (∀ a ∈ l, 3 * rawAllocVal (V.getD i0 []) pa a < 2 * pre0.2) →
            3 * (l.map fun a => rawAllocVal (V.getD i0 []) pa a).sum <
              2 * l.length * pre0.2 := by
          intro l; induction l with
          | nil => intro hne _; exact absurd rfl hne
          | cons a l ih =>
            intro _ hlt
            have ha := hlt a (List.mem_cons_self ..)
            cases l with
            | nil => simpa using ha
            | cons b l =>
              have ih' := ih (List.cons_ne_nil b l) fun x hx =>
                hlt x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
              have : 2 * (l.length + 1 + 1) * pre0.2 =
                  2 * pre0.2 + 2 * (l.length + 1) * pre0.2 := by ring
              omega
        exact hsum_lt allocA hemp fun a ha =>
          hinv.unallocBound i0 hi0_lt hi0_unalloc a
            ((hallocA_mem a).1 ha).1 ((hallocA_mem a).1 ha).2
    have hred := reductionPartitionFromC_two_thirds hrem_pos hrem_le (V.getD i0 []) pre0.1
      (hC0_len.trans hrow0_len.symm) hC0_bd pre0.2 hhatM0 remMask hrem_bound
    set bs := reductionPartitionFromC 3 V.length (V.getD i0 []) pre0.1 pre0.2 remMask remA.length
    have hbs_eq : bs =
      reductionPartitionFromC 3 n (V.getD i0 []) pre0.1 pre0.2 remMask remA.length := by
      simp [bs, hV.1]
    rw [← hbs_eq] at hred
    obtain ⟨hbs_len, hbs_nd_mem, hbs_disj, _, hbs_val⟩ := hred
    set bs' := bs.map fun B => shrinkBundle V pre remA B
    have hbs'_len : bs'.length = remA.length := by simp [bs', hbs_len]
    have hbs'_sub : ∀ (u : ℕ) (hu : u < bs'.length),
        List.Sublist (bs'[u]'hu) (bs[u]'(by simpa [bs'] using hu)) := by
      intro u hu
      have hu' : u < bs.length := by simpa [bs'] using hu
      have hspec := shrinkBundle_spec V pre remA hremA_pos
        (hbs_nd_mem _ (List.getElem_mem hu')).1 ⟨i0, hi0_mem, hbs_val _ (List.getElem_mem hu')⟩
      simpa [bs'] using hspec.1
    have hbs'_props : ∀ B ∈ bs',
        B.Nodup ∧ (∀ g ∈ B, g < m ∧ pa.getD g none = none) ∧
        (∃ j ∈ remA, 2 * (pre.getD j ([], 0)).2 ≤ 3 * rawBundleVal (V.getD j []) B) ∧
        (∀ j ∈ remA, ∀ g ∈ B,
          3 * rawBundleVal (V.getD j []) (B.erase g) < 2 * (pre.getD j ([], 0)).2) := by
      intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
      obtain ⟨hBnd, hBmem⟩ := hbs_nd_mem B hB
      have hspec := shrinkBundle_spec V pre remA hremA_pos hBnd ⟨i0, hi0_mem, hbs_val B hB⟩
      refine ⟨hspec.2.1, fun g hg => ?_, hspec.2.2.1, hspec.2.2.2⟩
      obtain ⟨hg_lt, hg_rem⟩ := hBmem g (hspec.1.subset hg)
      have hg_m : g < m := hrow0_len ▸ hg_lt
      have hg_pa : g < pa.length := hinv.valid.1.symm ▸ hg_m
      have hg_map : g < remMask.length := by simp [remMask, hg_pa]
      rw [List.getD_eq_getElem _ _ hg_map] at hg_rem
      simp only [remMask, List.getElem_map] at hg_rem
      refine ⟨hg_m, ?_⟩
      rw [List.getD_eq_getElem _ _ hg_pa]
      cases hget : pa[g]'hg_pa with
      | none => rfl
      | some _ => rw [hget] at hg_rem; simp at hg_rem
    have hbs'_disj : ∀ (u : ℕ) (hu : u < bs'.length) (v : ℕ) (hv : v < bs'.length),
        u ≠ v → ∀ g, g ∈ bs'[u]'hu → g ∉ bs'[v]'hv := by
      intro u hu v hv huv g hgu hgv
      have hu' : u < bs.length := by simpa [bs'] using hu
      have hv' : v < bs.length := by simpa [bs'] using hv
      exact hbs_disj u hu' v hv' huv g ((hbs'_sub u hu).subset hgu) ((hbs'_sub v hv).subset hgv)
    -- Case split on whether any `B ∈ bs'` has a most envious allocated agent.
    cases hfindB : bs'.find? (fun B => (findMostEnviousRaw p q V pa allocA B).isSome) with
    | some B =>
      dsimp only
      have hB_mem : B ∈ bs' := List.mem_of_find?_eq_some hfindB
      have hB_some : (findMostEnviousRaw p q V pa allocA B).isSome = true := by
        have h := List.find?_some hfindB; exact h
      obtain ⟨hBnd, hB_unass, _, hB_min⟩ := hbs'_props B hB_mem
      have hme := findMostEnviousRaw_spec p q V pa allocA hBnd
      cases hres : findMostEnviousRaw p q V pa allocA B with
      | none => rw [hres] at hB_some; exact Bool.noConfusion hB_some
      | some pair =>
        rcases pair with ⟨aStar, Z⟩
        rw [hres] at hme
        dsimp only at hme ⊢
        obtain ⟨haStar_in, hZnd, hZsub, _, hZlt, haStar_imp, hZ_noenvy⟩ := hme
        obtain ⟨haStar_lt, haStar_alloc⟩ := (hallocA_mem aStar).1 haStar_in
        set pa' := reassignCase1Raw pa aStar Z
        have hpa'_len : pa'.length = m := by simp [pa', reassignCase1Raw, hinv.valid.1]
        have hZ_unass : ∀ g ∈ Z, g < m ∧ pa.getD g none = none := fun g hg =>
          hB_unass g (hZsub g hg)
        have hpa'_get : ∀ g < m, pa'.getD g none =
            if Z.any (fun x => x == g) then some aStar
            else if pa.getD g none == some aStar then none
            else pa.getD g none := by
          intro g hg
          have hg' : g < pa'.length := hpa'_len.symm ▸ hg
          rw [List.getD_eq_getElem _ _ hg']
          simp only [pa', reassignCase1Raw, List.getElem_map, List.getElem_range]
        have hpa'_valid : IsValidPartialAlloc n m pa' := by
          refine ⟨hpa'_len, fun o ho a heq => ?_⟩
          subst heq
          obtain ⟨g, hg, hget⟩ := List.getElem_of_mem ho
          have hgm : g < m := hpa'_len ▸ hg
          rw [← List.getD_eq_getElem _ _ hg, hpa'_get g hgm] at hget
          split_ifs at hget with h1 h2
          · injection hget with h; subst h; exact haStar_lt
          · have hg_pa : g < pa.length := hinv.valid.1.symm ▸ hgm
            rw [List.getD_eq_getElem _ _ hg_pa] at hget
            exact hinv.valid.2 (some a) (hget ▸ List.getElem_mem hg_pa) a rfl
        have hpa'_aStar_iff : ∀ g, g ∈ Z ↔ g < m ∧ pa'.getD g none = some aStar := by
          intro g
          constructor
          · intro hgZ
            have hgm := (hZ_unass g hgZ).1
            refine ⟨hgm, ?_⟩
            rw [hpa'_get g hgm]
            have hany : (Z.any fun x => x == g) = true := List.any_eq_true.2 ⟨g, hgZ, by simp⟩
            simp only [hany, ↓reduceIte]
          · rintro ⟨hgm, hget⟩
            rw [hpa'_get g hgm] at hget
            cases hany : Z.any fun x => x == g with
            | true =>
              obtain ⟨x, hxZ, hxeq⟩ := List.any_eq_true.1 hany
              exact beq_iff_eq.1 hxeq ▸ hxZ
            | false =>
              simp only [hany, Bool.false_eq_true, ↓reduceIte] at hget
              cases hold : pa.getD g none == some aStar with
              | true =>
                simp only [hold, ↓reduceIte] at hget; cases hget
              | false =>
                simp only [hold, Bool.false_eq_true, ↓reduceIte] at hget
                rw [hget, beq_self_eq_true] at hold; exact Bool.noConfusion hold
        have hpa'_other_iff : ∀ b, b ≠ aStar → ∀ g < m,
            pa'.getD g none = some b ↔ pa.getD g none = some b := by
          intro b hba g hgm
          rw [hpa'_get g hgm]
          cases hany : Z.any fun x => x == g with
          | true =>
            obtain ⟨x, hxZ, hxeq⟩ := List.any_eq_true.1 hany
            have hgnone := (hZ_unass g (beq_iff_eq.1 hxeq ▸ hxZ)).2
            simp only [↓reduceIte, hgnone]
            constructor
            · intro h; exact absurd (Option.some.inj h).symm hba
            · intro h; cases h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hold : pa.getD g none == some aStar with
            | true =>
              have heq := beq_iff_eq.1 hold
              simp only [↓reduceIte, heq]
              constructor
              · intro h; cases h
              · intro h; exact absurd (Option.some.inj h).symm hba
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
        have hval_aStar : ∀ i < n, rawAllocVal (V.getD i []) pa' aStar =
            rawBundleVal (V.getD i []) Z := fun i hi =>
          rawAllocVal_eq_rawBundleVal_of_bundle (V.getD i []) (hrow_len i hi) pa' hpa'_len
            aStar Z hZnd hpa'_aStar_iff
        have hval_other : ∀ i < n, ∀ b, b ≠ aStar →
            rawAllocVal (V.getD i []) pa' b = rawAllocVal (V.getD i []) pa b := by
          intro i hi b hba
          rw [rawAllocVal_eq_rawBundleVal_filter (V.getD i []) pa'
              ((hrow_len i hi).trans hpa'_len.symm) b,
            rawAllocVal_eq_rawBundleVal_filter (V.getD i []) pa
              ((hrow_len i hi).trans hinv.valid.1.symm) b, hpa'_len, hinv.valid.1]
          congr 1
          apply List.filter_congr
          intro g hg
          have hgm := List.mem_range.1 hg
          by_cases h : pa.getD g none = some b
          · rw [h, (hpa'_other_iff b hba g hgm).2 h]
          · have h' : pa'.getD g none ≠ some b := fun heq => h ((hpa'_other_iff b hba g hgm).1 heq)
            rw [beq_false_of_ne h, beq_false_of_ne h']
        have hZ_lt_rem : ∀ j ∈ remA,
            3 * rawBundleVal (V.getD j []) Z < 2 * (pre.getD j ([], 0)).2 := by
          intro j hj
          have hex_out : ∃ g ∈ B, g ∉ Z := by
            by_contra hall
            push Not at hall
            have hle : B.length ≤ Z.length := by
              have hcard := Finset.card_le_card (s := B.toFinset) (t := Z.toFinset) fun x hx =>
                List.mem_toFinset.2 (hall x (List.mem_toFinset.1 hx))
              rw [List.toFinset_card_of_nodup hBnd, List.toFinset_card_of_nodup hZnd] at hcard
              exact hcard
            omega
          obtain ⟨g, hgB, hgZ⟩ := hex_out
          have hle := rawBundleVal_le_of_nodup_subset (V.getD j []) hZnd fun x hx =>
            (List.mem_erase_of_ne (fun h : x = g => hgZ (h ▸ hx))).2 (hZsub x hx)
          have hmin := hB_min j hj g hgB
          omega
        have haStar_val_inc : rawAllocVal (V.getD aStar []) pa aStar <
            rawAllocVal (V.getD aStar []) pa' aStar := by
          rw [hval_aStar aStar haStar_lt]
          have hmul : q * rawAllocVal (V.getD aStar []) pa aStar <
              q * rawBundleVal (V.getD aStar []) Z :=
            lt_of_lt_of_le haStar_imp (Nat.mul_le_mul_right _ hpq)
          by_contra hge
          have hle : rawBundleVal (V.getD aStar []) Z ≤ rawAllocVal (V.getD aStar []) pa aStar := by
            omega
          have := Nat.mul_le_mul_left q hle
          omega
        refine ⟨⟨hpa'_valid, hinv.allocLen, ?_, hinv.unallocPos, ?_, ?_, ?_⟩,
          Or.inr (Or.inl ⟨rfl, aStar, haStar_lt, ?_, fun i hi hne => hval_other i hi i hne⟩)⟩
        · intro g hgm i hget
          by_cases hia : i = aStar
          · exact hia ▸ haStar_alloc
          · exact hinv.ownConsistent g hgm i ((hpa'_other_iff i hia g hgm).1 hget)
        · intro i hi hia
          by_cases h : i = aStar
          · subst h
            have hold := hinv.allocMMS i hi haStar_alloc
            dsimp only [pa'] at hold haStar_val_inc ⊢
            omega
          · rw [hval_other i hi i h]
            exact hinv.allocMMS i hi hia
        · intro j hj hju i hi hia
          by_cases h : i = aStar
          · subst h
            rw [hval_aStar j hj]
            exact hZ_lt_rem j ((hrem_mem j).2 ⟨hj, hju⟩)
          · rw [hval_other j hj i h]
            exact hinv.unallocBound j hj hju i hi hia
        · intro a ha haa b hb hba g hgm hgb
          have ha_mono : rawAllocVal (V.getD a []) pa a ≤ rawAllocVal (V.getD a []) pa' a := by
            by_cases h : a = aStar
            · subst h; omega
            · rw [hval_other a ha a h]
          by_cases hba_eq : b = aStar
          · subst hba_eq
            have hgZ : g ∈ Z := (hpa'_aStar_iff g).2 ⟨hgm, hgb⟩
            have hperm_er :
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g).Perm
                  (Z.erase g) := by
              rw [List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).erase g) (hZnd.erase g)]
              intro x
              by_cases hxg : x = g
              · subst hxg
                simp [nodup_notMem_erase (List.nodup_range.filter _),
                  nodup_notMem_erase hZnd]
              · rw [List.mem_erase_of_ne hxg, List.mem_erase_of_ne hxg, hpa'_aStar_iff x]
                simp only [List.mem_filter, List.mem_range, beq_iff_eq]
            have hval_er : rawBundleVal (V.getD a [])
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g) =
                rawBundleVal (V.getD a []) (Z.erase g) :=
              rawBundleVal_perm _ hperm_er
            rw [hval_er]
            have hno := hZ_noenvy a ((hallocA_mem a).2 ⟨ha, haa⟩) g hgZ
            have hq := Nat.mul_le_mul_left q ha_mono
            dsimp only [pa'] at hq ⊢
            omega
          · have hfilt_eq : ((List.range m).filter fun x => pa'.getD x none == some b) =
                ((List.range m).filter fun x => pa.getD x none == some b) := by
              apply List.filter_congr
              intro x hx
              have hxm := List.mem_range.1 hx
              by_cases h : pa.getD x none = some b
              · rw [h, (hpa'_other_iff b hba_eq x hxm).2 h]
              · have h' : pa'.getD x none ≠ some b :=
                  fun heq => h ((hpa'_other_iff b hba_eq x hxm).1 heq)
                rw [beq_false_of_ne h, beq_false_of_ne h']
            rw [hfilt_eq]
            have hold := hinv.allocEFX a ha haa b hb hba g hgm
              ((hpa'_other_iff b hba_eq g hgm).1 hgb)
            have hq := Nat.mul_le_mul_left q ha_mono
            dsimp only [pa'] at hold hq ⊢
            omega
        · rw [hval_aStar aStar haStar_lt]; exact haStar_imp
    | none =>
      -- Case 2: No allocated agent `(p/q)`-strongly envies any `B ∈ bs'`.
      dsimp only
      have hno_envy_all : ∀ B ∈ bs', ∀ a ∈ allocA, ∀ g ∈ B,
          p * rawBundleVal (V.getD a []) (B.erase g) ≤ q * rawAllocVal (V.getD a []) pa a := by
        intro B hB
        have hnone := List.find?_eq_none.1 hfindB B hB
        have hisNone : findMostEnviousRaw p q V pa allocA B = none := by
          cases hres : findMostEnviousRaw p q V pa allocA B with
          | none => rfl
          | some _ => rw [hres] at hnone; exact absurd rfl hnone
        have hspec := findMostEnviousRaw_spec p q V pa allocA (hbs'_props B hB).1
        rw [hisNone] at hspec
        exact hspec
      set w := buildThresholdBits V pre remA bs'
      have hcover : ∀ u < remA.length, ∃ v < remA.length,
          BipartitePerfectMatching.adj w remA.length u v = true := by
        intro u hu
        have hu' : u < bs'.length := hbs'_len.symm ▸ hu
        obtain ⟨j, hj_mem, hj_val⟩ := (hbs'_props _ (List.getElem_mem hu')).2.2.1
        obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hj_mem
        refine ⟨v, hv, ?_⟩
        rw [buildThresholdBits_adj V pre remA bs' hu hv,
          List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hu']
        exact decide_eq_true hj_val
      have hM_spec := findThresholdMatchingRaw_spec w hrem_pos hcover
      set M' := findThresholdMatchingRaw w remA.length
      obtain ⟨hM_ne, hM_edge, hM_inj1, hM_inj2, hM_closed⟩ := hM_spec
      set pa' := (assignMatchingRaw pa alloc remA bs' M').1
      set alloc' := (assignMatchingRaw pa alloc remA bs' M').2
      have hpa'_len : pa'.length = m := by simp [pa', assignMatchingRaw, hinv.valid.1]
      have halloc'_len : alloc'.length = n := by simp [alloc', assignMatchingRaw, hinv.allocLen]
      have hpa'_get : ∀ g < m, pa'.getD g none =
          match M'.find? fun e => (bs'.getD e.1 []).any fun x => x == g with
          | none => pa.getD g none
          | some e => some (remA.getD e.2 0) := by
        intro g hg
        have hg' : g < pa'.length := hpa'_len.symm ▸ hg
        rw [List.getD_eq_getElem _ _ hg']
        simp only [pa', assignMatchingRaw, List.getElem_map, List.getElem_range]
      have halloc'_get : ∀ i < n, alloc'.getD i false =
          (alloc.getD i false || M'.any fun e => remA.getD e.2 0 == i) := by
        intro i hi
        have hi' : i < alloc'.length := halloc'_len.symm ▸ hi
        rw [List.getD_eq_getElem _ _ hi']
        simp only [alloc', assignMatchingRaw, List.getElem_map, List.getElem_range]
      have hremA_inj : ∀ (v₁ : ℕ) (hv₁ : v₁ < remA.length) (v₂ : ℕ) (hv₂ : v₂ < remA.length),
          remA[v₁]'hv₁ = remA[v₂]'hv₂ → v₁ = v₂ := fun v₁ hv₁ v₂ hv₂ heq =>
        congrArg Fin.val (List.nodup_iff_injective_getElem.1 hrem_nd (a₁ := ⟨v₁, hv₁⟩)
          (a₂ := ⟨v₂, hv₂⟩) heq)
      have hpa'_valid : IsValidPartialAlloc n m pa' := by
        refine ⟨hpa'_len, fun o ho a heq => ?_⟩
        subst heq
        obtain ⟨g, hg, hget⟩ := List.getElem_of_mem ho
        have hgm : g < m := hpa'_len ▸ hg
        rw [← List.getD_eq_getElem _ _ hg, hpa'_get g hgm] at hget
        cases hf : M'.find? (fun e => (bs'.getD e.1 []).any fun x => x == g) with
        | none =>
          rw [hf] at hget
          have hg_pa : g < pa.length := hinv.valid.1.symm ▸ hgm
          rw [List.getD_eq_getElem _ _ hg_pa] at hget
          exact hinv.valid.2 (some a) (hget ▸ List.getElem_mem hg_pa) a rfl
        | some e =>
          rw [hf] at hget
          injection hget with h
          have he2 := (hM_edge e (List.mem_of_find?_eq_some hf)).2.1
          rw [List.getD_eq_getElem _ _ he2] at h
          subst h
          exact ((hrem_mem _).1 (List.getElem_mem he2)).1
      have hmatched_iff : ∀ e ∈ M', ∀ g,
          g ∈ bs'.getD e.1 [] ↔ g < m ∧ pa'.getD g none = some (remA.getD e.2 0) := by
        intro e he g
        obtain ⟨he1, he2, _⟩ := hM_edge e he
        have he1' : e.1 < bs'.length := hbs'_len.symm ▸ he1
        rw [List.getD_eq_getElem _ _ he1', List.getD_eq_getElem _ _ he2]
        constructor
        · intro hgB
          have hgm := (hbs'_props _ (List.getElem_mem he1')).2.1 g hgB |>.1
          refine ⟨hgm, ?_⟩
          rw [hpa'_get g hgm]
          cases hf : M'.find? (fun e' => (bs'.getD e'.1 []).any fun x => x == g) with
          | none =>
            exfalso
            have hany : ((bs'.getD e.1 []).any fun x => x == g) = true := by
              rw [List.getD_eq_getElem _ _ he1', List.any_eq_true]
              exact ⟨g, hgB, by simp⟩
            exact List.find?_eq_none.1 hf e he hany
          | some e' =>
            dsimp only
            have he'M := List.mem_of_find?_eq_some hf
            have he'1 := (hM_edge e' he'M).1
            have he'1' : e'.1 < bs'.length := hbs'_len.symm ▸ he'1
            have he'2 := (hM_edge e' he'M).2.1
            have hany := List.find?_some hf
            rw [List.getD_eq_getElem _ _ he'1'] at hany
            obtain ⟨x, hxB', hxeq⟩ := List.any_eq_true.1 hany
            have hgB' : g ∈ bs'[e'.1]'he'1' := beq_iff_eq.1 hxeq ▸ hxB'
            have he1_eq : e'.1 = e.1 := by
              by_contra hne
              exact hbs'_disj e'.1 he'1' e.1 he1' hne g hgB' hgB
            have he2_eq : e'.2 = e.2 := hM_inj1 e' he'M e he he1_eq
            rw [List.getD_eq_getElem _ _ he'2]
            simp [he2_eq]
        · rintro ⟨hgm, hget⟩
          rw [hpa'_get g hgm] at hget
          cases hf : M'.find? (fun e' => (bs'.getD e'.1 []).any fun x => x == g) with
          | none =>
            rw [hf] at hget
            have hrem_false := ((hrem_mem _).1 (List.getElem_mem he2)).2
            have htrue := hinv.ownConsistent g hgm _ hget
            rw [hrem_false] at htrue
            exact Bool.noConfusion htrue
          | some e' =>
            rw [hf] at hget
            injection hget with ha_eq
            have he'M := List.mem_of_find?_eq_some hf
            have he'1 := (hM_edge e' he'M).1
            have he'1' : e'.1 < bs'.length := hbs'_len.symm ▸ he'1
            have he'2 := (hM_edge e' he'M).2.1
            rw [List.getD_eq_getElem _ _ he'2] at ha_eq
            have he2_eq : e'.2 = e.2 := hremA_inj e'.2 he'2 e.2 he2 ha_eq
            have he1_eq : e'.1 = e.1 := hM_inj2 e' he'M e he he2_eq
            have hany := List.find?_some hf
            rw [List.getD_eq_getElem _ _ he'1'] at hany
            obtain ⟨x, hxB', hxeq⟩ := List.any_eq_true.1 hany
            have hgB' : g ∈ bs'[e'.1]'he'1' := beq_iff_eq.1 hxeq ▸ hxB'
            simpa [he1_eq] using hgB'
      have hold_iff : ∀ a < n, alloc.getD a false = true → ∀ g < m,
          pa'.getD g none = some a ↔ pa.getD g none = some a := by
        intro a ha haa g hgm
        rw [hpa'_get g hgm]
        cases hf : M'.find? (fun e => (bs'.getD e.1 []).any fun x => x == g) with
        | none => rfl
        | some e =>
          dsimp only
          have heM := List.mem_of_find?_eq_some hf
          have he1 := (hM_edge e heM).1
          have he1' : e.1 < bs'.length := hbs'_len.symm ▸ he1
          have he2 := (hM_edge e heM).2.1
          have hany := List.find?_some hf
          rw [List.getD_eq_getElem _ _ he1'] at hany
          obtain ⟨x, hxB, hxeq⟩ := List.any_eq_true.1 hany
          have hg_unass := (hbs'_props _ (List.getElem_mem he1')).2.1 g
            (beq_iff_eq.1 hxeq ▸ hxB) |>.2
          have hne_a : remA.getD e.2 0 ≠ a := by
            intro h
            rw [List.getD_eq_getElem _ _ he2] at h
            have hfalse := ((hrem_mem _).1 (List.getElem_mem he2)).2
            rw [h, haa] at hfalse
            exact Bool.noConfusion hfalse
          rw [hg_unass]
          constructor
          · intro h; exact absurd (Option.some.inj h) hne_a
          · intro h; cases h
      have hval_old : ∀ i < n, ∀ a < n, alloc.getD a false = true →
          rawAllocVal (V.getD i []) pa' a = rawAllocVal (V.getD i []) pa a := by
        intro i hi a ha haa
        rw [rawAllocVal_eq_rawBundleVal_filter (V.getD i []) pa'
            ((hrow_len i hi).trans hpa'_len.symm) a,
          rawAllocVal_eq_rawBundleVal_filter (V.getD i []) pa
            ((hrow_len i hi).trans hinv.valid.1.symm) a, hpa'_len, hinv.valid.1]
        congr 1
        apply List.filter_congr
        intro g hg
        have hgm := List.mem_range.1 hg
        by_cases h : pa.getD g none = some a
        · rw [h, (hold_iff a ha haa g hgm).2 h]
        · have h' : pa'.getD g none ≠ some a := fun heq => h ((hold_iff a ha haa g hgm).1 heq)
          rw [beq_false_of_ne h, beq_false_of_ne h']
      have hval_matched : ∀ i < n, ∀ e ∈ M',
          rawAllocVal (V.getD i []) pa' (remA.getD e.2 0) =
            rawBundleVal (V.getD i []) (bs'.getD e.1 []) := by
        intro i hi e he
        have he1 := (hM_edge e he).1
        have he1' : e.1 < bs'.length := hbs'_len.symm ▸ he1
        have hnd : (bs'.getD e.1 []).Nodup := by
          rw [List.getD_eq_getElem _ _ he1']
          exact (hbs'_props _ (List.getElem_mem he1')).1
        exact rawAllocVal_eq_rawBundleVal_of_bundle (V.getD i []) (hrow_len i hi) pa' hpa'_len
          (remA.getD e.2 0) (bs'.getD e.1 []) hnd (hmatched_iff e he)
      have hnewly_matched : ∀ i < n, alloc'.getD i false = true → alloc.getD i false = false →
          ∃ e ∈ M', remA.getD e.2 0 = i := by
        intro i hi h1 h0
        rw [halloc'_get i hi, h0, Bool.false_or, List.any_eq_true] at h1
        obtain ⟨e, heM, heq⟩ := h1
        exact ⟨e, heM, beq_iff_eq.1 heq⟩
      have halloc_cnt_inc : allocCountRaw alloc < allocCountRaw alloc' := by
        have hgen : ∀ (k : ℕ) (hk : k ≤ n),
            ((alloc.take k).filter id).length +
              (if ∃ e ∈ M', remA.getD e.2 0 < k then 1 else 0) ≤
              ((alloc'.take k).filter id).length := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hk_a : k < alloc.length := by rw [hinv.allocLen]; omega
            have hk_a' : k < alloc'.length := by rw [halloc'_len]; omega
            rw [List.take_succ_eq_append_getElem hk_a, List.take_succ_eq_append_getElem hk_a',
              List.filter_append, List.filter_append, List.length_append, List.length_append]
            have ih' := ih (by omega)
            have hget' : alloc'[k]'hk_a' =
                (alloc[k]'hk_a || M'.any fun e => remA.getD e.2 0 == k) := by
              have := halloc'_get k (by omega)
              rw [List.getD_eq_getElem _ _ hk_a', List.getD_eq_getElem _ _ hk_a] at this
              exact this
            by_cases hex_k : ∃ e ∈ M', remA.getD e.2 0 = k
            · obtain ⟨e, heM, heq⟩ := hex_k
              have hany : (M'.any fun e => remA.getD e.2 0 == k) = true :=
                List.any_eq_true.2 ⟨e, heM, beq_iff_eq.2 heq⟩
              have hk_false : alloc[k]'hk_a = false := by
                have he2 := (hM_edge e heM).2.1
                rw [List.getD_eq_getElem _ _ he2] at heq
                have hrem_f := ((hrem_mem _).1 (List.getElem_mem he2)).2
                rw [heq, List.getD_eq_getElem _ _ hk_a] at hrem_f
                exact hrem_f
              have hget'_true : alloc'[k]'hk_a' = true := by rw [hget', hany, Bool.or_true]
              simp only [List.filter_cons, List.filter_nil, id, hk_false, hget'_true,
                Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
              split_ifs at ih' ⊢ <;> omega
            · have hiff : (∃ e ∈ M', remA.getD e.2 0 < k + 1) ↔
                  (∃ e ∈ M', remA.getD e.2 0 < k) := by
                constructor
                · rintro ⟨e, heM, hlt⟩
                  refine ⟨e, heM, ?_⟩
                  have hne : remA.getD e.2 0 ≠ k := fun h => hex_k ⟨e, heM, h⟩
                  omega
                · rintro ⟨e, heM, hlt⟩; exact ⟨e, heM, by omega⟩
              simp only [hiff]
              cases hak : alloc[k]'hk_a with
              | false =>
                simp only [List.filter_cons, List.filter_nil, id, Bool.false_eq_true, ↓reduceIte,
                  List.length_nil]
                omega
              | true =>
                have hget'_true : alloc'[k]'hk_a' = true := by rw [hget', hak, Bool.true_or]
                simp only [List.filter_cons, List.filter_nil, id, hget'_true, ↓reduceIte,
                  List.length_cons, List.length_nil]
                omega
        have h1 := hgen n le_rfl
        have hex_any : ∃ e ∈ M', remA.getD e.2 0 < n := by
          obtain ⟨e, heM⟩ := List.exists_mem_of_ne_nil M' hM_ne
          have he2 := (hM_edge e heM).2.1
          refine ⟨e, heM, ?_⟩
          rw [List.getD_eq_getElem _ _ he2]
          exact ((hrem_mem _).1 (List.getElem_mem he2)).1
        simp only [hex_any, ↓reduceIte] at h1
        unfold allocCountRaw
        have hlen_a : alloc.length = n := hinv.allocLen
        rw [← hlen_a, List.take_length] at h1
        have hlen_eq : alloc'.length = alloc.length := by rw [halloc'_len, hlen_a]
        rw [← hlen_eq, List.take_length] at h1
        omega
      refine ⟨⟨hpa'_valid, halloc'_len, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr ⟨halloc_cnt_inc, ?_⟩)⟩
      · intro g hgm i hget
        rw [hpa'_get g hgm] at hget
        cases hf : M'.find? (fun e => (bs'.getD e.1 []).any fun x => x == g) with
        | none =>
          rw [hf] at hget
          have hi_lt : i < n := by
            have hg_pa : g < pa.length := hinv.valid.1.symm ▸ hgm
            rw [List.getD_eq_getElem _ _ hg_pa] at hget
            exact hinv.valid.2 (some i) (hget ▸ List.getElem_mem hg_pa) i rfl
          rw [halloc'_get i hi_lt, hinv.ownConsistent g hgm i hget, Bool.true_or]
        | some e =>
          rw [hf] at hget
          injection hget with hi_eq
          have heM := List.mem_of_find?_eq_some hf
          have he2 := (hM_edge e heM).2.1
          have hi_lt : i < n := by
            rw [← hi_eq, List.getD_eq_getElem _ _ he2]
            exact ((hrem_mem _).1 (List.getElem_mem he2)).1
          rw [halloc'_get i hi_lt]
          have hany : (M'.any fun e' => remA.getD e'.2 0 == i) = true :=
            List.any_eq_true.2 ⟨e, heM, beq_iff_eq.2 hi_eq⟩
          rw [hany, Bool.or_true]
      · intro j hj hfalse
        rw [halloc'_get j hj, Bool.or_eq_false_iff] at hfalse
        exact hinv.unallocPos j hj hfalse.1
      · intro i hi hia'
        cases hia : alloc.getD i false with
        | true =>
          rw [hval_old i hi i hi hia]
          exact hinv.allocMMS i hi hia
        | false =>
          obtain ⟨e, heM, heq⟩ := hnewly_matched i hi hia' hia
          have hvm := hval_matched i hi e heM
          rw [heq] at hvm
          rw [hvm]
          obtain ⟨he1, he2, hadj⟩ := hM_edge e heM
          rw [buildThresholdBits_adj V pre remA bs' he1 he2, heq] at hadj
          exact of_decide_eq_true hadj
      · intro j hj hju' i hi hia'
        rw [halloc'_get j hj, Bool.or_eq_false_iff] at hju'
        have hj_mem : j ∈ remA := (hrem_mem j).2 ⟨hj, hju'.1⟩
        obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hj_mem
        cases hia : alloc.getD i false with
        | true =>
          rw [hval_old _ hj i hi hia]
          exact hinv.unallocBound _ hj hju'.1 i hi hia
        | false =>
          obtain ⟨e, heM, heq⟩ := hnewly_matched i hi hia' hia
          rw [← heq, hval_matched _ hj e heM]
          obtain ⟨he1, _, _⟩ := hM_edge e heM
          by_contra hge
          have hle : 2 * (pre.getD (remA[v]'hv) ([], 0)).2 ≤
              3 * rawBundleVal (V.getD (remA[v]'hv) []) (bs'.getD e.1 []) := by omega
          have hadj : BipartitePerfectMatching.adj w remA.length e.1 v = true := by
            rw [buildThresholdBits_adj V pre remA bs' he1 hv, List.getD_eq_getElem _ _ hv]
            exact decide_eq_true hle
          obtain ⟨u', hu'M⟩ := hM_closed e heM v hv hadj
          have htrue : (M'.any fun e' => remA.getD e'.2 0 == remA[v]'hv) = true :=
            List.any_eq_true.2 ⟨(u', v), hu'M, by rw [List.getD_eq_getElem _ _ hv]; simp⟩
          rw [htrue] at hju'
          exact Bool.noConfusion hju'.2
      · intro a ha haa' b hb hba' g hgm hgb'
        cases haa : alloc.getD a false with
        | true =>
          rw [hval_old a ha a ha haa]
          cases hba : alloc.getD b false with
          | true =>
            have hfilt_eq : ((List.range m).filter fun x => pa'.getD x none == some b) =
                ((List.range m).filter fun x => pa.getD x none == some b) := by
              apply List.filter_congr
              intro x hx
              have hxm := List.mem_range.1 hx
              by_cases h : pa.getD x none = some b
              · rw [h, (hold_iff b hb hba x hxm).2 h]
              · have h' : pa'.getD x none ≠ some b :=
                  fun heq => h ((hold_iff b hb hba x hxm).1 heq)
                rw [beq_false_of_ne h, beq_false_of_ne h']
            rw [hfilt_eq]
            exact hinv.allocEFX a ha haa b hb hba g hgm ((hold_iff b hb hba g hgm).1 hgb')
          | false =>
            obtain ⟨e, heM, heq⟩ := hnewly_matched b hb hba' hba
            have he1 := (hM_edge e heM).1
            have he1' : e.1 < bs'.length := hbs'_len.symm ▸ he1
            have hBnd : (bs'.getD e.1 []).Nodup := by
              rw [List.getD_eq_getElem _ _ he1']
              exact (hbs'_props _ (List.getElem_mem he1')).1
            have hgB : g ∈ bs'.getD e.1 [] := (hmatched_iff e heM g).2 ⟨hgm, heq.symm ▸ hgb'⟩
            have hperm_er :
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g).Perm
                  ((bs'.getD e.1 []).erase g) := by
              rw [List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).erase g) (hBnd.erase g)]
              intro x
              by_cases hxg : x = g
              · subst hxg
                simp only [nodup_notMem_erase (List.nodup_range.filter _),
                  nodup_notMem_erase hBnd]
              · rw [List.mem_erase_of_ne hxg, List.mem_erase_of_ne hxg, hmatched_iff e heM x, heq]
                simp only [List.mem_filter, List.mem_range, beq_iff_eq]
            have hval_er : rawBundleVal (V.getD a [])
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g) =
                rawBundleVal (V.getD a []) ((bs'.getD e.1 []).erase g) :=
              rawBundleVal_perm _ hperm_er
            rw [hval_er]
            have hB_in : bs'.getD e.1 [] ∈ bs' := by
              rw [List.getD_eq_getElem _ _ he1']; exact List.getElem_mem he1'
            exact hno_envy_all _ hB_in a ((hallocA_mem a).2 ⟨ha, haa⟩) g hgB
        | false =>
          obtain ⟨ea, heaM, heaq⟩ := hnewly_matched a ha haa' haa
          have ha_mms : 2 * (pre.getD a ([], 0)).2 ≤ 3 * rawAllocVal (V.getD a []) pa' a := by
            have hvm := hval_matched a ha ea heaM
            rw [heaq] at hvm
            rw [hvm]
            obtain ⟨he1, he2, hadj⟩ := hM_edge ea heaM
            rw [buildThresholdBits_adj V pre remA bs' he1 he2, heaq] at hadj
            exact of_decide_eq_true hadj
          cases hba : alloc.getD b false with
          | true =>
            have hbound_old := hinv.unallocBound a ha haa b hb hba
            dsimp only at hbound_old
            have hsub_er : rawBundleVal (V.getD a [])
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g) ≤
                rawAllocVal (V.getD a []) pa b := by
              have hfilt_eq : ((List.range m).filter fun x => pa'.getD x none == some b) =
                  ((List.range m).filter fun x => pa.getD x none == some b) := by
                apply List.filter_congr
                intro x hx
                have hxm := List.mem_range.1 hx
                by_cases h : pa.getD x none = some b
                · rw [h, (hold_iff b hb hba x hxm).2 h]
                · have h' : pa'.getD x none ≠ some b :=
                    fun heq => h ((hold_iff b hb hba x hxm).1 heq)
                  rw [beq_false_of_ne h, beq_false_of_ne h']
              rw [hfilt_eq, rawAllocVal_eq_rawBundleVal_filter (V.getD a []) pa
                ((hrow_len a ha).trans hinv.valid.1.symm) b, hinv.valid.1]
              exact rawBundleVal_mono_sublist (V.getD a []) (List.erase_sublist ..)
            have hle_a : rawBundleVal (V.getD a [])
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g) ≤
                rawAllocVal (V.getD a []) pa' a := by omega
            exact (Nat.mul_le_mul_right _ hpq).trans (Nat.mul_le_mul_left q hle_a)
          | false =>
            obtain ⟨eb, hebM, hebq⟩ := hnewly_matched b hb hba' hba
            have he1 := (hM_edge eb hebM).1
            have he1' : eb.1 < bs'.length := hbs'_len.symm ▸ he1
            have hBnd : (bs'.getD eb.1 []).Nodup := by
              rw [List.getD_eq_getElem _ _ he1']
              exact (hbs'_props _ (List.getElem_mem he1')).1
            have hgB : g ∈ bs'.getD eb.1 [] := (hmatched_iff eb hebM g).2 ⟨hgm, hebq.symm ▸ hgb'⟩
            have hperm_er :
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g).Perm
                  ((bs'.getD eb.1 []).erase g) := by
              rw [List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).erase g) (hBnd.erase g)]
              intro x
              by_cases hxg : x = g
              · subst hxg
                simp only [nodup_notMem_erase (List.nodup_range.filter _),
                  nodup_notMem_erase hBnd]
              · rw [List.mem_erase_of_ne hxg, List.mem_erase_of_ne hxg, hmatched_iff eb hebM x,
                hebq]
                simp only [List.mem_filter, List.mem_range, beq_iff_eq]
            have hval_er : rawBundleVal (V.getD a [])
                (((List.range m).filter fun x => pa'.getD x none == some b).erase g) =
                rawBundleVal (V.getD a []) ((bs'.getD eb.1 []).erase g) :=
              rawBundleVal_perm _ hperm_er
            rw [hval_er]
            have hB_in : bs'.getD eb.1 [] ∈ bs' := by
              rw [List.getD_eq_getElem _ _ he1']; exact List.getElem_mem he1'
            have hlt_a := (hbs'_props _ hB_in).2.2.2 a ((hrem_mem a).2 ⟨ha, haa⟩) g hgB
            have hle_a : rawBundleVal (V.getD a []) ((bs'.getD eb.1 []).erase g) ≤
                rawAllocVal (V.getD a []) pa' a := by omega
            exact (Nat.mul_le_mul_right _ hpq).trans (Nat.mul_le_mul_left q hle_a)
      · intro i hi
        cases hia : alloc.getD i false with
        | true => rw [hval_old i hi i hi hia]
        | false =>
          have hzero : rawAllocVal (V.getD i []) pa i = 0 := by
            rw [rawAllocVal_eq_rawBundleVal_filter (V.getD i []) pa
              ((hrow_len i hi).trans hinv.valid.1.symm) i]
            have hnil : ((List.range pa.length).filter fun g => pa.getD g none == some i) = [] := by
              rw [List.filter_eq_nil_iff]
              intro g hg heq
              have hgm : g < m := hinv.valid.1 ▸ List.mem_range.1 hg
              have htrue := hinv.ownConsistent g hgm i (beq_iff_eq.1 heq)
              rw [hia] at htrue
              exact Bool.noConfusion htrue
            rw [hnil]; rfl
          rw [hzero]
          exact Nat.zero_le _

end ExecutableAlg2Defs

end Papers.arxiv_2409_01963
