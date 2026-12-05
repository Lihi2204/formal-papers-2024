module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVDFPTPhase2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Unified `O*(2^k)` Iterative-Compression State Machine for `UCVD` (`arXiv:2404.10023`, §2.2)

This module defines the bitmask subset partitioner `ucvdMaskSplit` and the unified
`(n + 1) * 2^(k + 1)`-step state machine `ucvdFPTStep` / `ucvdFPTDecider` combining Phase 1
(Iterative Compression for CVD) and Phase 2 (Disjoint UCVD), and proves
`ucvdFPTDecider x = true ↔ x ∈ UCVD`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity

/-! ### Bitmask Partitioning and Unified `O*(2^k)` State Machine -/

/-- Partition `X` into `(X_in, X_out)` according to the low `X.length` bits of `mask`. -/
@[expose] def ucvdMaskSplit (X : List ℕ) (mask : ℕ) : List ℕ × List ℕ :=
  let idxs := List.range X.length
  ((idxs.filter fun i => mask.testBit i).map fun i => X.getD i 0,
   (idxs.filter fun i => !mask.testBit i).map fun i => X.getD i 0)

theorem ucvdMaskSplit_props {X : List ℕ} (hnd : X.Nodup) (mask : ℕ) :
    let (X_in, X_out) := ucvdMaskSplit X mask
    X_in.Nodup ∧ X_out.Nodup ∧
    (∀ v, v ∈ X_in → v ∈ X) ∧ (∀ v, v ∈ X_out → v ∈ X) ∧
    (∀ v, v ∈ X_in → v ∉ X_out) ∧
    (∀ v, v ∈ X → v ∈ X_in ∨ v ∈ X_out) ∧
    X_in.length + X_out.length = X.length := by
  dsimp only [ucvdMaskSplit]
  have hsub_in : ∀ v ∈ ((List.range X.length).filter fun i => mask.testBit i).map
      (fun i => X.getD i 0), v ∈ X := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hilt := List.mem_range.mp (List.mem_filter.mp hi).1
    rw [getD_eq_getElem_of_lt _ _ hilt]
    exact List.getElem_mem hilt
  have hsub_out : ∀ v ∈ ((List.range X.length).filter fun i => !mask.testBit i).map
      (fun i => X.getD i 0), v ∈ X := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hilt := List.mem_range.mp (List.mem_filter.mp hi).1
    rw [getD_eq_getElem_of_lt _ _ hilt]
    exact List.getElem_mem hilt
  have hnd_map : ∀ p : ℕ → Bool,
      (((List.range X.length).filter p).map fun i => X.getD i 0).Nodup := by
    intro p
    refine List.Nodup.map_on (fun i hi j hj heq => ?_) ((List.nodup_range).filter p)
    have hilt := List.mem_range.mp (List.mem_filter.mp hi).1
    have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [getD_eq_getElem_of_lt _ _ hilt, getD_eq_getElem_of_lt _ _ hjlt] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  refine ⟨hnd_map _, hnd_map _, hsub_in, hsub_out, ?_, ?_, ?_⟩
  · intro v hv1 hv2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv1
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hv2
    have hilt := List.mem_range.mp (List.mem_filter.mp hi).1
    have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [getD_eq_getElem_of_lt _ _ hilt, getD_eq_getElem_of_lt _ _ hjlt] at heq
    have hij : j = i := (List.Nodup.getElem_inj_iff hnd).mp heq
    subst hij
    have h1 := (List.mem_filter.mp hi).2
    have h2 := (List.mem_filter.mp hj).2
    simp [h1] at h2
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    cases hb : mask.testBit i
    · right
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [hb]⟩,
        getD_eq_getElem_of_lt _ _ hi⟩
    · left
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hb⟩,
        getD_eq_getElem_of_lt _ _ hi⟩
  · simp only [List.length_map]
    have hlen : ∀ (l : List ℕ) (p : ℕ → Bool),
        (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
      intro l p
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons]
        cases p a <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
    simpa [List.length_range] using hlen (List.range X.length) (fun i => mask.testBit i)

theorem exists_mask_of_subset {X : List ℕ} (P : ℕ → Prop) :
    ∃ mask < 2 ^ X.length,
      (∀ v, v ∈ (ucvdMaskSplit X mask).1 ↔ v ∈ X ∧ P v) ∧
      (∀ v, v ∈ (ucvdMaskSplit X mask).2 ↔ v ∈ X ∧ ¬ P v) := by
  classical
  let S : Finset ℕ := (Finset.range X.length).filter fun i => P (X.getD i 0)
  let mask : ℕ := ∑ i ∈ S, 2 ^ i
  have htest_add_disj : ∀ m a b : ℕ,
      (∀ k, a.testBit k = true → b.testBit k = false) →
      (a + b).testBit m = (a.testBit m || b.testBit m) := by
    intro m
    induction m with
    | zero =>
      intro a b hdisj
      have h0 := hdisj 0
      simp only [Nat.testBit_zero] at h0 ⊢
      have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all [Nat.add_mod]
    | succ m ih =>
      intro a b hdisj
      have h0 := hdisj 0
      simp only [Nat.testBit_zero] at h0
      have hno_carry : (a + b) / 2 = a / 2 + b / 2 := by
        have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · omega
        · omega
        · omega
        · simp [ha, hb] at h0
      rw [Nat.testBit_succ, hno_carry, Nat.testBit_succ, Nat.testBit_succ]
      refine ih (a / 2) (b / 2) fun k hk => ?_
      have := hdisj (k + 1)
      rw [Nat.testBit_succ, Nat.testBit_succ] at this
      exact this hk
  have hbit : ∀ i, mask.testBit i = decide (i ∈ S) := by
    intro i
    have hgen : ∀ T : Finset ℕ, ∀ j, (∑ t ∈ T, 2 ^ t).testBit j = decide (j ∈ T) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro j; simp
      | @insert a T ha ih =>
        intro j
        rw [Finset.sum_insert ha]
        have hdisj : ∀ k, (2 ^ a).testBit k = true → (∑ t ∈ T, 2 ^ t).testBit k = false := by
          intro k hk
          rw [Nat.testBit_two_pow] at hk
          have hka : a = k := of_decide_eq_true hk
          subst hka
          rw [ih, decide_eq_false_iff_not]
          exact ha
        rw [htest_add_disj j (2 ^ a) (∑ t ∈ T, 2 ^ t) hdisj, Nat.testBit_two_pow, ih]
        by_cases hja : j = a
        · subst hja; simp
        · simp [hja, Ne.symm hja]
    exact hgen S i
  have hlt : mask < 2 ^ X.length := by
    have hsub : S ⊆ Finset.range X.length := Finset.filter_subset _ _
    calc mask = ∑ i ∈ S, 2 ^ i := rfl
      _ ≤ ∑ i ∈ Finset.range X.length, 2 ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ < 2 ^ X.length := by
        have hgeom : ∀ n, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have := hgeom X.length; omega
  refine ⟨mask, hlt, fun v => ?_, fun v => ?_⟩
  · dsimp only [ucvdMaskSplit]
    simp only [List.mem_map, List.mem_filter, List.mem_range, hbit, decide_eq_true_eq,
      S, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, _, hPi⟩, rfl⟩
      rw [getD_eq_getElem_of_lt _ _ hi] at hPi ⊢
      exact ⟨List.getElem_mem hi, hPi⟩
    · rintro ⟨hvX, hPv⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvX
      refine ⟨i, ⟨hi, hi, ?_⟩, getD_eq_getElem_of_lt _ _ hi⟩
      rwa [getD_eq_getElem_of_lt _ _ hi]
  · dsimp only [ucvdMaskSplit]
    simp only [List.mem_map, List.mem_filter, List.mem_range, hbit, Bool.not_eq_true',
      decide_eq_false_iff_not, S, Finset.mem_filter, Finset.mem_range, not_and]
    constructor
    · rintro ⟨i, ⟨hi, hnot⟩, rfl⟩
      rw [getD_eq_getElem_of_lt _ _ hi] at hnot ⊢
      exact ⟨List.getElem_mem hi, hnot hi⟩
    · rintro ⟨hvX, hnot⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvX
      refine ⟨i, ⟨hi, fun _ => ?_⟩, getD_eq_getElem_of_lt _ _ hi⟩
      rwa [getD_eq_getElem_of_lt _ _ hi]

/-! ### Unified `O*(2^k)` State Machine for UCVD -/

/-- State of the unified `O*(2^k)` UCVD state machine:
`((G₀, k), (phase, (i, mask)), ((curX, bestX), ans))`. -/
abbrev UCVDFPTState :=
  ((Graph × ℕ) × (Bool × (ℕ × ℕ))) × ((Option (List ℕ) × Option (List ℕ)) × Bool)

/-- Initial state for canonical `G₀` and budget `k`. -/
@[expose] def ucvdFPTInit (G₀ : Graph) (k : ℕ) : UCVDFPTState :=
  (((G₀, k), (false, (0, 0))), ((some [], none), false))

/-- One step of the unified UCVD FPT state machine (Phase 1: iterative compression via Hungarian;
Phase 2: disjoint UCVD via bipartite perfect matching). -/
@[expose] def ucvdFPTStep (st : UCVDFPTState) : UCVDFPTState :=
  let G₀ := st.1.1.1
  let k := st.1.1.2
  let phase := st.1.2.1
  let i := st.1.2.2.1
  let mask := st.1.2.2.2
  let curX := st.2.1.1
  let bestX := st.2.1.2
  let ans := st.2.2
  let n := G₀.vertices.length
  let lim := 2 ^ (k + 1)
  if !phase then
    if i < n then
      let bestX' :=
        match bestX with
        | some b => some b
        | none =>
          match curX with
          | none => none
          | some X =>
            let X' := i :: X
            if mask < 2 ^ X'.length then
              let sp := ucvdMaskSplit X' mask
              let X_in := sp.1
              let X_out := sp.2
              if X_in.length ≤ k then
                let Vrem := (List.range (i + 1)).filter fun v => !X_in.contains v
                let Grem := inducedSubgraphList G₀ Vrem
                if isClusterBool (inducedSubgraphList Grem X_out) then
                  let Y := disjointCVDOpt Grem X_out
                  let cand := X_in ++ Y
                  if cand.length ≤ k then some cand else none
                else none
              else none
            else none
      if mask + 1 < lim then
        (((G₀, k), (false, (i, mask + 1))), ((curX, bestX'), ans))
      else if i + 1 < n then
        (((G₀, k), (false, (i + 1, 0))), ((bestX', none), ans))
      else
        (((G₀, k), (true, (n, 0))), ((bestX', none), ans))
    else
      (((G₀, k), (true, (n, 0))), ((curX, none), ans))
  else
    let ans' :=
      if ans then true
      else
        match curX with
        | none => false
        | some X =>
          if mask < 2 ^ X.length then
            let sp := ucvdMaskSplit X mask
            let X_in := sp.1
            let X_out := sp.2
            if X_in.length ≤ k then
              let Vrem := G₀.vertices.filter fun v => !X_in.contains v
              let Grem := inducedSubgraphList G₀ Vrem
              disjointUCVDCheck Grem X_out (k - X_in.length)
            else false
          else false
    if mask + 1 < lim then
      (((G₀, k), (true, (n, mask + 1))), ((curX, none), ans'))
    else
      (((G₀, k), (true, (n, mask))), ((curX, none), ans'))

/-- Total iteration count for the unified UCVD FPT loop (`(n + 1) * 2^(k + 1)` when `k < n`). -/
@[expose] def ucvdFPTSteps (x : Graph × ℕ) : ℕ :=
  let G₀ := normalizeGraph x.1
  if G₀.vertices.length ≤ x.2 then 0
  else (G₀.vertices.length + 1) * 2 ^ (x.2 + 1)

/-- Executable `O*(2^k)` decider for `UCVD`. -/
@[expose] def ucvdFPTDecider (x : Graph × ℕ) : Bool :=
  let G₀ := normalizeGraph x.1
  if G₀.vertices.length ≤ x.2 then true
  else (ucvdFPTStep^[((G₀.vertices.length + 1) * 2 ^ (x.2 + 1))] (ucvdFPTInit G₀ x.2)).2.2

theorem ucvdMaskSplit_def (X : List ℕ) (mask : ℕ) :
    ucvdMaskSplit X mask =
      (let idxs := List.range X.length
       ((idxs.filter fun i => mask.testBit i).map fun i => X.getD i 0,
        (idxs.filter fun i => !mask.testBit i).map fun i => X.getD i 0)) := rfl

theorem ucvdFPTStep_def (st : UCVDFPTState) :
    ucvdFPTStep st =
      (let G₀ := st.1.1.1
       let k := st.1.1.2
       let phase := st.1.2.1
       let i := st.1.2.2.1
       let mask := st.1.2.2.2
       let curX := st.2.1.1
       let bestX := st.2.1.2
       let ans := st.2.2
       let n := G₀.vertices.length
       let lim := 2 ^ (k + 1)
       if !phase then
         if i < n then
           let bestX' :=
             match bestX with
             | some b => some b
             | none =>
               match curX with
               | none => none
               | some X =>
                 let X' := i :: X
                 if mask < 2 ^ X'.length then
                   let sp := ucvdMaskSplit X' mask
                   let X_in := sp.1
                   let X_out := sp.2
                   if X_in.length ≤ k then
                     let Vrem := (List.range (i + 1)).filter fun v => !X_in.contains v
                     let Grem := inducedSubgraphList G₀ Vrem
                     if isClusterBool (inducedSubgraphList Grem X_out) then
                       let Y := disjointCVDOpt Grem X_out
                       let cand := X_in ++ Y
                       if cand.length ≤ k then some cand else none
                     else none
                   else none
                 else none
           if mask + 1 < lim then
             (((G₀, k), (false, (i, mask + 1))), ((curX, bestX'), ans))
           else if i + 1 < n then
             (((G₀, k), (false, (i + 1, 0))), ((bestX', none), ans))
           else
             (((G₀, k), (true, (n, 0))), ((bestX', none), ans))
         else
           (((G₀, k), (true, (n, 0))), ((curX, none), ans))
       else
         let ans' :=
           if ans then true
           else
             match curX with
             | none => false
             | some X =>
               if mask < 2 ^ X.length then
                 let sp := ucvdMaskSplit X mask
                 let X_in := sp.1
                 let X_out := sp.2
                 if X_in.length ≤ k then
                   let Vrem := G₀.vertices.filter fun v => !X_in.contains v
                   let Grem := inducedSubgraphList G₀ Vrem
                   disjointUCVDCheck Grem X_out (k - X_in.length)
                 else false
               else false
         if mask + 1 < lim then
           (((G₀, k), (true, (n, mask + 1))), ((curX, none), ans'))
         else
           (((G₀, k), (true, (n, mask))), ((curX, none), ans'))) := rfl

theorem ucvdFPTSteps_def (x : Graph × ℕ) :
    ucvdFPTSteps x =
      (let G₀ := normalizeGraph x.1
       if G₀.vertices.length ≤ x.2 then 0
       else (G₀.vertices.length + 1) * 2 ^ (x.2 + 1)) := rfl

theorem ucvdFPTDecider_def (x : Graph × ℕ) :
    ucvdFPTDecider x =
      (let G₀ := normalizeGraph x.1
       if G₀.vertices.length ≤ x.2 then true
       else (ucvdFPTStep^[((G₀.vertices.length + 1) * 2 ^ (x.2 + 1))]
         (ucvdFPTInit G₀ x.2)).2.2) := rfl

/-- A valid CVD set of size `≤ k` on the prefix graph `G₀[0..i)`. -/
def IsValidPrefixCVD (G₀ : Graph) (i k : ℕ) (X : List ℕ) : Prop :=
  X.Nodup ∧ (∀ v ∈ X, v ∈ List.range i) ∧ X.length ≤ k ∧
    IsClusterGraph (inducedSubgraphList G₀ ((List.range i).filter fun v => !X.contains v)).induced

/-- Existence of a CVD set of size `≤ k` on the prefix graph `G₀[0..i)`. -/
def HasPrefixCVD (G₀ : Graph) (i k : ℕ) : Prop :=
  ∃ S : Finset {v // v ∈ (inducedSubgraphList G₀ (List.range i)).vertices},
    S.card ≤ k ∧ IsClusterGraph ((inducedSubgraphList G₀ (List.range i)).induced.induce {v | v ∉ S})

theorem isValidPrefixCVD_iff_hasPrefixCVD_witness {G₀ : Graph} {i k : ℕ} {X : List ℕ}
    (hX : IsValidPrefixCVD G₀ i k X) : HasPrefixCVD G₀ i k := by
  let Gi := inducedSubgraphList G₀ (List.range i)
  let S : Finset {v // v ∈ Gi.vertices} := Finset.univ.filter fun v => v.1 ∈ X
  have hScard : S.card = X.length := by
    have hinj : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have heq : S.image Subtype.val = X.toFinset := by
      ext v
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨⟨v, hX.2.1 v hv⟩, hv, rfl⟩⟩
    rw [← hinj, heq, List.toFinset_card_of_nodup hX.1]
  have hXle := hX.2.2.1
  refine ⟨S, by omega, ?_⟩
  rw [isClusterGraph_iff_adj_trans]
  intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
  have hu' : u.1 ∈ (List.range i).filter fun x => !X.contains x := by
    refine List.mem_filter.mpr ⟨u.2, ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro h; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hv' : v.1 ∈ (List.range i).filter fun x => !X.contains x := by
    refine List.mem_filter.mpr ⟨v.2, ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hw' : w.1 ∈ (List.range i).filter fun x => !X.contains x := by
    refine List.mem_filter.mpr ⟨w.2, ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro h; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have huvG : G₀.toSimpleGraph.Adj u.1 v.1 :=
    (inducedSubgraphList_adj_iff G₀ (List.range i) u.2 v.2).mp huv
  have hvwG : G₀.toSimpleGraph.Adj v.1 w.1 :=
    (inducedSubgraphList_adj_iff G₀ (List.range i) v.2 w.2).mp hvw
  have huwG : G₀.toSimpleGraph.Adj u.1 w.1 :=
    (inducedSubgraphList_adj_iff G₀ _ hu' hw').mp
      (isClusterGraph_iff_adj_trans.mp hX.2.2.2 ⟨u.1, hu'⟩ ⟨v.1, hv'⟩ ⟨w.1, hw'⟩
        (fun h => huw (Subtype.ext (Subtype.ext (Subtype.mk.inj h))))
        ((inducedSubgraphList_adj_iff G₀ _ hu' hv').mpr huvG)
        ((inducedSubgraphList_adj_iff G₀ _ hv' hw').mpr hvwG))
  exact (inducedSubgraphList_adj_iff G₀ (List.range i) u.2 w.2).mpr huwG

/-- One full prefix block (`2^(k + 1)` steps) of Phase 1 advances `i` to `i + 1` while preserving
the exact Iterative Compression invariant. -/
theorem ucvdFPTStep_phase1_block {G₀ : Graph} {k i : ℕ} (hi : i < G₀.vertices.length)
    (curX : Option (List ℕ))
    (hcur : match curX with
      | some X => IsValidPrefixCVD G₀ i k X
      | none => ¬ HasPrefixCVD G₀ i k) :
    let lim := 2 ^ (k + 1)
    let st₀ : UCVDFPTState := (((G₀, k), (false, (i, 0))), ((curX, none), false))
    let st₁ := ucvdFPTStep^[lim] st₀
    st₁.1.1 = (G₀, k) ∧
    st₁.1.2 = (if i + 1 < G₀.vertices.length then (false, (i + 1, 0))
               else (true, (G₀.vertices.length, 0))) ∧
    st₁.2.1.2 = none ∧ st₁.2.2 = false ∧
    match st₁.2.1.1 with
    | some X => IsValidPrefixCVD G₀ (i + 1) k X
    | none => ¬ HasPrefixCVD G₀ (i + 1) k := by
  classical
  let lim := 2 ^ (k + 1)
  have hlim_pos : 0 < lim := Nat.two_pow_pos (k + 1)
  -- Helper: check what a single mask `m` computes on `curX`
  let tryMask : Option (List ℕ) → ℕ → Option (List ℕ) := fun cX m =>
    match cX with
    | none => none
    | some X =>
      let X' := i :: X
      if m < 2 ^ X'.length then
        let sp := ucvdMaskSplit X' m
        let X_in := sp.1
        let X_out := sp.2
        if X_in.length ≤ k then
          let Vrem := (List.range (i + 1)).filter fun v => !X_in.contains v
          let Grem := inducedSubgraphList G₀ Vrem
          if isClusterBool (inducedSubgraphList Grem X_out) then
            let Y := disjointCVDOpt Grem X_out
            let cand := X_in ++ Y
            if cand.length ≤ k then some cand else none
          else none
        else none
      else none
  -- Soundness of `tryMask`: whenever `tryMask curX m = some cand`, `IsValidPrefixCVD G₀ (i + 1) k
  -- cand`
  have htry_sound : ∀ m cand, tryMask curX m = some cand → IsValidPrefixCVD G₀ (i + 1) k cand := by
    intro m cand htm
    dsimp only [tryMask] at htm
    cases hcx : curX with
    | none => rw [hcx] at htm; cases htm
    | some X =>
      rw [hcx] at htm hcur
      dsimp only at htm
      let X' := i :: X
      have hX'nd : X'.Nodup := by
        rw [List.nodup_cons]
        exact ⟨fun hiX => by have := List.mem_range.mp (hcur.2.1 i hiX); omega, hcur.1⟩
      have hX'sub : ∀ v ∈ X', v ∈ List.range (i + 1) := by
        intro v hv
        rcases List.mem_cons.mp hv with hvi | hvX
        · rw [hvi]; exact List.mem_range.mpr (Nat.lt_succ_self i)
        · exact List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (hcur.2.1 v hvX)))
      split_ifs at htm with hm hXinLe hclA hcandLe
      have hcandEq : cand = (ucvdMaskSplit X' m).1 ++
          disjointCVDOpt (inducedSubgraphList G₀
            ((List.range (i + 1)).filter fun v => !(ucvdMaskSplit X' m).1.contains v))
            (ucvdMaskSplit X' m).2 := (Option.some.inj htm).symm
      subst hcandEq
      let X_in := (ucvdMaskSplit X' m).1
      let X_out := (ucvdMaskSplit X' m).2
      let Vrem := (List.range (i + 1)).filter fun v => !X_in.contains v
      let Grem := inducedSubgraphList G₀ Vrem
      have hsp := ucvdMaskSplit_props hX'nd m
      have hVrem_nd : Vrem.Nodup := (List.nodup_range).filter _
      have hXout_sub : ∀ a ∈ X_out, a ∈ Grem.vertices := fun a ha => by
        refine List.mem_filter.mpr ⟨hX'sub a (hsp.2.2.2.1 a ha), ?_⟩
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        intro h; exact hsp.2.2.2.2.1 a h ha
      have hclA' : IsClusterGraph (inducedSubgraphList Grem X_out).induced :=
        (isClusterBool_eq_true_iff _).mp hclA
      have hclB' : IsClusterGraph (inducedSubgraphList Grem
          (Grem.vertices.filter fun v => !X_out.contains v)).induced := by
        rw [isClusterGraph_iff_adj_trans]
        intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
        have hmem_orig : ∀ x, x ∈ Grem.vertices.filter (fun z => !X_out.contains z) →
            x ∈ (List.range i).filter fun z => !X.contains z := by
          intro x hx
          have hx1 := List.mem_filter.mp hx
          have hx2 := List.mem_filter.mp hx1.1
          have hxnotIn : x ∉ X_in := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hx2.2
          have hxnotOut : x ∉ X_out := by
            simpa [Bool.not_eq_true', List.contains_eq_mem] using hx1.2
          have hxnotX' : x ∉ X' := fun h => (hsp.2.2.2.2.2.1 x h).elim hxnotIn hxnotOut
          have hxi : x ≠ i := fun h => hxnotX' (h ▸ List.mem_cons_self)
          have hxX : x ∉ X := fun h => hxnotX' (List.mem_cons_of_mem i h)
          have hxr : x < i + 1 := List.mem_range.mp hx2.1
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hxX]⟩
        have hadj_G0 : ∀ {a b : ℕ} (ha : a ∈ Grem.vertices.filter fun z => !X_out.contains z)
            (hb : b ∈ Grem.vertices.filter fun z => !X_out.contains z),
            (inducedSubgraphList Grem
              (Grem.vertices.filter fun z => !X_out.contains z)).toSimpleGraph.Adj a b ↔
            G₀.toSimpleGraph.Adj a b := fun ha hb =>
          (inducedSubgraphList_adj_iff Grem _ ha hb).trans
            (inducedSubgraphList_adj_iff G₀ Vrem
              (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
        have huvG := (hadj_G0 hu hv).mp huv
        have hvwG := (hadj_G0 hv hw).mp hvw
        have huwG := (inducedSubgraphList_adj_iff G₀ _ (hmem_orig u hu) (hmem_orig w hw)).mp
          (isClusterGraph_iff_adj_trans.mp hcur.2.2.2 ⟨u, hmem_orig u hu⟩ ⟨v, hmem_orig v hv⟩
            ⟨w, hmem_orig w hw⟩
            (fun h => huw (Subtype.ext (Subtype.mk.inj h)))
            ((inducedSubgraphList_adj_iff G₀ _ (hmem_orig u hu) (hmem_orig v hv)).mpr huvG)
            ((inducedSubgraphList_adj_iff G₀ _ (hmem_orig v hv) (hmem_orig w hw)).mpr hvwG))
        exact (hadj_G0 hu hw).mpr huwG
      have hopt := disjointCVDOpt_spec hVrem_nd hXout_sub hsp.2.1 hclA' hclB'
      let Y := disjointCVDOpt Grem X_out
      refine ⟨?_, ?_, hcandLe, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hsp.1, hopt.2.1, fun a ha b hb hab => ?_⟩
        subst hab
        have haV := (hopt.1 a hb).1
        have := (List.mem_filter.mp haV).2
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
        exact this ha
      · intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact hX'sub v (hsp.2.2.1 v hv1)
        · exact (List.mem_filter.mp (hopt.1 v hv2).1).1
      · rw [isClusterGraph_iff_adj_trans]
        intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
        have hmem_rem : ∀ x, x ∈ (List.range (i + 1)).filter (fun z => !(X_in ++ Y).contains z) →
            x ∈ Grem.vertices.filter fun z => !Y.contains z := by
          intro x hx
          have hx1 := List.mem_filter.mp hx
          have hnot : x ∉ X_in ++ Y := by
            simpa [Bool.not_eq_true', List.contains_eq_mem] using hx1.2
          have hxIn : x ∉ X_in := fun h => hnot (List.mem_append_left Y h)
          have hxY : x ∉ Y := fun h => hnot (List.mem_append_right X_in h)
          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx1.1, by simp [hxIn]⟩, by simp [hxY]⟩
        have huvG := (inducedSubgraphList_adj_iff G₀ _ hu hv).mp huv
        have hvwG := (inducedSubgraphList_adj_iff G₀ _ hv hw).mp hvw
        have hu1 := hmem_rem u hu; have hv1 := hmem_rem v hv; have hw1 := hmem_rem w hw
        have huvR : (inducedSubgraphList Grem
            (Grem.vertices.filter fun z => !Y.contains z)).toSimpleGraph.Adj u v :=
          (inducedSubgraphList_adj_iff Grem _ hu1 hv1).mpr
            ((inducedSubgraphList_adj_iff G₀ Vrem
              (List.mem_filter.mp hu1).1 (List.mem_filter.mp hv1).1).mpr huvG)
        have hvwR : (inducedSubgraphList Grem
            (Grem.vertices.filter fun z => !Y.contains z)).toSimpleGraph.Adj v w :=
          (inducedSubgraphList_adj_iff Grem _ hv1 hw1).mpr
            ((inducedSubgraphList_adj_iff G₀ Vrem
              (List.mem_filter.mp hv1).1 (List.mem_filter.mp hw1).1).mpr hvwG)
        have huwR := isClusterGraph_iff_adj_trans.mp hopt.2.2.1 ⟨u, hu1⟩ ⟨v, hv1⟩ ⟨w, hw1⟩
          (fun h => huw (Subtype.ext (Subtype.mk.inj h))) huvR hvwR
        have huwG := (inducedSubgraphList_adj_iff G₀ Vrem
            (List.mem_filter.mp hu1).1 (List.mem_filter.mp hw1).1).mp
          ((inducedSubgraphList_adj_iff Grem _ hu1 hw1).mp huwR)
        exact (inducedSubgraphList_adj_iff G₀ _ hu hw).mpr huwG
  -- Completeness: if `HasPrefixCVD G₀ (i + 1) k`, then `curX = some X` and `∃ m < lim, (tryMask
  -- curX m).isSome`
  have htry_complete : HasPrefixCVD G₀ (i + 1) k → ∃ m < lim, (tryMask curX m).isSome := by
    rintro ⟨S, hSle, hScl⟩
    -- First: `HasPrefixCVD G₀ (i + 1) k → HasPrefixCVD G₀ i k` (restrict `S` to `range i`)
    have hprev : HasPrefixCVD G₀ i k := by
      let Gi := inducedSubgraphList G₀ (List.range i)
      let Gi1 := inducedSubgraphList G₀ (List.range (i + 1))
      let Si : Finset {v // v ∈ Gi.vertices} :=
        Finset.univ.filter fun v =>
          (⟨v.1, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp v.2))⟩ :
            {x // x ∈ Gi1.vertices}) ∈ S
      have hSi_le : Si.card ≤ S.card := by
        have hinj : (Si.image (fun v => (⟨v.1, List.mem_range.mpr
            (Nat.lt_succ_of_lt (List.mem_range.mp v.2))⟩ : {x // x ∈ Gi1.vertices}))).card =
              Si.card :=
          Finset.card_image_of_injective _ (fun _ _ h =>
            Subtype.ext (congrArg (fun z : {x // x ∈ Gi1.vertices} => z.1) h))
        rw [← hinj]
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hv).2
      refine ⟨Si, le_trans hSi_le hSle, ?_⟩
      rw [isClusterGraph_iff_adj_trans]
      intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
      let u1 : {x // x ∈ Gi1.vertices} :=
        ⟨u.1, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp u.2))⟩
      let v1 : {x // x ∈ Gi1.vertices} :=
        ⟨v.1, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp v.2))⟩
      let w1 : {x // x ∈ Gi1.vertices} :=
        ⟨w.1, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp w.2))⟩
      have hu1 : u1 ∉ S := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hv1 : v1 ∉ S := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hw1 : w1 ∉ S := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have huvG := (inducedSubgraphList_adj_iff G₀ (List.range i) u.2 v.2).mp huv
      have hvwG := (inducedSubgraphList_adj_iff G₀ (List.range i) v.2 w.2).mp hvw
      have huw1 := isClusterGraph_iff_adj_trans.mp hScl ⟨u1, hu1⟩ ⟨v1, hv1⟩ ⟨w1, hw1⟩
        (fun h => huw (Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))))
        ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1)) u1.2 v1.2).mpr huvG)
        ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1)) v1.2 w1.2).mpr hvwG)
      exact (inducedSubgraphList_adj_iff G₀ (List.range i) u.2 w.2).mpr
        ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1)) u1.2 w1.2).mp huw1)
    cases hcx : curX with
    | none => rw [hcx] at hcur; exact absurd hprev hcur
    | some X =>
      rw [hcx] at hcur
      let X' := i :: X
      have hX'nd : X'.Nodup := by
        rw [List.nodup_cons]
        exact ⟨fun hiX => by have := List.mem_range.mp (hcur.2.1 i hiX); omega, hcur.1⟩
      have hX'len : X'.length ≤ k + 1 := by
        simp only [X', List.length_cons]; have := hcur.2.2.1; omega
      have hX'sub : ∀ v ∈ X', v ∈ List.range (i + 1) := by
        intro v hv
        rcases List.mem_cons.mp hv with hvi | hvX
        · rw [hvi]; exact List.mem_range.mpr (Nat.lt_succ_self i)
        · exact List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (hcur.2.1 v hvX)))
      let Svals : Finset ℕ := S.image Subtype.val
      obtain ⟨m, hmLt, hmIn, hmOut⟩ := exists_mask_of_subset (X := X') (fun v => v ∈ Svals)
      have hmLim : m < lim := lt_of_lt_of_le hmLt (Nat.pow_le_pow_right (by omega) hX'len)
      refine ⟨m, hmLim, ?_⟩
      dsimp only [tryMask]
      have hmLt' : m < 2 ^ (i :: X).length := hmLt
      simp only [hmLt', ↓reduceIte]
      let X_in := (ucvdMaskSplit X' m).1
      let X_out := (ucvdMaskSplit X' m).2
      have hsp := ucvdMaskSplit_props hX'nd m
      have hXin_subS : X_in.toFinset ⊆ Svals :=
        fun v hv => ((hmIn v).mp (List.mem_toFinset.mp hv)).2
      have hXinLe : X_in.length ≤ S.card := by
        have h1 := Finset.card_le_card hXin_subS
        have hndIn : X_in.Nodup := hsp.1
        rw [List.toFinset_card_of_nodup hndIn,
          Finset.card_image_of_injective _ Subtype.val_injective] at h1
        exact h1
      have hXinK : (ucvdMaskSplit (i :: X) m).1.length ≤ k := le_trans hXinLe hSle
      simp only [hXinK, ↓reduceIte]
      let Vrem := (List.range (i + 1)).filter fun v => !X_in.contains v
      let Grem := inducedSubgraphList G₀ Vrem
      have hVrem_nd : Vrem.Nodup := (List.nodup_range).filter _
      have hXout_sub : ∀ a ∈ X_out, a ∈ Grem.vertices := fun a ha => by
        refine List.mem_filter.mpr ⟨hX'sub a (hsp.2.2.2.1 a ha), ?_⟩
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        intro h; exact hsp.2.2.2.2.1 a h ha
      have hclA' : IsClusterGraph (inducedSubgraphList Grem X_out).induced := by
        rw [isClusterGraph_iff_adj_trans]
        intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
        have hnotS : ∀ x (hx : x ∈ X_out),
            (⟨x, hX'sub x (hsp.2.2.2.1 x hx)⟩ : {z // z ∈ (inducedSubgraphList G₀ (List.range (i +
              1))).vertices}) ∉ S := by
          intro x hx hxS
          exact ((hmOut x).mp hx).2 (Finset.mem_image.mpr ⟨_, hxS, rfl⟩)
        have huvG := (inducedSubgraphList_adj_iff G₀ Vrem (hXout_sub u hu) (hXout_sub v hv)).mp
          ((inducedSubgraphList_adj_iff Grem X_out hu hv).mp huv)
        have hvwG := (inducedSubgraphList_adj_iff G₀ Vrem (hXout_sub v hv) (hXout_sub w hw)).mp
          ((inducedSubgraphList_adj_iff Grem X_out hv hw).mp hvw)
        have huw1 := isClusterGraph_iff_adj_trans.mp hScl
          ⟨⟨u, hX'sub u (hsp.2.2.2.1 u hu)⟩, hnotS u hu⟩
          ⟨⟨v, hX'sub v (hsp.2.2.2.1 v hv)⟩, hnotS v hv⟩
          ⟨⟨w, hX'sub w (hsp.2.2.2.1 w hw)⟩, hnotS w hw⟩
          (fun h => huw (Subtype.ext (congrArg (fun z => z.1.1) h)))
          ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1))
            (hX'sub u (hsp.2.2.2.1 u hu)) (hX'sub v (hsp.2.2.2.1 v hv))).mpr huvG)
          ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1))
            (hX'sub v (hsp.2.2.2.1 v hv)) (hX'sub w (hsp.2.2.2.1 w hw))).mpr hvwG)
        have huwG := (inducedSubgraphList_adj_iff G₀ (List.range (i + 1))
          (hX'sub u (hsp.2.2.2.1 u hu)) (hX'sub w (hsp.2.2.2.1 w hw))).mp huw1
        exact (inducedSubgraphList_adj_iff Grem X_out hu hw).mpr
          ((inducedSubgraphList_adj_iff G₀ Vrem (hXout_sub u hu) (hXout_sub w hw)).mpr huwG)
      have hclA_bool : isClusterBool
          (inducedSubgraphList (inducedSubgraphList G₀
            (List.filter (fun v => !(ucvdMaskSplit (i :: X) m).1.contains v) (List.range (i + 1))))
            (ucvdMaskSplit (i :: X) m).2) = true := (isClusterBool_eq_true_iff _).mpr hclA'
      simp only [hclA_bool, ↓reduceIte]
      have hclB' : IsClusterGraph (inducedSubgraphList Grem
          (Grem.vertices.filter fun v => !X_out.contains v)).induced := by
        rw [isClusterGraph_iff_adj_trans]
        intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
        have hmem_orig : ∀ x, x ∈ Grem.vertices.filter (fun z => !X_out.contains z) →
            x ∈ (List.range i).filter fun z => !X.contains z := by
          intro x hx
          have hx1 := List.mem_filter.mp hx
          have hx2 := List.mem_filter.mp hx1.1
          have hxnotIn : x ∉ X_in := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hx2.2
          have hxnotOut : x ∉ X_out := by
            simpa [Bool.not_eq_true', List.contains_eq_mem] using hx1.2
          have hxnotX' : x ∉ X' := fun h => (hsp.2.2.2.2.2.1 x h).elim hxnotIn hxnotOut
          have hxi : x ≠ i := fun h => hxnotX' (h ▸ List.mem_cons_self)
          have hxX : x ∉ X := fun h => hxnotX' (List.mem_cons_of_mem i h)
          have hxr : x < i + 1 := List.mem_range.mp hx2.1
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hxX]⟩
        have hadj_G0 : ∀ {a b : ℕ} (ha : a ∈ Grem.vertices.filter fun z => !X_out.contains z)
            (hb : b ∈ Grem.vertices.filter fun z => !X_out.contains z),
            (inducedSubgraphList Grem
              (Grem.vertices.filter fun z => !X_out.contains z)).toSimpleGraph.Adj a b ↔
            G₀.toSimpleGraph.Adj a b := fun ha hb =>
          (inducedSubgraphList_adj_iff Grem _ ha hb).trans
            (inducedSubgraphList_adj_iff G₀ Vrem
              (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
        have huvG := (hadj_G0 hu hv).mp huv
        have hvwG := (hadj_G0 hv hw).mp hvw
        have huwG := (inducedSubgraphList_adj_iff G₀ _ (hmem_orig u hu) (hmem_orig w hw)).mp
          (isClusterGraph_iff_adj_trans.mp hcur.2.2.2 ⟨u, hmem_orig u hu⟩ ⟨v, hmem_orig v hv⟩
            ⟨w, hmem_orig w hw⟩ (fun h => huw (Subtype.ext (Subtype.mk.inj h)))
            ((inducedSubgraphList_adj_iff G₀ _ (hmem_orig u hu) (hmem_orig v hv)).mpr huvG)
            ((inducedSubgraphList_adj_iff G₀ _ (hmem_orig v hv) (hmem_orig w hw)).mpr hvwG))
        exact (hadj_G0 hu hw).mpr huwG
      have hopt := disjointCVDOpt_spec hVrem_nd hXout_sub hsp.2.1 hclA' hclB'
      -- Construct `Y' = S \ X_in` inside `Grem.vertices`
      let Y' : Finset {v // v ∈ Grem.vertices} :=
        Finset.univ.filter fun v => v.1 ∈ Svals
      have hY'_disj : ∀ v ∈ Y', v.1 ∉ X_out := fun v hv hvOut =>
        ((hmOut v.1).mp hvOut).2 (Finset.mem_filter.mp hv).2
      have hY'_cl : IsClusterGraph (Grem.induced.induce {v | v ∉ Y'}) := by
        rw [isClusterGraph_iff_adj_trans]
        intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
        have hnotS : ∀ x : {z // z ∈ Grem.vertices}, x ∉ Y' →
            (⟨x.1, (List.mem_filter.mp x.2).1⟩ : {z // z ∈ (inducedSubgraphList G₀ (List.range (i +
              1))).vertices}) ∉ S :=
          fun x hx hxS => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨_,
            hxS, rfl⟩⟩)
        have huvG := (inducedSubgraphList_adj_iff G₀ Vrem u.2 v.2).mp huv
        have hvwG := (inducedSubgraphList_adj_iff G₀ Vrem v.2 w.2).mp hvw
        have huw1 := isClusterGraph_iff_adj_trans.mp hScl
          ⟨⟨u.1, (List.mem_filter.mp u.2).1⟩, hnotS u hu⟩
          ⟨⟨v.1, (List.mem_filter.mp v.2).1⟩, hnotS v hv⟩
          ⟨⟨w.1, (List.mem_filter.mp w.2).1⟩, hnotS w hw⟩
          (fun h => huw (Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))))
          ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1))
            (List.mem_filter.mp u.2).1 (List.mem_filter.mp v.2).1).mpr huvG)
          ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1))
            (List.mem_filter.mp v.2).1 (List.mem_filter.mp w.2).1).mpr hvwG)
        exact (inducedSubgraphList_adj_iff G₀ Vrem u.2 w.2).mpr
          ((inducedSubgraphList_adj_iff G₀ (List.range (i + 1))
            (List.mem_filter.mp u.2).1 (List.mem_filter.mp w.2).1).mp huw1)
      have hYle := hopt.2.2.2 Y' hY'_disj hY'_cl
      have hsum_card : X_in.length + Y'.card ≤ S.card := by
        have hdisj : Disjoint X_in.toFinset (Y'.image Subtype.val) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx2
          have := (List.mem_filter.mp v.2).2
          simp [List.mem_toFinset.mp hx1] at this
        have hsub : X_in.toFinset ∪ Y'.image Subtype.val ⊆ Svals := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact hXin_subS hx1
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx2
            exact (Finset.mem_filter.mp hv).2
        have h1 := Finset.card_le_card hsub
        have hndIn : X_in.Nodup := hsp.1
        rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hndIn,
          Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective] at h1
        exact h1
      have hcandLe : ((ucvdMaskSplit (i :: X) m).1 ++ disjointCVDOpt
          (inducedSubgraphList G₀ (List.filter (fun v => !(ucvdMaskSplit (i :: X) m).1.contains v)
            (List.range (i + 1))))
          (ucvdMaskSplit (i :: X) m).2).length ≤ k := by
        change (X_in ++ disjointCVDOpt Grem X_out).length ≤ k
        rw [List.length_append]; omega
      simp only [hcandLe, ↓reduceIte]
      rfl
  -- Now run induction over `t = 0 .. lim - 1`, then take the final step `lim - 1 → lim`!
  have hloop : ∀ t < lim,
      let st := ucvdFPTStep^[t] (((G₀, k), (false, (i, 0))), ((curX, none), false))
      st.1.1 = (G₀, k) ∧ st.1.2 = (false, (i, t)) ∧ st.2.1.1 = curX ∧ st.2.2 = false ∧
      (∀ b, st.2.1.2 = some b → IsValidPrefixCVD G₀ (i + 1) k b) ∧
      ((∃ m < t, (tryMask curX m).isSome) → st.2.1.2.isSome) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, (fun _ h => by cases h), (fun ⟨m, hm, _⟩ => by omega)⟩
    | succ t ih =>
      intro hts
      have ht : t < lim := by omega
      obtain ⟨hGk, hpos, hcx, hans, hsound, hcomp⟩ := ih ht
      let st := ucvdFPTStep^[t] (((G₀, k), (false, (i, 0))), ((curX, none), false))
      let bX := st.2.1.2
      have hst_eq : st = (((G₀, k), (false, (i, t))), ((curX, bX), false)) :=
        Prod.ext (Prod.ext hGk hpos) (Prod.ext (Prod.ext hcx rfl) hans)
      have hstep : ucvdFPTStep^[t + 1] (((G₀, k), (false, (i, 0))), ((curX, none), false)) =
          ucvdFPTStep (((G₀, k), (false, (i, t))), ((curX, bX), false)) := by
        rw [Function.iterate_succ_apply']
        exact congrArg ucvdFPTStep hst_eq
      change (ucvdFPTStep^[t + 1] _).1.1 = _ ∧ _
      rw [hstep]
      dsimp only [ucvdFPTStep]
      have hts' : t + 1 < 2 ^ (k + 1) := hts
      simp only [Bool.not_false, ↓reduceIte, hi, hts']
      refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
      · intro b hb
        cases hprevB : bX with
        | some b0 =>
          rw [hprevB] at hb
          exact hsound b0 hprevB |> fun h => (Option.some.inj hb) ▸ h
        | none =>
          rw [hprevB] at hb
          exact htry_sound t b hb
      · rintro ⟨m, hm, hsome⟩
        cases hprevB : bX with
        | some b0 => rfl
        | none =>
          by_cases hmt : m < t
          · have := hcomp ⟨m, hmt, hsome⟩
            change bX.isSome = true at this
            rw [hprevB] at this; cases this
          · have hmeq : m = t := by omega
            subst hmeq
            exact hsome
  -- Final step `lim - 1 → lim`
  have hlast := hloop (lim - 1) (by omega)
  have hlim_eq : lim = (lim - 1) + 1 := by omega
  let st := ucvdFPTStep^[lim - 1] (((G₀, k), (false, (i, 0))), ((curX, none), false))
  let bX := st.2.1.2
  obtain ⟨hGk, hpos, hcx, hans, hsound, hcomp⟩ := hlast
  have hst_eq : st = (((G₀, k), (false, (i, lim - 1))), ((curX, bX), false)) :=
    Prod.ext (Prod.ext hGk hpos) (Prod.ext (Prod.ext hcx rfl) hans)
  have hstep : ucvdFPTStep^[lim] (((G₀, k), (false, (i, 0))), ((curX, none), false)) =
      ucvdFPTStep (((G₀, k), (false, (i, lim - 1))), ((curX, bX), false)) := by
    rw [hlim_eq, Function.iterate_succ_apply']
    exact congrArg ucvdFPTStep hst_eq
  change (ucvdFPTStep^[lim] _).1.1 = _ ∧ _
  rw [hstep]
  dsimp only [ucvdFPTStep]
  have hnotLt : ¬ (lim - 1 + 1 < 2 ^ (k + 1)) := by change ¬ (lim - 1 + 1 < lim); omega
  simp only [Bool.not_false, ↓reduceIte, hi, hnotLt]
  let bestX' := match bX with
    | some b => some b
    | none => tryMask curX (lim - 1)
  have hbest_spec : match bestX' with
      | some X => IsValidPrefixCVD G₀ (i + 1) k X
      | none => ¬ HasPrefixCVD G₀ (i + 1) k := by
    cases hbx : bestX' with
    | some b =>
      dsimp only [bestX'] at hbx
      cases hprevB : bX with
      | some b0 =>
        rw [hprevB] at hbx
        exact (Option.some.inj hbx) ▸ hsound b0 hprevB
      | none =>
        rw [hprevB] at hbx
        exact htry_sound (lim - 1) b hbx
    | none =>
      intro hhas
      obtain ⟨m, hm, hsome⟩ := htry_complete hhas
      dsimp only [bestX'] at hbx
      cases hprevB : bX with
      | some b0 => rw [hprevB] at hbx; cases hbx
      | none =>
        by_cases hmt : m < lim - 1
        · have := hcomp ⟨m, hmt, hsome⟩
          change bX.isSome = true at this
          rw [hprevB] at this; cases this
        · have hmeq : m = lim - 1 := by omega
          subst hmeq
          rw [hprevB] at hbx; dsimp only at hbx
          rw [hbx] at hsome; cases hsome
  split_ifs with hi1 <;> exact ⟨rfl, rfl, rfl, rfl, hbest_spec⟩

/-- Main correctness theorem for `ucvdFPTDecider`: `ucvdFPTDecider x = true ↔ x ∈ UCVD`. -/
theorem ucvdFPTDecider_eq_true_iff (x : Graph × ℕ) :
    ucvdFPTDecider x = true ↔ x ∈ UCVD := by
  let G₀ := normalizeGraph x.1
  let n := G₀.vertices.length
  let k := x.2
  have hV_eq : G₀.vertices = List.range n := by
    dsimp only [G₀, n]
    rw [normalizeGraph_vertices, List.length_range]
  have hnd : G₀.vertices.Nodup := hV_eq ▸ List.nodup_range
  have hiso : HasUCVDSolution G₀.induced k ↔ x ∈ UCVD := by
    change HasUCVDSolution G₀.induced k ↔ HasUCVDSolution x.1.induced k
    have e := normalizeGraphIso x.1
    constructor <;> rintro ⟨S, hSle, hU⟩
    · refine ⟨S.map e.toEquiv.toEmbedding, by simpa using hSle, ?_⟩
      let iso : G₀.induced.induce {v | v ∉ S} ≃g
          x.1.induced.induce {v | v ∉ S.map e.toEquiv.toEmbedding} :=
        { toFun := fun v => ⟨e v.1, fun h => by
            obtain ⟨u, huS, huEq⟩ := Finset.mem_map.mp h
            exact v.2 (e.injective huEq ▸ huS)⟩
          invFun := fun v => ⟨e.symm v.1, fun h =>
            v.2 (Finset.mem_map.mpr ⟨e.symm v.1, h, e.apply_symm_apply v.1⟩)⟩
          left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
          right_inv := fun v => Subtype.ext (e.apply_symm_apply v.1)
          map_rel_iff' := fun {a b} => e.map_rel_iff }
      convert isUniformClusterGraph_of_iso iso (by convert hU)
    · refine ⟨S.map e.symm.toEquiv.toEmbedding, by simpa using hSle, ?_⟩
      let iso : x.1.induced.induce {v | v ∉ S} ≃g
          G₀.induced.induce {v | v ∉ S.map e.symm.toEquiv.toEmbedding} :=
        { toFun := fun v => ⟨e.symm v.1, fun h => by
            obtain ⟨u, huS, huEq⟩ := Finset.mem_map.mp h
            exact v.2 (e.symm.injective huEq ▸ huS)⟩
          invFun := fun v => ⟨e v.1, fun h =>
            v.2 (Finset.mem_map.mpr ⟨e v.1, h, e.symm_apply_apply v.1⟩)⟩
          left_inv := fun v => Subtype.ext (e.apply_symm_apply v.1)
          right_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
          map_rel_iff' := fun {a b} => e.symm.map_rel_iff }
      convert isUniformClusterGraph_of_iso iso (by convert hU)
  classical
  rw [← hiso]
  unfold ucvdFPTDecider
  dsimp only
  split_ifs with hnle
  · simp only [true_iff]
    refine ⟨Finset.univ, ?_, ?_⟩
    · have hcardV : Fintype.card {v // v ∈ G₀.vertices} = n := by
        have heq : Fintype.card {v // v ∈ G₀.vertices} = G₀.vertices.toFinset.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun a => ⟨a.1, List.mem_toFinset.mpr a.2⟩
              invFun := fun a => ⟨a.1, List.mem_toFinset.mp a.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, List.toFinset_card_of_nodup hnd]
      rw [Finset.card_univ, hcardV]; exact hnle
    · refine ⟨0, ?_, ?_⟩
      · intro c; obtain ⟨⟨_, hv⟩, _⟩ := c.exists_rep; exact absurd (Finset.mem_univ _) hv
      · intro c; obtain ⟨⟨_, hv⟩, _⟩ := c.exists_rep; exact absurd (Finset.mem_univ _) hv
  · have hn_pos : 0 < n := by change ¬ n ≤ k at hnle; omega
    let lim := 2 ^ (k + 1)
    have hlim_pos : 0 < lim := Nat.two_pow_pos (k + 1)
    -- Phase 1: after `i * lim` steps (`0 ≤ i ≤ n`), we reach `i` with valid `curX`
    have hphase1 : ∀ i ≤ n,
        let st := ucvdFPTStep^[i * lim] (ucvdFPTInit G₀ k)
        st.1.1 = (G₀, k) ∧
        st.1.2 = (if i < n then (false, (i, 0)) else (true, (n, 0))) ∧
        st.2.1.2 = none ∧ st.2.2 = false ∧
        match st.2.1.1 with
        | some X => IsValidPrefixCVD G₀ i k X
        | none => ¬ HasPrefixCVD G₀ i k := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [zero_mul, Function.iterate_zero, id_eq, ucvdFPTInit, hn_pos, ↓reduceIte]
        refine ⟨trivial, trivial, trivial, trivial, List.nodup_nil, (fun _ h => by cases h),
          Nat.zero_le k, ?_⟩
        rw [isClusterGraph_iff_adj_trans]
        intro ⟨u, hu⟩; simp [inducedSubgraphList_def] at hu
      | succ i ih =>
        intro his
        have hi : i < n := by omega
        obtain ⟨hGk, hpos, hbx, hans, hcur⟩ := ih (by omega)
        simp only [hi, ↓reduceIte] at hpos
        let st := ucvdFPTStep^[i * lim] (ucvdFPTInit G₀ k)
        let cX := st.2.1.1
        have hst_eq : st = (((G₀, k), (false, (i, 0))), ((cX, none), false)) :=
          Prod.ext (Prod.ext hGk hpos) (Prod.ext (Prod.ext rfl hbx) hans)
        have hstep : ucvdFPTStep^[(i + 1) * lim] (ucvdFPTInit G₀ k) =
            ucvdFPTStep^[lim] (((G₀, k), (false, (i, 0))), ((cX, none), false)) := by
          rw [show (i + 1) * lim = lim + i * lim by ring, Function.iterate_add_apply]
          exact congrArg (ucvdFPTStep^[lim]) hst_eq
        change (ucvdFPTStep^[(i + 1) * lim] (ucvdFPTInit G₀ k)).1.1 = _ ∧ _
        rw [hstep]
        exact ucvdFPTStep_phase1_block hi cX hcur
    -- At `n * lim`, Phase 1 finishes!
    obtain ⟨hGk1, hpos1, hbx1, hans1, hcur1⟩ := hphase1 n le_rfl
    simp only [lt_irrefl n, ↓reduceIte] at hpos1
    let st1 := ucvdFPTStep^[n * lim] (ucvdFPTInit G₀ k)
    let curX := st1.2.1.1
    have hcur1 : (match curX with
      | some X => IsValidPrefixCVD G₀ n k X
      | none => ¬ HasPrefixCVD G₀ n k) := hcur1
    have hst1_eq : st1 = (((G₀, k), (true, (n, 0))), ((curX, none), false)) :=
      Prod.ext (Prod.ext hGk1 hpos1) (Prod.ext (Prod.ext rfl hbx1) hans1)
    -- Phase 2: `lim` steps on `st1`
    let tryP2 : Option (List ℕ) → ℕ → Bool := fun cX m =>
      match cX with
      | none => false
      | some X =>
        if m < 2 ^ X.length then
          let sp := ucvdMaskSplit X m
          let X_in := sp.1
          let X_out := sp.2
          if X_in.length ≤ k then
            let Vrem := G₀.vertices.filter fun v => !X_in.contains v
            let Grem := inducedSubgraphList G₀ Vrem
            disjointUCVDCheck Grem X_out (k - X_in.length)
          else false
        else false
    have hphase2 : ∀ t ≤ lim,
        let st := ucvdFPTStep^[t] st1
        st.1.1 = (G₀, k) ∧ st.1.2.1 = true ∧ st.1.2.2.1 = n ∧
        (t < lim → st.1.2.2.2 = t) ∧
        st.2.1.1 = curX ∧
        (st.2.2 = true ↔ ∃ m < t, tryP2 curX m = true) := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [Function.iterate_zero, id_eq, hst1_eq]
        refine ⟨rfl, rfl, rfl, fun _ => rfl, rfl, by simp⟩
      | succ t ih =>
        intro hts
        have ht : t < lim := by omega
        obtain ⟨hGk, hph, hi', hmsk, hcx, hans⟩ := ih (by omega)
        have hmt := hmsk ht
        let st := ucvdFPTStep^[t] st1
        let bX := st.2.1.2
        let a := st.2.2
        have hst_eq : st = (((G₀, k), (true, (n, t))), ((curX, bX), a)) :=
          Prod.ext (Prod.ext hGk (Prod.ext hph (Prod.ext hi' hmt)))
            (Prod.ext (Prod.ext hcx rfl) rfl)
        have hstep_eq : ucvdFPTStep^[t + 1] st1 =
            if t + 1 < lim then
              (((G₀, k), (true, (n, t + 1))), ((curX, none), if a then true else tryP2 curX t))
            else
              (((G₀, k), (true, (n, t))), ((curX, none),
                if a then true else tryP2 curX t)) := by
          rw [Function.iterate_succ_apply']
          change ucvdFPTStep st = _
          rw [hst_eq]
          rfl
        have hans_iff : (if a then true else tryP2 curX t) = true ↔
            ∃ m < t + 1, tryP2 curX m = true := by
          cases hb : a
          · simp only [Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro h; exact ⟨t, Nat.lt_succ_self t, h⟩
            · rintro ⟨m, hm, htm⟩
              by_cases hml : m < t
              · have htrue := hans.mpr ⟨m, hml, htm⟩
                change a = true at htrue
                rw [hb] at htrue; cases htrue
              · have hmeq : m = t := by omega
                exact hmeq ▸ htm
          · simp only [↓reduceIte, true_iff]
            obtain ⟨m, hm, htm⟩ := hans.mp hb
            exact ⟨m, Nat.lt_succ_of_lt hm, htm⟩
        change (ucvdFPTStep^[t + 1] st1).1.1 = _ ∧ _
        rw [hstep_eq]
        by_cases ht1 : t + 1 < lim
        · simp only [ht1, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, fun _ => trivial, trivial, hans_iff⟩
        · simp only [ht1, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, fun h => h.elim, trivial, hans_iff⟩
    have hfin := hphase2 lim le_rfl
    clear hst1_eq hphase2
    rw [show (n + 1) * lim = lim + n * lim by ring, Function.iterate_add_apply]
    change (ucvdFPTStep^[lim] st1).2.2 = true ↔ HasUCVDSolution G₀.induced k
    rw [hfin.2.2.2.2.2]
    clear hfin
    -- Finally prove `(∃ m < lim, tryP2 curX m = true) ↔ HasUCVDSolution G₀.induced k`!
    constructor
    · rintro ⟨m, _, hm⟩
      dsimp only [tryP2] at hm
      cases hcx : curX with
      | none => rw [hcx] at hm; cases hm
      | some X =>
        rw [hcx] at hm hcur1
        dsimp only at hm
        split_ifs at hm with hmLt hXinLe
        let X_in := (ucvdMaskSplit X m).1
        let X_out := (ucvdMaskSplit X m).2
        let Vrem := G₀.vertices.filter fun v => !X_in.contains v
        let Grem := inducedSubgraphList G₀ Vrem
        have hsp := ucvdMaskSplit_props hcur1.1 m
        have hVrem_nd : Vrem.Nodup := hnd.filter _
        have hXout_sub : ∀ a ∈ X_out, a ∈ Grem.vertices := fun a ha => by
          refine List.mem_filter.mpr ⟨hV_eq ▸ hcur1.2.1 a (hsp.2.2.2.1 a ha), ?_⟩
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          intro h; exact hsp.2.2.2.2.1 a h ha
        have hclB' : IsClusterGraph (inducedSubgraphList Grem
            (Grem.vertices.filter fun v => !X_out.contains v)).induced := by
          rw [isClusterGraph_iff_adj_trans]
          intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
          have hmem : ∀ z, z ∈ Grem.vertices.filter (fun y => !X_out.contains y) →
              z ∈ (List.range n).filter fun y => !X.contains y := by
            intro z hz
            have hz1 := List.mem_filter.mp hz
            have hz2 := List.mem_filter.mp hz1.1
            have hnotIn : z ∉ X_in := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hz2.2
            have hnotOut : z ∉ X_out := by
              simpa [Bool.not_eq_true', List.contains_eq_mem] using hz1.2
            have hnotX : z ∉ X := fun h => (hsp.2.2.2.2.2.1 z h).elim hnotIn hnotOut
            exact List.mem_filter.mpr ⟨hV_eq ▸ hz2.1, by simp [hnotX]⟩
          have hadj : ∀ {a b : ℕ} (ha : a ∈ Grem.vertices.filter fun y => !X_out.contains y)
              (hb : b ∈ Grem.vertices.filter fun y => !X_out.contains y),
              (inducedSubgraphList Grem
                (Grem.vertices.filter fun y => !X_out.contains y)).toSimpleGraph.Adj a b ↔
              G₀.toSimpleGraph.Adj a b := fun ha hb =>
            (inducedSubgraphList_adj_iff Grem _ ha hb).trans
              (inducedSubgraphList_adj_iff G₀ Vrem
              (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
          have huwG := (inducedSubgraphList_adj_iff G₀ _ (hmem u hu) (hmem w hw)).mp
            (isClusterGraph_iff_adj_trans.mp hcur1.2.2.2 ⟨u, hmem u hu⟩ ⟨v, hmem v hv⟩
              ⟨w, hmem w hw⟩ (fun h => huw (Subtype.ext (Subtype.mk.inj h)))
              ((inducedSubgraphList_adj_iff G₀ _ (hmem u hu) (hmem v hv)).mpr ((hadj hu hv).mp huv))
              ((inducedSubgraphList_adj_iff G₀ _ (hmem v hv)
                (hmem w hw)).mpr ((hadj hv hw).mp hvw)))
          exact (hadj hu hw).mpr huwG
        obtain ⟨Y, _, hYle, hUY⟩ :=
          (disjointUCVDCheck_eq_true_iff hVrem_nd hXout_sub hsp.2.1 hclB').mp hm
        let S : Finset {v // v ∈ G₀.vertices} :=
          Finset.univ.filter fun v => v.1 ∈ X_in ∨
            ∃ hv : v.1 ∈ Vrem, (⟨v.1, hv⟩ : {x // x ∈ Vrem}) ∈ Y
        have hScard : S.card ≤ k := by
          let S1 : Finset {v // v ∈ G₀.vertices} := Finset.univ.filter fun v => v.1 ∈ X_in
          let S2 : Finset {v // v ∈ G₀.vertices} :=
            Y.image fun v => ⟨v.1, (List.mem_filter.mp v.2).1⟩
          have hSsub : S ⊆ S1 ∪ S2 := by
            intro v hv
            rcases (Finset.mem_filter.mp hv).2 with h1 | ⟨hvR, hvY⟩
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v.1, hvR⟩, hvY, rfl⟩)
          have hS1_card : S1.card = X_in.length := by
            have hinj : (S1.image Subtype.val).card = S1.card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            have heq : S1.image Subtype.val = X_in.toFinset := by
              ext z
              simp only [Finset.mem_image, S1, Finset.mem_filter, Finset.mem_univ, true_and,
                List.mem_toFinset]
              exact ⟨fun ⟨v, hv, hzv⟩ => hzv ▸ hv,
                fun hz => ⟨⟨z, hV_eq ▸ hcur1.2.1 z (hsp.2.2.1 z hz)⟩, hz, rfl⟩⟩
            have hndIn : X_in.Nodup := hsp.1
            rw [← hinj, heq, List.toFinset_card_of_nodup hndIn]
          have hS2_card : S2.card ≤ Y.card := Finset.card_image_le
          have hXinLe' : X_in.length ≤ k := hXinLe
          have hYle' : Y.card ≤ k - X_in.length := hYle
          have := (Finset.card_le_card hSsub).trans (Finset.card_union_le S1 S2)
          omega
        refine ⟨S, hScard, ?_⟩
        let iso : Grem.induced.induce {v | v ∉ Y} ≃g G₀.induced.induce {v | v ∉ S} :=
          { toFun := fun w => ⟨⟨w.1.1, (List.mem_filter.mp w.1.2).1⟩, fun h => by
              rcases (Finset.mem_filter.mp h).2 with h1 | ⟨_, h2⟩
              · have := (List.mem_filter.mp w.1.2).2; simp [h1] at this
              · exact w.2 h2⟩
            invFun := fun w =>
              have hwR : w.1.1 ∈ Vrem := by
                refine List.mem_filter.mpr ⟨w.1.2, ?_⟩
                simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
                intro h; exact w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
              ⟨⟨w.1.1, hwR⟩, fun h => w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hwR,
                h⟩⟩)⟩
            left_inv := fun w => Subtype.ext (Subtype.ext rfl)
            right_inv := fun w => Subtype.ext (Subtype.ext rfl)
            map_rel_iff' := fun {a b} =>
              (inducedSubgraphList_adj_iff G₀ Vrem a.1.2 b.1.2).symm }
        convert isUniformClusterGraph_of_iso iso hUY
    · rintro ⟨S, hSle, hUS⟩
      -- Every UCVD solution is a CVD solution on `G₀ = G₀[0..n)`
      have hvG : ∀ {v}, v ∈ (inducedSubgraphList G₀ (List.range n)).vertices ↔ v ∈ G₀.vertices :=
        fun {v} => by change v ∈ List.range n ↔ v ∈ G₀.vertices; rw [hV_eq]
      have hhas : HasPrefixCVD G₀ n k := by
        let Sn : Finset {v // v ∈ (inducedSubgraphList G₀ (List.range n)).vertices} :=
          Finset.univ.filter fun v => (⟨v.1, hvG.mp v.2⟩ : {x // x ∈ G₀.vertices}) ∈ S
        have hSncard : Sn.card = S.card := by
          refine Finset.card_bij (fun v _ => ⟨v.1, hvG.mp v.2⟩) ?_ ?_ ?_
          · intro v hv; exact (Finset.mem_filter.mp hv).2
          · intro v₁ _ v₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro v hv
            exact ⟨⟨v.1, hvG.mpr v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        refine ⟨Sn, by omega, ?_⟩
        rw [isClusterGraph_iff_adj_trans]
        intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
        have hnotS : ∀ z : {x // x ∈ (inducedSubgraphList G₀ (List.range n)).vertices}, z ∉ Sn →
            (⟨z.1, hvG.mp z.2⟩ : {x // x ∈ G₀.vertices}) ∉ S :=
          fun z hz h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have huvG := (inducedSubgraphList_adj_iff G₀ (List.range n) u.2 v.2).mp huv
        have hvwG := (inducedSubgraphList_adj_iff G₀ (List.range n) v.2 w.2).mp hvw
        have huwG := isClusterGraph_iff_adj_trans.mp hUS.choose_spec.1
          ⟨⟨u.1, hvG.mp u.2⟩, hnotS u hu⟩ ⟨⟨v.1, hvG.mp v.2⟩, hnotS v hv⟩
          ⟨⟨w.1, hvG.mp w.2⟩, hnotS w hw⟩
          (fun h => huw (Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h)))) huvG hvwG
        exact (inducedSubgraphList_adj_iff G₀ (List.range n) u.2 w.2).mpr huwG
      cases hcx : curX with
      | none => rw [hcx] at hcur1; exact absurd hhas hcur1
      | some X =>
        rw [hcx] at hcur1
        let Svals : Finset ℕ := S.image Subtype.val
        obtain ⟨m, hmLt, hmIn, hmOut⟩ := exists_mask_of_subset (X := X) (fun v => v ∈ Svals)
        have hmLim : m < lim :=
          lt_of_lt_of_le hmLt (Nat.pow_le_pow_right (by omega) (by have := hcur1.2.2.1; omega))
        refine ⟨m, hmLim, ?_⟩
        dsimp only [tryP2]
        simp only [hmLt, ↓reduceIte]
        let X_in := (ucvdMaskSplit X m).1
        let X_out := (ucvdMaskSplit X m).2
        have hsp := ucvdMaskSplit_props hcur1.1 m
        have hXin_subS : X_in.toFinset ⊆ Svals :=
          fun v hv => ((hmIn v).mp (List.mem_toFinset.mp hv)).2
        have hXinLe : X_in.length ≤ S.card := by
          have h1 := Finset.card_le_card hXin_subS
          have hndIn : X_in.Nodup := hsp.1
          rw [List.toFinset_card_of_nodup hndIn,
            Finset.card_image_of_injective _ Subtype.val_injective] at h1
          exact h1
        have hXinK : (ucvdMaskSplit X m).1.length ≤ k := le_trans hXinLe hSle
        simp only [hXinK, ↓reduceIte]
        let Vrem := G₀.vertices.filter fun v => !X_in.contains v
        let Grem := inducedSubgraphList G₀ Vrem
        have hVrem_nd : Vrem.Nodup := hnd.filter _
        have hXout_sub : ∀ a ∈ X_out, a ∈ Grem.vertices := fun a ha => by
          refine List.mem_filter.mpr ⟨hV_eq ▸ hcur1.2.1 a (hsp.2.2.2.1 a ha), ?_⟩
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          intro h; exact hsp.2.2.2.2.1 a h ha
        have hclB' : IsClusterGraph (inducedSubgraphList Grem
            (Grem.vertices.filter fun v => !X_out.contains v)).induced := by
          rw [isClusterGraph_iff_adj_trans]
          intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
          have hmem : ∀ z, z ∈ Grem.vertices.filter (fun y => !X_out.contains y) →
              z ∈ (List.range n).filter fun y => !X.contains y := by
            intro z hz
            have hz1 := List.mem_filter.mp hz
            have hz2 := List.mem_filter.mp hz1.1
            have hnotIn : z ∉ X_in := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hz2.2
            have hnotOut : z ∉ X_out := by
              simpa [Bool.not_eq_true', List.contains_eq_mem] using hz1.2
            have hnotX : z ∉ X := fun h => (hsp.2.2.2.2.2.1 z h).elim hnotIn hnotOut
            exact List.mem_filter.mpr ⟨hV_eq ▸ hz2.1, by simp [hnotX]⟩
          have hadj : ∀ {a b : ℕ} (ha : a ∈ Grem.vertices.filter fun y => !X_out.contains y)
              (hb : b ∈ Grem.vertices.filter fun y => !X_out.contains y),
              (inducedSubgraphList Grem
                (Grem.vertices.filter fun y => !X_out.contains y)).toSimpleGraph.Adj a b ↔
              G₀.toSimpleGraph.Adj a b := fun ha hb =>
            (inducedSubgraphList_adj_iff Grem _ ha hb).trans
              (inducedSubgraphList_adj_iff G₀ Vrem
              (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
          have huwG := (inducedSubgraphList_adj_iff G₀ _ (hmem u hu) (hmem w hw)).mp
            (isClusterGraph_iff_adj_trans.mp hcur1.2.2.2 ⟨u, hmem u hu⟩ ⟨v, hmem v hv⟩
              ⟨w, hmem w hw⟩ (fun h => huw (Subtype.ext (Subtype.mk.inj h)))
              ((inducedSubgraphList_adj_iff G₀ _ (hmem u hu) (hmem v hv)).mpr ((hadj hu hv).mp huv))
              ((inducedSubgraphList_adj_iff G₀ _ (hmem v hv)
                (hmem w hw)).mpr ((hadj hv hw).mp hvw)))
          exact (hadj hu hw).mpr huwG
        rw [disjointUCVDCheck_eq_true_iff hVrem_nd hXout_sub hsp.2.1 hclB']
        let Y : Finset {v // v ∈ Grem.vertices} :=
          Finset.univ.filter fun v => v.1 ∈ Svals
        have hY_disj : ∀ v ∈ Y, v.1 ∉ X_out := fun v hv hvOut =>
          ((hmOut v.1).mp hvOut).2 (Finset.mem_filter.mp hv).2
        have hY_card : Y.card ≤ k - X_in.length := by
          have hdisj : Disjoint X_in.toFinset (Y.image Subtype.val) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz2
            have := (List.mem_filter.mp v.2).2
            simp [List.mem_toFinset.mp hz1] at this
          have hsub : X_in.toFinset ∪ Y.image Subtype.val ⊆ Svals := by
            intro z hz
            rcases Finset.mem_union.mp hz with h1 | h2
            · exact hXin_subS h1
            · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
              exact (Finset.mem_filter.mp hv).2
          have h1 := Finset.card_le_card hsub
          have hndIn : X_in.Nodup := hsp.1
          rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hndIn,
            Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_image_of_injective _ Subtype.val_injective] at h1
          omega
        refine ⟨Y, hY_disj, hY_card, ?_⟩
        have hmemR : ∀ w : {v // v ∉ S}, w.1.1 ∈ Vrem := fun w => by
          refine List.mem_filter.mpr ⟨w.1.2, ?_⟩
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          intro h
          obtain ⟨v, hvS, hvEq⟩ := Finset.mem_image.mp (hXin_subS (List.mem_toFinset.mpr h))
          exact w.2 (Subtype.ext hvEq.symm ▸ hvS)
        let iso : G₀.induced.induce {v | v ∉ S} ≃g Grem.induced.induce {v | v ∉ Y} :=
          { toFun := fun w =>
              ⟨⟨w.1.1, hmemR w⟩, fun h => by
                obtain ⟨v, hvS, hvEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).2
                have hvw : v = w.1 := Subtype.ext hvEq
                exact w.2 (hvw ▸ hvS)⟩
            invFun := fun w => ⟨⟨w.1.1, (List.mem_filter.mp w.1.2).1⟩, fun h =>
              w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨_, h, rfl⟩⟩)⟩
            left_inv := fun w => Subtype.ext (Subtype.ext rfl)
            right_inv := fun w => Subtype.ext (Subtype.ext rfl)
            map_rel_iff' := fun {a b} =>
              inducedSubgraphList_adj_iff G₀ Vrem (hmemR a) (hmemR b) }
        convert isUniformClusterGraph_of_iso iso (by convert hUS)

end Papers.arxiv_2404_10023
