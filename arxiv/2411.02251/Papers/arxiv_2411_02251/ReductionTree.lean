module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02251.ReductionContiguity
public import Papers.arxiv_2411_02251.Shuriken

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Completeness Tree-Set Construction and Non-Adjacency

Proves the forward (completeness) direction of the Karp reduction from `ExactThreeSAT` to
$(c, r)$-tree Parks (Sections 5–6 of `arXiv:2411.02251`): any satisfiable exact-3 CNF formula
`φ` maps under `reduceExactThreeSAT c r` to a solvable $(c, r)$-tree Parks puzzle.

## Main results

- `Papers.arxiv_2411_02251.occBlock_exists`: every variable-park column block in an IFF gate
  corresponds to a unique literal occurrence `(q, t)` of `φ`.
- `Papers.arxiv_2411_02251.reduceExactThreeSAT_complete`: if `φ ∈ ExactThreeSAT`, then
  `reduceExactThreeSAT c r φ ∈ parksLanguage c r` (and `contiguousParksLanguage c r`).
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

/-! ### Variable-Occurrence Block Bijection Helpers -/

/-- Every block `b` in `[gateBlockStart φ vi + 1, gateBlockStart φ vi + 1 + a)` is realized by
a unique literal occurrence `(q, t)` of `φ`. -/
lemma occBlock_exists {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3)
    {vi k : ℕ} (hvi : vi < (varList φ).length)
    (hk : k < varCount φ ((varList φ)[vi])) :
    ∃ q < φ.length, ∃ t < 3,
      occBlock φ q t = gateBlockStart φ vi + 1 + k ∧
      ((φ.getD q []).getD t (0, false)).1 = (varList φ)[vi] := by
  set v := (varList φ)[vi]
  have hpositions : ∀ (l : List ℕ) (x m : ℕ), m < l.count x →
      ∃ idx < l.length, l[idx]? = some x ∧ (l.take idx).count x = m := by
    intro l
    induction l with
    | nil => intro _ _ hm; simp at hm
    | cons a rest ih =>
      intro x m hm
      by_cases hax : a = x
      · subst hax
        cases m with
        | zero => exact ⟨0, by simp, by simp, by simp⟩
        | succ m =>
          rw [List.count_cons_self] at hm
          obtain ⟨idx, hlt, hget, hcnt⟩ := ih a m (by omega)
          refine ⟨idx + 1, by simp; omega, by simpa using hget, ?_⟩
          simp [List.take_succ_cons, List.count_cons_self, hcnt]
      · simp only [List.count_cons, beq_iff_eq, hax, ↓reduceIte, add_zero] at hm
        obtain ⟨idx, hlt, hget, hcnt⟩ := ih x m hm
        refine ⟨idx + 1, by simp; omega, by simpa using hget, ?_⟩
        simp only [List.take_succ_cons, List.count_cons, beq_iff_eq, hax, ↓reduceIte, add_zero,
          hcnt]
  obtain ⟨pos, hpos_lt, hpos_get, hpos_cnt⟩ := hpositions φ.vars v k hk
  have hlen_v : φ.vars.length = 3 * φ.length := length_vars_of_exact3 h3
  let q := pos / 3; let t := pos % 3
  have hq : q < φ.length := by omega
  have ht : t < 3 := by omega
  have hpos_eq : 3 * q + t = pos := by omega
  have hv_eq : ((φ.getD q []).getD t (0, false)).1 = v := by
    have h1 := vars_getElem_of_exact3 h3 hq ht
    rw [List.getD_eq_getElem _ _ hq]
    have h2 : φ.vars[3 * q + t]'(by omega) = v := by
      have := List.getElem?_eq_getElem hpos_lt
      rw [this] at hpos_get
      have h2' := Option.some.inj hpos_get
      simpa [hpos_eq] using h2'
    exact h1.symm.trans h2
  refine ⟨q, hq, t, ht, ?_, hv_eq⟩
  rw [occBlock_eq]; dsimp only
  rw [hv_eq, hpos_eq, hpos_cnt]
  have hidx : (varList φ).idxOf v = vi := by
    have hnd := nodup_firstVars φ.vars
    exact List.Nodup.idxOf_getElem hnd vi hvi
  rw [hidx]

/-- Variable index owning an occurrence block `b` (for well-formed exact-3 CNFs). -/
@[expose] def blockOwnerIdx (φ : CNF ℕ) (b : ℕ) : ℕ :=
  (((varList φ).zipIdx).find? fun p ↦
    decide (gateBlockStart φ p.2 ≤ b ∧ b < gateBlockStart φ p.2 + varCount φ p.1 + 2)).map
      Prod.snd |>.getD 0

/-- Truth value of the variable owning block `b` under assignment `σ`. -/
@[expose] def blockVal (φ : CNF ℕ) (σ : ℕ → Bool) (b : ℕ) : Bool :=
  σ ((varList φ).getD (blockOwnerIdx φ b) 0)

lemma blockVal_eq (φ : CNF ℕ) (σ : ℕ → Bool) (b : ℕ) :
    blockVal φ σ b = σ ((varList φ).getD (blockOwnerIdx φ b) 0) := rfl

lemma gateBlockStart_mono_disj {φ : CNF ℕ} {v₁ v₂ : ℕ}
    (hv₁ : v₁ < (varList φ).length) (_hv₂ : v₂ < (varList φ).length) (hlt : v₁ < v₂) :
    gateBlockStart φ v₁ + varCount φ ((varList φ)[v₁]) + 2 ≤ gateBlockStart φ v₂ := by
  simp only [gateBlockStart_eq]
  have htake : (varList φ).take (v₁ + 1) = (varList φ).take v₁ ++ [(varList φ)[v₁]] :=
    List.take_succ_eq_append_getElem hv₁
  have hpre : (varList φ).take (v₁ + 1) <+: (varList φ).take v₂ :=
    List.take_prefix_take_left (by omega)
  rcases hpre with ⟨rest, hrest⟩
  rw [← hrest, htake, List.map_append, List.sum_append, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  omega

lemma blockOwnerIdx_eq {φ : CNF ℕ} {vi b : ℕ} (hvi : vi < (varList φ).length)
    (h1 : gateBlockStart φ vi ≤ b)
    (h2 : b < gateBlockStart φ vi + varCount φ ((varList φ)[vi]) + 2) :
    blockOwnerIdx φ b = vi := by
  unfold blockOwnerIdx
  set pred : ℕ × ℕ → Bool := fun p ↦
    decide (gateBlockStart φ p.2 ≤ b ∧ b < gateBlockStart φ p.2 + varCount φ p.1 + 2)
  have hany : ((varList φ).zipIdx).any pred = true := by
    rw [List.any_eq_true]
    have hltz : vi < ((varList φ).zipIdx).length := by simp [hvi]
    refine ⟨((varList φ).zipIdx)[vi]'hltz, List.getElem_mem hltz, ?_⟩
    simp [pred, h1, h2]
  obtain ⟨⟨v', vi'⟩, hsome⟩ :=
    Option.isSome_iff_exists.mp (by rw [List.find?_isSome]; exact List.any_eq_true.mp hany)
  rw [hsome]; simp only [Option.map_some, Option.getD_some]
  have hmem := List.mem_of_find?_eq_some hsome
  have hpred := List.find?_some hsome
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hmem
  have hvi' : vi' < (varList φ).length := by
    have hlen : ((varList φ).zipIdx).length = (varList φ).length := by simp
    have : vi' = k := by
      have := congrArg Prod.snd hgetk; simp at this; omega
    omega
  have hv' : (varList φ)[vi']'hvi' = v' := by
    have h1' := congrArg Prod.fst hgetk
    have h2' := congrArg Prod.snd hgetk
    simp only [List.getElem_zipIdx, zero_add] at h1' h2'
    subst h2'; exact h1'
  simp only [pred, decide_eq_true_eq, ← hv'] at hpred
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := gateBlockStart_mono_disj hvi' hvi hlt; omega
  · have := gateBlockStart_mono_disj hvi hvi' hlt; omega

lemma blockVal_occBlock {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3) (σ : ℕ → Bool)
    {q t : ℕ} (hq : q < φ.length) (ht : t < 3) :
    blockVal φ σ (occBlock φ q t) = σ ((φ.getD q []).getD t (0, false)).1 := by
  unfold blockVal
  set v := ((φ.getD q []).getD t (0, false)).1
  have hidx : 3 * q + t < φ.vars.length := by rw [length_vars_of_exact3 h3]; omega
  have hv_eq : φ.vars[3 * q + t] = v := by
    dsimp only [v]; rw [List.getD_eq_getElem _ _ hq]; exact vars_getElem_of_exact3 h3 hq ht
  have hv_mem : v ∈ varList φ := mem_firstVars_iff.mpr (hv_eq ▸ List.getElem_mem hidx)
  have hvi : (varList φ).idxOf v < (varList φ).length := List.idxOf_lt_length_iff.mpr hv_mem
  have hget : (varList φ)[(varList φ).idxOf v]'hvi = v := List.getElem_idxOf hvi
  have hk : (φ.vars.take (3 * q + t)).count v < varCount φ v := by
    rw [varCount_eq]
    conv_rhs => rw [← List.take_append_drop (3 * q + t) φ.vars, List.count_append]
    have hpos : 0 < (φ.vars.drop (3 * q + t)).count v := by
      rw [List.count_pos_iff, List.mem_iff_getElem]
      exact ⟨0, by simp [hidx], by simp [hv_eq]⟩
    omega
  have hown : blockOwnerIdx φ (occBlock φ q t) = (varList φ).idxOf v :=
    blockOwnerIdx_eq hvi (by rw [occBlock_eq]; dsimp only; dsimp only [v] at hk hget ⊢; omega)
      (by rw [occBlock_eq]; dsimp only; dsimp only [v] at hk hget ⊢; rw [hget]; omega)
  rw [hown, List.getD_eq_getElem _ _ hvi, hget]

lemma clauseSpec_mem_iff {φ : CNF ℕ} {q : ℕ} :
    let spec := clauseSpec φ q
    ∀ x, (x = spec.1 ∨ x = spec.2.1 ∨ x = spec.2.2) ↔
      (x = (occBlock φ q 0, ((φ.getD q []).getD 0 (0, false)).2) ∨
       x = (occBlock φ q 1, ((φ.getD q []).getD 1 (0, false)).2) ∨
       x = (occBlock φ q 2, ((φ.getD q []).getD 2 (0, false)).2)) := by
  dsimp only; intro x
  rw [clauseSpec_eq, sortTriple_eq]; dsimp only
  split_ifs <;> simp only [or_assoc, or_comm, or_left_comm]

/-! ### Explicit Solution Construction for Completeness -/

/-- Choice of block for OR-gate park `s ∈ {0, 3, 6}` given clause literal truth values `t1, t2`. -/
@[expose] def orChoiceBlock (b0 b1 b2 : ℕ) (t1 t2 : Bool) (s : ℕ) : ℕ :=
  if t2 then (if s = 0 then b0 else if s = 3 then b1 else b2)
  else if t1 then (if s = 0 then b0 else if s = 3 then b2 else b1)
  else (if s = 0 then b1 else if s = 3 then b2 else b0)

/-- Predicate specifying the exact tree set for a satisfying assignment `σ` of nonempty
exact-3 CNF `φ`. -/
@[expose] def reducedTreePred (c r : ℕ) (φ : CNF ℕ) (σ : ℕ → Bool) (i j : ℕ) : Bool :=
  let N := φ.length
  let M := (varList φ).length
  let cIFF := 2 * r * (3 * N + 2 * M)
  let c0 := cIFF + 6 * r * N
  if hi : i < 4 * c then
    if hc0 : c0 ≤ j ∧ j < c0 + 4 * r then
      decide ((⟨i, hi⟩, ⟨j - c0, by omega⟩) ∈ shuriken1 c r)
    else false
  else if i < 4 * c + 9 * N then
    let q := (i - 4 * c) / 9
    let s := (i - 4 * c) % 9
    let spec := clauseSpec φ q
    let b0 := spec.1.1
    let b1 := spec.2.1.1; let p1 := spec.2.1.2
    let b2 := spec.2.2.1; let p2 := spec.2.2.2
    let t1 := decide (blockVal φ σ b1 = p1)
    let t2 := decide (blockVal φ σ b2 = p2)
    let gcol := cIFF + 6 * r * q
    if s = 0 ∨ s = 3 ∨ s = 6 then
      let b := orChoiceBlock b0 b1 b2 t1 t2 s
      inTooth r b (blockVal φ σ b) j
    else if s = 1 then
      (List.range r).any fun u ↦ decide (j = gcol + 2 * u)
    else if s = 2 then
      (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u)
    else if s = 4 then
      (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u)
    else if s = 5 then
      (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)
    else if s = 7 then
      (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u + 1)
    else
      (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u + 1)
  else if i < 4 * c + 9 * N + 6 * (c - 1) * N then
    let t := i - (4 * c + 9 * N)
    let dq := t / 6; let s := t % 6
    let q := dq % N
    let gcol := cIFF + 6 * r * q
    if s = 0 then (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u + 1)
    else if s = 1 then (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u + 1)
    else if s = 2 then (List.range r).any fun u ↦ decide (j = gcol + 2 * u)
    else if s = 3 then (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u)
    else if s = 4 then (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u)
    else (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)
  else
    let vi := (((varList φ).zipIdx).find? fun p ↦
      decide (iffBaseRow c φ p.2 ≤ i ∧
        i < iffBaseRow c φ p.2 + iffGateRowCount c (varCount φ p.1))).map Prod.snd |>.getD 0
    let s := i - iffBaseRow c φ vi
    let a := varCount φ ((varList φ).getD vi 0)
    let gcol := 2 * r * gateBlockStart φ vi
    let val := σ ((varList φ).getD vi 0)
    if s = 0 then
      if val then
        decide (j = gcol + (2 * r - 1)) ||
          (List.range (r - 1)).any fun u ↦ decide (j = gcol + 2 * r * (a + 1) + 2 * u + 1)
      else
        (List.range r).any fun u ↦ decide (j = gcol + 2 * r * (a + 1) + 2 * u)
    else if s = 1 then
      if val then
        ((List.range (r - 1)).any fun u ↦ decide (j = gcol + 2 * u + 1)) ||
          decide (j = gcol + 2 * r * (a + 2) - 1)
      else
        (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)
    else if s < a + 2 then
      (List.range r).any fun u ↦
        decide (j = gcol + 2 * r * (s - 1) + 2 * u + if val then 0 else 1)
    else if s = a + 2 then
      (List.range r).any fun u ↦
        decide (j = gcol + 2 * r * (a + 1) + 2 * u + if val then 0 else 1)
    else if s = a + 3 then
      (List.range r).any fun u ↦ decide (j = gcol + 2 * u)
    else
      let u := (s - (a + 4)) % (2 * (a + 2))
      if u < a + 1 then
        (List.range r).any fun w ↦ decide (j = gcol + 2 * r * (u + 1) + 2 * w + 1)
      else if u < 2 * a + 3 then
        (List.range r).any fun w ↦ decide (j = gcol + 2 * r * (u - (a + 1)) + 2 * w)
      else
        (List.range r).any fun w ↦ decide (j = gcol + 2 * w + 1)

lemma orChoiceBlock_eq (b0 b1 b2 : ℕ) (t1 t2 : Bool) (s : ℕ) :
    orChoiceBlock b0 b1 b2 t1 t2 s =
      if t2 then (if s = 0 then b0 else if s = 3 then b1 else b2)
      else if t1 then (if s = 0 then b0 else if s = 3 then b2 else b1)
      else (if s = 0 then b1 else if s = 3 then b2 else b0) := rfl

lemma reducedTreePred_eq (c r : ℕ) (φ : CNF ℕ) (σ : ℕ → Bool) (i j : ℕ) :
    reducedTreePred c r φ σ i j =
      let N := φ.length
      let M := (varList φ).length
      let cIFF := 2 * r * (3 * N + 2 * M)
      let c0 := cIFF + 6 * r * N
      if hi : i < 4 * c then
        if hc0 : c0 ≤ j ∧ j < c0 + 4 * r then
          decide ((⟨i, hi⟩, ⟨j - c0, by omega⟩) ∈ shuriken1 c r)
        else false
      else if i < 4 * c + 9 * N then
        let q := (i - 4 * c) / 9
        let s := (i - 4 * c) % 9
        let spec := clauseSpec φ q
        let b0 := spec.1.1
        let b1 := spec.2.1.1; let p1 := spec.2.1.2
        let b2 := spec.2.2.1; let p2 := spec.2.2.2
        let t1 := decide (blockVal φ σ b1 = p1)
        let t2 := decide (blockVal φ σ b2 = p2)
        let gcol := cIFF + 6 * r * q
        if s = 0 ∨ s = 3 ∨ s = 6 then
          let b := orChoiceBlock b0 b1 b2 t1 t2 s
          inTooth r b (blockVal φ σ b) j
        else if s = 1 then
          (List.range r).any fun u ↦ decide (j = gcol + 2 * u)
        else if s = 2 then
          (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u)
        else if s = 4 then
          (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u)
        else if s = 5 then
          (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)
        else if s = 7 then
          (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u + 1)
        else
          (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u + 1)
      else if i < 4 * c + 9 * N + 6 * (c - 1) * N then
        let t := i - (4 * c + 9 * N)
        let dq := t / 6; let s := t % 6
        let q := dq % N
        let gcol := cIFF + 6 * r * q
        if s = 0 then (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u + 1)
        else if s = 1 then (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u + 1)
        else if s = 2 then (List.range r).any fun u ↦ decide (j = gcol + 2 * u)
        else if s = 3 then (List.range r).any fun u ↦ decide (j = gcol + 2 * r + 2 * u)
        else if s = 4 then (List.range r).any fun u ↦ decide (j = gcol + 4 * r + 2 * u)
        else (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)
      else
        let vi := (((varList φ).zipIdx).find? fun p ↦
          decide (iffBaseRow c φ p.2 ≤ i ∧
            i < iffBaseRow c φ p.2 + iffGateRowCount c (varCount φ p.1))).map Prod.snd |>.getD 0
        let s := i - iffBaseRow c φ vi
        let a := varCount φ ((varList φ).getD vi 0)
        let gcol := 2 * r * gateBlockStart φ vi
        let val := σ ((varList φ).getD vi 0)
        if s = 0 then
          if val then
            decide (j = gcol + (2 * r - 1)) ||
              (List.range (r - 1)).any fun u ↦ decide (j = gcol + 2 * r * (a + 1) + 2 * u + 1)
          else
            (List.range r).any fun u ↦ decide (j = gcol + 2 * r * (a + 1) + 2 * u)
        else if s = 1 then
          if val then
            ((List.range (r - 1)).any fun u ↦ decide (j = gcol + 2 * u + 1)) ||
              decide (j = gcol + 2 * r * (a + 2) - 1)
          else
            (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)
        else if s < a + 2 then
          (List.range r).any fun u ↦
            decide (j = gcol + 2 * r * (s - 1) + 2 * u + if val then 0 else 1)
        else if s = a + 2 then
          (List.range r).any fun u ↦
            decide (j = gcol + 2 * r * (a + 1) + 2 * u + if val then 0 else 1)
        else if s = a + 3 then
          (List.range r).any fun u ↦ decide (j = gcol + 2 * u)
        else
          let u := (s - (a + 4)) % (2 * (a + 2))
          if u < a + 1 then
            (List.range r).any fun w ↦ decide (j = gcol + 2 * r * (u + 1) + 2 * w + 1)
          else if u < 2 * a + 3 then
            (List.range r).any fun w ↦ decide (j = gcol + 2 * r * (u - (a + 1)) + 2 * w)
          else
            (List.range r).any fun w ↦ decide (j = gcol + 2 * w + 1) := rfl

lemma iffBaseRow_mono_disj {c : ℕ} {φ : CNF ℕ} {v₁ v₂ : ℕ}
    (hv₁ : v₁ < (varList φ).length) (hlt : v₁ < v₂) :
    iffBaseRow c φ v₁ + iffGateRowCount c (varCount φ ((varList φ)[v₁])) ≤ iffBaseRow c φ v₂ := by
  simp only [iffBaseRow_eq]
  have htake : (varList φ).take (v₁ + 1) = (varList φ).take v₁ ++ [(varList φ)[v₁]] :=
    List.take_succ_eq_append_getElem hv₁
  have hpre : (varList φ).take (v₁ + 1) <+: (varList φ).take v₂ :=
    List.take_prefix_take_left (by omega)
  rcases hpre with ⟨rest, hrest⟩
  rw [← hrest, htake, List.map_append, List.sum_append, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  omega

lemma find_iff_owner {c : ℕ} {φ : CNF ℕ} {vi s : ℕ}
    (hvi : vi < (varList φ).length)
    (hs : s < iffGateRowCount c (varCount φ ((varList φ)[vi]))) :
    let i := iffBaseRow c φ vi + s
    ((((varList φ).zipIdx).find? fun p ↦
      decide (iffBaseRow c φ p.2 ≤ i ∧
        i < iffBaseRow c φ p.2 + iffGateRowCount c (varCount φ p.1))).map Prod.snd).getD 0 =
          vi := by
  dsimp only
  set i := iffBaseRow c φ vi + s
  set pred : ℕ × ℕ → Bool := fun p ↦
    decide (iffBaseRow c φ p.2 ≤ i ∧
      i < iffBaseRow c φ p.2 + iffGateRowCount c (varCount φ p.1))
  have hany : ((varList φ).zipIdx).any pred = true := by
    rw [List.any_eq_true]
    have hltz : vi < ((varList φ).zipIdx).length := by simp [hvi]
    refine ⟨((varList φ).zipIdx)[vi]'hltz, List.getElem_mem hltz, ?_⟩
    simp [pred, i, hs]
  obtain ⟨⟨v', vi'⟩, hsome⟩ :=
    Option.isSome_iff_exists.mp (by rw [List.find?_isSome]; exact List.any_eq_true.mp hany)
  rw [hsome]; simp only [Option.map_some, Option.getD_some]
  have hmem := List.mem_of_find?_eq_some hsome
  have hpred := List.find?_some hsome
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hmem
  have hvi' : vi' < (varList φ).length := by
    have hlen : ((varList φ).zipIdx).length = (varList φ).length := by simp
    have : vi' = k := by
      have := congrArg Prod.snd hgetk; simp at this; omega
    omega
  have hv' : (varList φ)[vi']'hvi' = v' := by
    have h1' := congrArg Prod.fst hgetk
    have h2' := congrArg Prod.snd hgetk
    simp only [List.getElem_zipIdx, zero_add] at h1' h2'
    subst h2'; exact h1'
  simp only [pred, decide_eq_true_eq, ← hv'] at hpred
  by_contra hne
  dsimp only [i] at hpred
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := iffBaseRow_mono_disj (c := c) hvi' hlt; omega
  · have := iffBaseRow_mono_disj (c := c) hvi hlt; omega

/-- Helper: counting `{j : Fin C | ∃ u < k, j.val = a + 2 * u + off}` equals `k`. -/
lemma card_arith_fin {C a k off : ℕ} (hk : ∀ u < k, a + 2 * u + off < C) :
    (Finset.univ.filter fun j : Fin C ↦
      ((List.range k).any fun u ↦ decide (j.val = a + 2 * u + off)) = true).card = k := by
  suffices h : (Finset.univ.filter fun j : Fin C ↦
      ((List.range k).any fun u ↦ decide (j.val = a + 2 * u + off)) = true).card =
      (Finset.univ : Finset (Fin k)).card by simpa using h
  refine Finset.card_bij (fun j hj ↦ (⟨(j.val - a - off) / 2, by
    have : ∃ u < k, j.val = a + 2 * u + off := by
      simpa [List.any_eq_true, List.mem_range, decide_eq_true_eq] using
        (Finset.mem_filter.mp hj).2
    rcases this with ⟨u, hu, heq⟩; omega⟩ : Fin k)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 : ∃ u < k, j₁.val = a + 2 * u + off := by
      simpa [List.any_eq_true, List.mem_range, decide_eq_true_eq] using (Finset.mem_filter.mp hj₁).2
    have h2 : ∃ u < k, j₂.val = a + 2 * u + off := by
      simpa [List.any_eq_true, List.mem_range, decide_eq_true_eq] using (Finset.mem_filter.mp hj₂).2
    rcases h1 with ⟨u₁, _, heq1⟩; rcases h2 with ⟨u₂, _, heq2⟩
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro u _
    refine ⟨⟨a + 2 * u.val + off, hk u.val u.isLt⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_range,
      decide_eq_true_eq]
    exact ⟨u.val, u.isLt, by dsimp⟩

/-- Helper: counting `{j : Fin C | ∃ u < r, j.val = 2 * r * b + 2 * u + (if odd then 1 else 0)}`. -/
lemma card_inTooth_fin {C r b : ℕ} (odd : Bool) (hb : 2 * r * (b + 1) ≤ C) :
    (Finset.univ.filter fun j : Fin C ↦ inTooth r b odd j.val = true).card = r := by
  have heq : (Finset.univ.filter fun j : Fin C ↦ inTooth r b odd j.val = true) =
      Finset.univ.filter fun j : Fin C ↦
        ((List.range r).any fun u ↦ decide (j.val = 2 * r * b + 2 * u + if odd then 1 else 0)) =
          true := rfl
  rw [heq]
  have h2r : 2 * r * (b + 1) = 2 * r * b + 2 * r := by ring
  exact card_arith_fin fun u hu ↦ by cases odd <;> simp <;> omega

/-- Helper: counting `{j : Fin C | j.val = x ∨ ∃ u < k, j.val = a + 2 * u + off}` when `x` is
disjoint from the arithmetic progression. -/
lemma card_singleton_or_arith {C x a k off : ℕ}
    (hx : x < C) (hk : ∀ u < k, a + 2 * u + off < C)
    (hdisj : ∀ u < k, x ≠ a + 2 * u + off) :
    (Finset.univ.filter fun j : Fin C ↦
      (decide (j.val = x) || (List.range k).any fun u ↦ decide (j.val = a + 2 * u + off)) =
        true).card =
      1 + k := by
  have hunion : (Finset.univ.filter fun j : Fin C ↦
      (decide (j.val = x) || (List.range k).any fun u ↦ decide (j.val = a + 2 * u + off)) = true) =
      {⟨x, hx⟩} ∪ Finset.univ.filter (fun j : Fin C ↦
        ((List.range k).any fun u ↦ decide (j.val = a + 2 * u + off)) = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
  rw [hunion, Finset.card_union_of_disjoint, Finset.card_singleton, card_arith_fin hk]
  rw [Finset.disjoint_singleton_left]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, not_exists, not_and]
  exact hdisj

/-- Band-wise column-bounds and same-row separation for `reducedTreePred`. -/
lemma reducedTreePred_row_sep {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (_hN : 0 < φ.length) (σ : ℕ → Bool)
    {i j₁ j₂ : ℕ}
    (hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (h1 : reducedTreePred c r φ σ i j₁ = true)
    (h2 : reducedTreePred c r φ σ i j₂ = true)
    (hne : j₁ ≠ j₂) :
    2 ≤ max j₁ j₂ - min j₁ j₂ := by
  set N := φ.length; set M := (varList φ).length
  set cIFF := 2 * r * (3 * N + 2 * M); set c0 := cIFF + 6 * r * N
  have hsep_arith : ∀ (a k off : ℕ),
      ((List.range k).any fun u ↦ decide (j₁ = a + 2 * u + off)) = true →
      ((List.range k).any fun u ↦ decide (j₂ = a + 2 * u + off)) = true →
      2 ≤ max j₁ j₂ - min j₁ j₂ := by
    intro a k off ha hb
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ha hb
    rcases ha with ⟨u₁, _, rfl⟩; rcases hb with ⟨u₂, _, rfl⟩; omega
  have hsep_arith0 : ∀ (a k : ℕ),
      ((List.range k).any fun u ↦ decide (j₁ = a + 2 * u)) = true →
      ((List.range k).any fun u ↦ decide (j₂ = a + 2 * u)) = true →
      2 ≤ max j₁ j₂ - min j₁ j₂ := by
    intro a k ha hb
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ha hb
    rcases ha with ⟨u₁, _, rfl⟩; rcases hb with ⟨u₂, _, rfl⟩; omega
  unfold reducedTreePred at h1 h2
  by_cases hb0 : i < 4 * c
  · simp only [hb0, ↓reduceDIte] at h1 h2
    split_ifs at h1 with hc01
    split_ifs at h2 with hc02
    simp only [decide_eq_true_eq] at h1 h2
    have hval := shuriken1_isValidTreeConfig c r
    have hnk := hval.noKingAdj _ h1 _ h2
    rw [isKingAdj_iff] at hnk
    push Not at hnk
    have hcol := hnk (fun heq ↦ hne (by
      have := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.2.val) heq; dsimp at this; omega))
      (by simp)
    dsimp at hcol; omega
  · by_cases hb1 : i < 4 * c + 9 * φ.length
    · simp only [hb0, hb1, ↓reduceDIte, ↓reduceIte] at h1 h2
      set s := (i - 4 * c) % 9
      by_cases hs0 : s = 0 ∨ s = 3 ∨ s = 6
      · simp only [hs0, ↓reduceIte, inTooth_eq] at h1 h2; exact hsep_arith _ _ _ h1 h2
      · simp only [hs0, ↓reduceIte] at h1 h2
        by_cases hs1 : s = 1
        · simp only [hs1, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
        · simp only [hs1, ↓reduceIte] at h1 h2
          by_cases hs2 : s = 2
          · simp only [hs2, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
          · simp only [hs2, ↓reduceIte] at h1 h2
            by_cases hs4 : s = 4
            · simp only [hs4, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
            · simp only [hs4, ↓reduceIte] at h1 h2
              by_cases hs5 : s = 5
              · simp only [hs5, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
              · simp only [hs5, ↓reduceIte] at h1 h2
                by_cases hs7 : s = 7
                · simp only [hs7, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
                · simp only [hs7, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
    · by_cases hb2 : i < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
      · simp only [hb0, hb1, hb2, ↓reduceDIte, ↓reduceIte] at h1 h2
        set s := (i - (4 * c + 9 * φ.length)) % 6
        by_cases hs0 : s = 0
        · simp only [hs0, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
        · simp only [hs0, ↓reduceIte] at h1 h2
          by_cases hs1 : s = 1
          · simp only [hs1, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
          · simp only [hs1, ↓reduceIte] at h1 h2
            by_cases hs2 : s = 2
            · simp only [hs2, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
            · simp only [hs2, ↓reduceIte] at h1 h2
              by_cases hs3 : s = 3
              · simp only [hs3, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
              · simp only [hs3, ↓reduceIte] at h1 h2
                by_cases hs4 : s = 4
                · simp only [hs4, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
                · simp only [hs4, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
      · simp only [hb0, hb1, hb2, ↓reduceDIte, ↓reduceIte] at h1 h2
        have hidx_lt : i - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
            ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
          have hge : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ i := Nat.le_of_not_lt hb2
          rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc
          zify [hc1, hge] at hi ⊢; linarith
        obtain ⟨vi, hvi, s, hs, hdec⟩ :=
          exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
        have hi_eq : i = iffBaseRow c φ vi + s := by
          simp only [iffBaseRow_eq] at hdec ⊢; omega
        have hown : ((((varList φ).zipIdx).find? fun p ↦
            decide (iffBaseRow c φ p.2 ≤ i ∧
              i < iffBaseRow c φ p.2 + iffGateRowCount c (varCount φ p.1))).map Prod.snd).getD 0 =
            vi := hi_eq ▸ find_iff_owner hvi hs
        rw [hown] at h1 h2
        set a := varCount φ ((varList φ).getD vi 0)
        have ha_pos : 0 < a := by
          dsimp only [a]; rw [List.getD_eq_getElem _ _ hvi]
          exact varCount_pos_of_mem (List.getElem_mem hvi)
        have hsub : i - iffBaseRow c φ vi = s := by omega
        rw [hsub] at h1 h2
        by_cases hs0 : s = 0
        · simp only [hs0, ↓reduceIte] at h1 h2
          cases hval : σ ((varList φ).getD vi 0)
          · simp only [hval, Bool.false_eq_true, ↓reduceIte] at h1 h2
            exact hsep_arith0 _ _ h1 h2
          · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
              List.mem_range] at h1 h2
            have : 2 * r * 1 + 2 * r ≤ 2 * r * (a + 1) := by nlinarith
            rcases h1 with rfl | ⟨u₁, hu₁, rfl⟩ <;> rcases h2 with rfl | ⟨u₂, hu₂, rfl⟩ <;> omega
        · simp only [hs0, ↓reduceIte] at h1 h2
          by_cases hs1 : s = 1
          · simp only [hs1, ↓reduceIte] at h1 h2
            cases hval : σ ((varList φ).getD vi 0)
            · simp only [hval, Bool.false_eq_true, ↓reduceIte] at h1 h2
              exact hsep_arith _ _ _ h1 h2
            · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
                List.mem_range] at h1 h2
              have : 2 * r * 1 + 2 * r ≤ 2 * r * (a + 2) := by nlinarith
              rcases h1 with ⟨u₁, hu₁, rfl⟩ | rfl <;> rcases h2 with ⟨u₂, hu₂, rfl⟩ | rfl <;> omega
          · simp only [hs1, ↓reduceIte] at h1 h2
            by_cases hva : s < a + 2
            · simp only [hva, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
            · simp only [hva, ↓reduceIte] at h1 h2
              by_cases hpa : s = a + 2
              · simp only [hpa, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
              · simp only [hpa, ↓reduceIte] at h1 h2
                by_cases hba : s = a + 3
                · simp only [hba, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
                · simp only [hba, ↓reduceIte] at h1 h2
                  by_cases hu1 : (s - (a + 4)) % (2 * (a + 2)) < a + 1
                  · simp only [hu1, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2
                  · simp only [hu1, ↓reduceIte] at h1 h2
                    by_cases hu2 : (s - (a + 4)) % (2 * (a + 2)) < 2 * a + 3
                    · simp only [hu2, ↓reduceIte] at h1 h2; exact hsep_arith0 _ _ h1 h2
                    · simp only [hu2, ↓reduceIte] at h1 h2; exact hsep_arith _ _ _ h1 h2

/-- Helper: column range bounds for every row of `reducedTreePred`. -/
lemma reducedTreePred_bounds {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool)
    {i j : ℕ} (hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (ht : reducedTreePred c r φ σ i j = true) :
    let N := φ.length; let M := (varList φ).length
    let cIFF := 2 * r * (3 * N + 2 * M); let c0 := cIFF + 6 * r * N
    (i < 4 * c → c0 ≤ j ∧ j < c0 + 4 * r) ∧
    (4 * c ≤ i → i < 4 * c + 9 * N →
      let q := (i - 4 * c) / 9; let s := (i - 4 * c) % 9; let gcol := cIFF + 6 * r * q
      (s = 0 ∨ s = 3 ∨ s = 6 → j + 2 * r < cIFF) ∧
      (s = 1 → gcol ≤ j ∧ j < gcol + 2 * r - 1) ∧
      (s = 2 → gcol + 2 * r ≤ j ∧ j < gcol + 4 * r - 1) ∧
      (s = 4 → gcol + 4 * r ≤ j ∧ j < gcol + 6 * r - 1) ∧
      (s = 5 → gcol + 1 ≤ j ∧ j < gcol + 2 * r) ∧
      (s = 7 → gcol + 2 * r + 1 ≤ j ∧ j < gcol + 4 * r) ∧
      (s = 8 → gcol + 4 * r + 1 ≤ j ∧ j < gcol + 6 * r)) ∧
    (4 * c + 9 * N ≤ i → i < 4 * c + 9 * N + 6 * (c - 1) * N →
      let t := i - (4 * c + 9 * N); let q := (t / 6) % N; let s := t % 6
      let gcol := cIFF + 6 * r * q
      (s = 0 → gcol + 2 * r + 1 ≤ j ∧ j < gcol + 4 * r) ∧
      (s = 1 → gcol + 4 * r + 1 ≤ j ∧ j < gcol + 6 * r) ∧
      (s = 2 → gcol ≤ j ∧ j < gcol + 2 * r - 1) ∧
      (s = 3 → gcol + 2 * r ≤ j ∧ j < gcol + 4 * r - 1) ∧
      (s = 4 → gcol + 4 * r ≤ j ∧ j < gcol + 6 * r - 1) ∧
      (s = 5 → gcol + 1 ≤ j ∧ j < gcol + 2 * r)) ∧
    (4 * c + 9 * N + 6 * (c - 1) * N ≤ i → j + 2 ≤ cIFF + 1) := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  refine ⟨fun h0 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · unfold reducedTreePred at ht; simp only [h0, ↓reduceDIte] at ht
    split_ifs at ht with h; exact h
  · unfold reducedTreePred at ht
    have h0 : ¬ i < 4 * c := by omega
    simp only [h0, h2, ↓reduceDIte, ↓reduceIte] at ht
    set q := (i - 4 * c) / 9; set s := (i - 4 * c) % 9
    have hq : q < φ.length := by omega
    have hspec := clauseSpec_bounds h3 hq
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_,
      fun hs ↦ ?_⟩
    · simp only [hs, ↓reduceIte, inTooth_eq, List.any_eq_true, List.mem_range,
        decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have hb_lt : orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1 (clauseSpec φ q).2.2.1
          (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
          (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s + 1 <
          totalIFFBlocks φ := by
        unfold orChoiceBlock; split_ifs <;> omega
      have h2r_mul : 2 * r * (orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1
          (clauseSpec φ q).2.2.1
          (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
          (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s + 1) +
          2 * r ≤ 2 * r * totalIFFBlocks φ := by nlinarith
      have h2r_eq : 2 * r * (orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1
          (clauseSpec φ q).2.2.1
          (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
          (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s + 1) =
          2 * r * orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1 (clauseSpec φ q).2.2.1
          (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
          (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s + 2 * r := by
        ring
      rw [← totalIFFBlocks_eq h3]; split_ifs <;> omega
    · change s = 1 at hs
      simp only [show ¬(s = 0 ∨ s = 3 ∨ s = 6) by omega, ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 2 at hs
      simp only [show ¬(s = 0 ∨ s = 3 ∨ s = 6) by omega, show s ≠ 1 by omega, ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 4 at hs
      simp only [show ¬(s = 0 ∨ s = 3 ∨ s = 6) by omega, show s ≠ 1 by omega, show s ≠ 2 by omega,
        ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 5 at hs
      simp only [show ¬(s = 0 ∨ s = 3 ∨ s = 6) by omega, show s ≠ 1 by omega, show s ≠ 2 by omega,
        show s ≠ 4 by omega, ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 7 at hs
      simp only [show ¬(s = 0 ∨ s = 3 ∨ s = 6) by omega, show s ≠ 1 by omega, show s ≠ 2 by omega,
        show s ≠ 4 by omega, show s ≠ 5 by omega, ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 8 at hs
      simp only [show ¬(s = 0 ∨ s = 3 ∨ s = 6) by omega, show s ≠ 1 by omega, show s ≠ 2 by omega,
        show s ≠ 4 by omega, show s ≠ 5 by omega, show s ≠ 7 by omega, ↓reduceIte,
        List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
  · unfold reducedTreePred at ht
    have h0 : ¬ i < 4 * c := by omega
    have h1' : ¬ i < 4 * c + 9 * φ.length := by omega
    simp only [h0, h1', h2, ↓reduceDIte, ↓reduceIte] at ht
    set t := i - (4 * c + 9 * φ.length); set s := t % 6
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
    · change s = 0 at hs
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 1 at hs
      simp only [show s ≠ 0 by omega, ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 2 at hs
      simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 3 at hs
      simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 4 at hs
      simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega,
        ↓reduceIte] at ht
      simp only [hs, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
    · change s = 5 at hs
      simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega,
        show s ≠ 4 by omega, ↓reduceIte, List.any_eq_true, List.mem_range,
        decide_eq_true_eq] at ht
      rcases ht with ⟨u, hu, rfl⟩; omega
  · unfold reducedTreePred at ht
    have h0 : ¬ i < 4 * c := by omega
    have h1' : ¬ i < 4 * c + 9 * φ.length := by omega
    have h2' : ¬ i < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length := by omega
    simp only [h0, h1', h2', ↓reduceDIte, ↓reduceIte] at ht
    have hidx_lt : i - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
        ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
      rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; zify [hc1, h1] at hi ⊢; linarith
    obtain ⟨vi, hvi, s, hs, hdec⟩ :=
      exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
    have hi_eq : i = iffBaseRow c φ vi + s := by simp only [iffBaseRow_eq] at hdec ⊢; omega
    have hown := hi_eq ▸ find_iff_owner hvi hs
    rw [hown] at ht
    have hle := gateBlockStart_add_le hvi
    rw [List.getD_eq_getElem _ _ hvi] at ht
    set a := varCount φ ((varList φ)[vi])
    have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
    have h2r_mul : ∀ x y, x < y → 2 * r * x + 2 * r ≤ 2 * r * y := fun x y h ↦ by nlinarith
    have h2r_le : ∀ x, x ≤ a + 2 → 2 * r * gateBlockStart φ vi + 2 * r * x ≤ cIFF := fun x hx ↦ by
      rw [hcIFF_eq]
      calc 2 * r * gateBlockStart φ vi + 2 * r * x
          = 2 * r * (gateBlockStart φ vi + x) := by ring
        _ ≤ 2 * r * totalIFFBlocks φ := Nat.mul_le_mul_left _ (by omega)
    have hsub : i - iffBaseRow c φ vi = s := by omega
    rw [hsub] at ht
    have h1a := h2r_le 1 (by omega)
    have ha2 := h2r_le (a + 2) (le_refl _)
    have ha1 := h2r_le (a + 1) (by omega)
    have hwa : 2 * r * (a + 1) + 2 * r = 2 * r * (a + 2) := by ring
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte] at ht
      cases hval : σ ((varList φ)[vi])
      · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
          decide_eq_true_eq] at ht
        rcases ht with ⟨u, hu, rfl⟩; omega
      · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_range] at ht
        rcases ht with rfl | ⟨u, hu, rfl⟩ <;> omega
    · simp only [hs0, ↓reduceIte] at ht
      by_cases hs1 : s = 1
      · simp only [hs1, ↓reduceIte] at ht
        cases hval : σ ((varList φ)[vi])
        · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
            decide_eq_true_eq] at ht
          rcases ht with ⟨u, hu, rfl⟩; omega
        · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
            List.mem_range] at ht
          rcases ht with ⟨u, hu, rfl⟩ | rfl <;> omega
      · simp only [hs1, ↓reduceIte] at ht
        by_cases hva : s < a + 2
        · simp only [hva, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
          rcases ht with ⟨u, hu, rfl⟩
          have := h2r_le s (by omega)
          have : 2 * r * (s - 1) + 2 * r = 2 * r * s := by
            rw [show 2 * r * s = 2 * r * ((s - 1) + 1) by congr 1; omega]; ring
          split_ifs <;> omega
        · simp only [hva, ↓reduceIte] at ht
          by_cases hpa : s = a + 2
          · simp only [hpa, ↓reduceIte, List.any_eq_true, List.mem_range,
              decide_eq_true_eq] at ht
            rcases ht with ⟨u, hu, rfl⟩; split_ifs <;> omega
          · simp only [hpa, ↓reduceIte] at ht
            by_cases hba : s = a + 3
            · simp only [hba, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq] at ht
              rcases ht with ⟨u, hu, rfl⟩; omega
            · simp only [hba, ↓reduceIte] at ht
              set u' := (s - (a + 4)) % (2 * (a + 2))
              have hu'_lt : u' < 2 * (a + 2) := Nat.mod_lt _ (by omega)
              by_cases hu1 : u' < a + 1
              · simp only [hu1, ↓reduceIte, List.any_eq_true, List.mem_range,
                  decide_eq_true_eq] at ht
                rcases ht with ⟨u, hu, rfl⟩
                have := h2r_le (u' + 2) (by omega)
                have : 2 * r * (u' + 1) + 2 * r = 2 * r * (u' + 2) := by ring
                omega
              · simp only [hu1, ↓reduceIte] at ht
                by_cases hu2 : u' < 2 * a + 3
                · simp only [hu2, ↓reduceIte, List.any_eq_true, List.mem_range,
                    decide_eq_true_eq] at ht
                  rcases ht with ⟨u, hu, rfl⟩
                  have := h2r_le (u' - (a + 1) + 1) (by omega)
                  have : 2 * r * (u' - (a + 1)) + 2 * r = 2 * r * (u' - (a + 1) + 1) := by ring
                  omega
                · simp only [hu2, ↓reduceIte, List.any_eq_true, List.mem_range,
                    decide_eq_true_eq] at ht
                  rcases ht with ⟨u, hu, rfl⟩; omega

/-- Adjacent-row non-adjacency for `reducedTreePred`. -/
lemma reducedTreePred_adj_sep {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool)
    {i j₁ j₂ : ℕ}
    (hi : i + 1 < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (h1 : reducedTreePred c r φ σ i j₁ = true)
    (h2 : reducedTreePred c r φ σ (i + 1) j₂ = true) :
    2 ≤ max j₁ j₂ - min j₁ j₂ := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hb1 := reducedTreePred_bounds hc hr h3 hN σ (by omega) h1
  have hb2 := reducedTreePred_bounds hc hr h3 hN σ hi h2
  by_cases h0 : i + 1 < 4 * c
  · -- Both in Band 0 (`shuriken1`)
    unfold reducedTreePred at h1 h2
    simp only [show i < 4 * c by omega, h0, ↓reduceDIte] at h1 h2
    split_ifs at h1 with hc01
    split_ifs at h2 with hc02
    simp only [decide_eq_true_eq] at h1 h2
    have hnk := (shuriken1_isValidTreeConfig c r).noKingAdj _ h1 _ h2
    rw [isKingAdj_iff] at hnk
    by_contra hlt
    apply hnk
    refine ⟨fun heq ↦ by
      have := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) heq; dsimp at this; omega,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · by_cases h0b : i < 4 * c
    · -- Band 0 (`i = 4c - 1`, cols `≥ c0`) vs Band 1 (`i + 1 = 4c`, `q = 0, s = 0`, cols `< cIFF`)
      have hleft := (hb2.2.1 (by omega) (by omega)).1 (Or.inl (by omega))
      have hright := hb1.1 h0b
      omega
    · by_cases h1b : i + 1 < 4 * c + 9 * φ.length
      · -- Both in Band 1
        set q₁ := (i - 4 * c) / 9; set s₁ := (i - 4 * c) % 9
        set q₂ := (i + 1 - 4 * c) / 9; set s₂ := (i + 1 - 4 * c) % 9
        have h1_b := hb1.2.1 (by omega) (by omega)
        have h2_b := hb2.2.1 (by omega) h1b
        by_cases hs8 : s₁ = 8
        · have hs20 : s₂ = 0 := by omega
          have := h1_b.2.2.2.2.2.2 hs8
          have := h2_b.1 (Or.inl hs20)
          omega
        · have hqq : q₂ = q₁ := by omega
          have hs2 : s₂ = s₁ + 1 := by omega
          have hs_cases : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 ∨ s₁ = 3 ∨ s₁ = 4 ∨ s₁ = 5 ∨ s₁ = 6 ∨
            s₁ = 7 := by omega
          rcases hs_cases with hs | hs | hs | hs | hs | hs | hs | hs
          · have := h1_b.1 (Or.inl hs); have := h2_b.2.1 (by omega); omega
          · have := h1_b.2.1 hs; have := h2_b.2.2.1 (by omega); rw [hqq] at this; omega
          · have := h1_b.2.2.1 hs; have := h2_b.1 (Or.inr (Or.inl (by omega))); omega
          · have := h1_b.1 (Or.inr (Or.inl hs)); have := h2_b.2.2.2.1 (by omega); omega
          · have := h1_b.2.2.2.1 hs; have := h2_b.2.2.2.2.1 (by omega); rw [hqq] at this; omega
          · have := h1_b.2.2.2.2.1 hs; have := h2_b.1 (Or.inr (Or.inr (by omega))); omega
          · have := h1_b.1 (Or.inr (Or.inr hs)); have := h2_b.2.2.2.2.2.1 (by omega); omega
          · have := h1_b.2.2.2.2.2.1 hs; have := h2_b.2.2.2.2.2.2 (by omega)
            rw [hqq] at this; omega
      · by_cases h1c : i < 4 * c + 9 * φ.length
        · -- Band 1 last row (`q = N - 1, s = 8`) vs Band 2 (`d = 0, q = 0, s = 0`) or Band 3
          have h1_b := (hb1.2.1 (by omega) h1c).2.2.2.2.2.2 (by omega)
          by_cases hc1 : c = 1
          · have h2_b := hb2.2.2.2 (by rw [hc1]; omega); omega
          · have h2_b := (hb2.2.2.1 (by omega) (by
              have : 1 ≤ c - 1 := by omega
              have : 6 * φ.length ≤ 6 * (c - 1) * φ.length := by nlinarith
              omega)).1 (by omega)
            have hq20 : ((i + 1 - (4 * c + 9 * φ.length)) / 6) % φ.length = 0 := by
              have : i + 1 - (4 * c + 9 * φ.length) = 0 := by omega
              simp [this]
            rw [hq20] at h2_b
            have hq1 : (i - 4 * c) / 9 = φ.length - 1 := by omega
            rw [hq1] at h1_b
            by_cases hN1 : φ.length = 1
            · rw [show φ.length - 1 = 0 by omega] at h1_b; omega
            · have : 1 ≤ φ.length - 1 := by omega
              have : cIFF + 6 * r ≤ cIFF + 6 * r * (φ.length - 1) := by
                have := Nat.mul_le_mul_left (6 * r) this; omega
              omega
        · by_cases h2b : i + 1 < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
          · -- Both in Band 2
            set t₁ := i - (4 * c + 9 * φ.length); set s₁ := t₁ % 6; set q₁ := (t₁ / 6) % φ.length
            set t₂ := i + 1 - (4 * c + 9 * φ.length); set s₂ := t₂ % 6
            set q₂ := (t₂ / 6) % φ.length
            have h1_b := hb1.2.2.1 (by omega) (by omega)
            have h2_b := hb2.2.2.1 (by omega) h2b
            by_cases hs5 : s₁ = 5
            · have hs20 : s₂ = 0 := by omega
              have h1_5 := h1_b.2.2.2.2.2 hs5
              have h2_0 := h2_b.1 hs20
              have hdiv : t₂ / 6 = t₁ / 6 + 1 := by omega
              by_cases hq_last : q₁ = φ.length - 1
              · have hq20 : q₂ = 0 := by
                  change (t₂ / 6) % φ.length = 0
                  rw [hdiv, show t₁ / 6 = (t₁ / 6 / φ.length) * φ.length + (φ.length - 1) by
                    have := Nat.div_add_mod (t₁ / 6) φ.length; rw [Nat.mul_comm] at this
                    dsimp [q₁] at hq_last; omega]
                  rw [show (t₁ / 6 / φ.length) * φ.length + (φ.length - 1) + 1 =
                      (t₁ / 6 / φ.length + 1) * φ.length by rw [Nat.succ_mul]; omega]
                  exact Nat.mul_mod_left _ _
                dsimp only [q₁, q₂, t₁, t₂] at hq_last hq20
                rw [hq_last] at h1_5; rw [hq20] at h2_0
                by_cases hN1 : φ.length = 1
                · rw [show φ.length - 1 = 0 by omega] at h1_5; omega
                · have : cIFF + 6 * r ≤ cIFF + 6 * r * (φ.length - 1) := by
                    have := Nat.mul_le_mul_left (6 * r) (show 1 ≤ φ.length - 1 by omega); omega
                  omega
              · have hq2 : q₂ = q₁ + 1 := by
                  have hq1_lt : q₁ < φ.length := Nat.mod_lt _ hN
                  change (t₂ / 6) % φ.length = q₁ + 1
                  rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < φ.length by omega),
                    Nat.mod_eq_of_lt (by omega)]
                dsimp only [q₁, q₂, t₁, t₂] at hq2
                rw [hq2] at h2_0
                have h6r : cIFF + 6 * r * ((i - (4 * c + 9 * φ.length)) / 6 % φ.length) + 6 * r =
                    cIFF + 6 * r * ((i - (4 * c + 9 * φ.length)) / 6 % φ.length + 1) := by ring
                omega
            · have hqq : q₂ = q₁ := by
                change (t₂ / 6) % φ.length = (t₁ / 6) % φ.length
                rw [show t₂ / 6 = t₁ / 6 by omega]
              have hs2 : s₂ = s₁ + 1 := by omega
              dsimp only [q₁, q₂, t₁, t₂] at hqq
              have hs_cases : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 ∨ s₁ = 3 ∨ s₁ = 4 := by omega
              rcases hs_cases with hs | hs | hs | hs | hs
              · have := h1_b.1 hs; have := h2_b.2.1 (by omega); rw [hqq] at this; omega
              · have := h1_b.2.1 hs; have := h2_b.2.2.1 (by omega); rw [hqq] at this; omega
              · have := h1_b.2.2.1 hs; have := h2_b.2.2.2.1 (by omega); rw [hqq] at this; omega
              · have := h1_b.2.2.2.1 hs; have := h2_b.2.2.2.2.1 (by omega); rw [hqq] at this; omega
              · have := h1_b.2.2.2.2.1 hs; have := h2_b.2.2.2.2.2 (by omega)
                rw [hqq] at this; omega
          · by_cases h2c : i < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
            · -- Band 2 last row (`s = 5`, cols `≥ cIFF + 1`) vs Band 3 (`j₂ + 2 ≤ cIFF + 1`)
              have hs5 : (i - (4 * c + 9 * φ.length)) % 6 = 5 := by
                have heq : i + 1 = 4 * c + 9 * φ.length + 6 * ((c - 1) * φ.length) := by
                  rw [← Nat.mul_assoc]; omega
                have hpos : 0 < (c - 1) * φ.length := by
                  by_contra h0'; push Not at h0'
                  have : (c - 1) * φ.length = 0 := Nat.le_zero.mp h0'
                  rw [Nat.mul_assoc, this] at h2c; omega
                omega
              have h1_5 := (hb1.2.2.1 (by omega) h2c).2.2.2.2.2 hs5
              have h2_3 := hb2.2.2.2 (by omega)
              omega
            · -- Both in Band 3!
              clear hb1 hb2
              have hge1 : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ i :=
                Nat.le_of_not_lt h2c
              have hidx1 : i - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
                  ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
                rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc
                zify [hc1, hge1] at hi ⊢; linarith
              have hidx2 : i + 1 - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
                  ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
                have hge2 : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ i + 1 := by omega
                rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc
                zify [hc1, hge2] at hi ⊢; linarith
              obtain ⟨vi₁, hvi₁, s₁, hs₁, hdec₁⟩ :=
                exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx1
              obtain ⟨vi₂, hvi₂, s₂, hs₂, hdec₂⟩ :=
                exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx2
              have hi₁ : i = iffBaseRow c φ vi₁ + s₁ := by
                simp only [iffBaseRow_eq] at hdec₁ ⊢; omega
              have hi₂ : i + 1 = iffBaseRow c φ vi₂ + s₂ := by
                simp only [iffBaseRow_eq] at hdec₂ ⊢; omega
              have hown₁ := hi₁ ▸ find_iff_owner hvi₁ hs₁
              have hown₂ := hi₂ ▸ find_iff_owner hvi₂ hs₂
              unfold reducedTreePred at h1 h2
              simp only [show ¬ i < 4 * c by omega, show ¬ i < 4 * c + 9 * φ.length by omega, h2c,
                ↓reduceDIte, ↓reduceIte] at h1
              simp only [show ¬ i + 1 < 4 * c by omega,
                show ¬ i + 1 < 4 * c + 9 * φ.length by omega, h2b, ↓reduceDIte, ↓reduceIte] at h2
              rw [hown₁] at h1; rw [hown₂] at h2
              rw [List.getD_eq_getElem _ _ hvi₁] at h1
              rw [List.getD_eq_getElem _ _ hvi₂] at h2
              set a₁ := varCount φ ((varList φ)[vi₁])
              have ha₁ : 0 < a₁ := varCount_pos_of_mem (List.getElem_mem hvi₁)
              have h2r_mul : ∀ x y, x < y → 2 * r * x + 2 * r ≤ 2 * r * y := fun x y h ↦
                calc 2 * r * x + 2 * r = 2 * r * (x + 1) := by ring
                  _ ≤ 2 * r * y := Nat.mul_le_mul_left _ (by omega)
              clear hown₁ hown₂ hdec₁ hdec₂ hidx1 hidx2 hge1
              set gcol₁ := 2 * r * gateBlockStart φ vi₁
              set gcol₂ := 2 * r * gateBlockStart φ vi₂
              by_cases hsame : vi₁ = vi₂
              · subst hsame
                have hs_eq : s₂ = s₁ + 1 := by omega
                have hsub1 : i - iffBaseRow c φ vi₁ = s₁ := by omega
                have hsub2 : i + 1 - iffBaseRow c φ vi₁ = s₁ + 1 := by omega
                rw [hsub1] at h1; rw [hsub2] at h2
                rw [show varCount φ ((varList φ)[vi₁]) = a₁ from rfl] at h2
                have hgcol_eq : gcol₂ = gcol₁ := rfl
                rw [hgcol_eq] at h2
                -- Dispatch on `s₁` within gate `vi₁`:
                by_cases h0s : s₁ = 0
                · subst h0s
                  simp only [↓reduceIte] at h1
                  simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h2
                  have h1a := h2r_mul 1 (a₁ + 1) (by omega)
                  have ha12_eq : 2 * r * (a₁ + 1) + 2 * r = 2 * r * (a₁ + 2) := by ring
                  cases hval : σ ((varList φ)[vi₁])
                  · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
                      List.mem_range, decide_eq_true_eq] at h1 h2
                    rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩; omega
                  · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
                      List.any_eq_true, List.mem_range] at h1 h2
                    rcases h1 with rfl | ⟨u₁, hu₁, rfl⟩ <;>
                      rcases h2 with ⟨u₂, hu₂, rfl⟩ | rfl <;> omega
                · by_cases h1s : s₁ = 1
                  · subst h1s
                    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1
                    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
                      show 2 < a₁ + 2 by omega, ↓reduceIte] at h2
                    have h1a : 2 * r * 1 + 4 * r ≤ 2 * r * (a₁ + 2) :=
                      calc 2 * r * 1 + 4 * r = 2 * r * 3 := by ring
                        _ ≤ 2 * r * (a₁ + 2) := Nat.mul_le_mul_left _ (by omega)
                    cases hval : σ ((varList φ)[vi₁])
                    · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
                        List.mem_range, decide_eq_true_eq] at h1 h2
                      rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩; omega
                    · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
                        List.any_eq_true, List.mem_range] at h1 h2
                      rcases h1 with ⟨u₁, hu₁, rfl⟩ | rfl <;>
                        rcases h2 with ⟨u₂, hu₂, rfl⟩ <;> omega
                  · by_cases hvs : s₁ + 1 < a₁ + 2
                    · simp only [h0s, h1s, show s₁ < a₁ + 2 by omega, ↓reduceIte] at h1
                      simp only [show s₁ + 1 ≠ 0 by omega, show s₁ + 1 ≠ 1 by omega, hvs,
                        ↓reduceIte] at h2
                      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h1 h2
                      rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩
                      have hstep : 2 * r * (s₁ - 1) + 2 * r = 2 * r * s₁ := by
                        rw [show 2 * r * s₁ = 2 * r * ((s₁ - 1) + 1) by congr 1; omega]; ring
                      simp only [Nat.add_sub_cancel]
                      cases σ ((varList φ)[vi₁]) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                        omega
                    · by_cases hvs2 : s₁ < a₁ + 2
                      · have hs_a1 : s₁ = a₁ + 1 := by omega
                        subst hs_a1
                        simp only [h0s, h1s, show a₁ + 1 < a₁ + 2 by omega, ↓reduceIte] at h1
                        simp only [show a₁ + 2 ≠ 0 by omega, show a₁ + 2 ≠ 1 by omega,
                          show ¬ a₁ + 2 < a₁ + 2 by omega, ↓reduceIte] at h2
                        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h1 h2
                        rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩
                        have hstep : 2 * r * a₁ + 2 * r = 2 * r * (a₁ + 1) := by ring
                        simp only [show a₁ + 1 - 1 = a₁ by omega]
                        cases σ ((varList φ)[vi₁]) <;>
                          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
                      · by_cases hps : s₁ = a₁ + 2
                        · subst hps
                          simp only [h0s, h1s, hvs2, ↓reduceIte] at h1
                          simp only [show a₁ + 3 ≠ 0 by omega, show a₁ + 3 ≠ 1 by omega,
                            show ¬ a₁ + 3 < a₁ + 2 by omega, show a₁ + 3 ≠ a₁ + 2 by omega,
                            ↓reduceIte] at h2
                          simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h1 h2
                          rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩
                          have h1a := h2r_mul 1 (a₁ + 1) (by omega)
                          cases σ ((varList φ)[vi₁]) <;>
                            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
                        · by_cases hbls : s₁ = a₁ + 3
                          · subst hbls
                            simp only [h0s, h1s, hvs2, hps, ↓reduceIte] at h1
                            simp only [show a₁ + 4 ≠ 0 by omega, show a₁ + 4 ≠ 1 by omega,
                              show ¬ a₁ + 4 < a₁ + 2 by omega, show a₁ + 4 ≠ a₁ + 2 by omega,
                              show a₁ + 4 ≠ a₁ + 3 by omega, Nat.sub_self, Nat.zero_mod,
                              show 0 < a₁ + 1 by omega, ↓reduceIte] at h2
                            simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h1 h2
                            rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩; omega
                          · -- Both in filler rows of gate `vi₁`
                            set K := 2 * (a₁ + 2)
                            set u₁ := (s₁ - (a₁ + 4)) % K
                            set u₂ := (s₁ + 1 - (a₁ + 4)) % K
                            have hu₁ : u₁ < K := Nat.mod_lt _ (by omega)
                            have hu₂ : u₂ < K := Nat.mod_lt _ (by omega)
                            simp only [h0s, h1s, hvs2, hps, hbls, ↓reduceIte] at h1
                            simp only [show s₁ + 1 ≠ 0 by omega, show s₁ + 1 ≠ 1 by omega,
                              show ¬ s₁ + 1 < a₁ + 2 by omega, show s₁ + 1 ≠ a₁ + 2 by omega,
                              show s₁ + 1 ≠ a₁ + 3 by omega, ↓reduceIte] at h2
                            change (if u₁ < a₁ + 1 then _ else if u₁ < 2 * a₁ + 3 then _ else _) =
                              true at h1
                            change (if u₂ < a₁ + 1 then _ else if u₂ < 2 * a₁ + 3 then _ else _) =
                              true at h2
                            by_cases hlast : u₁ = 2 * a₁ + 3
                            · have hu20 : u₂ = 0 := by
                                change (s₁ + 1 - (a₁ + 4)) % K = 0
                                rw [show s₁ + 1 - (a₁ + 4) = (s₁ - (a₁ + 4)) + 1 by omega]
                                rw [Nat.add_mod, show (s₁ - (a₁ + 4)) % K = 2 * a₁ + 3 from hlast,
                                  Nat.mod_eq_of_lt (show 1 < K by omega)]
                                simp [K, show 2 * a₁ + 3 + 1 = 2 * (a₁ + 2) by omega]
                              simp only [hlast, show ¬ 2 * a₁ + 3 < a₁ + 1 by omega,
                                show ¬ 2 * a₁ + 3 < 2 * a₁ + 3 by omega, ↓reduceIte] at h1
                              simp only [hu20, show 0 < a₁ + 1 by omega, ↓reduceIte] at h2
                              simp only [List.any_eq_true, List.mem_range,
                                decide_eq_true_eq] at h1 h2
                              rcases h1 with ⟨w₁, hw₁, rfl⟩; rcases h2 with ⟨w₂, hw₂, rfl⟩; omega
                            · have hu2_eq : u₂ = u₁ + 1 := by
                                change (s₁ + 1 - (a₁ + 4)) % K = u₁ + 1
                                rw [show s₁ + 1 - (a₁ + 4) = (s₁ - (a₁ + 4)) + 1 by omega,
                                  Nat.add_mod, Nat.mod_eq_of_lt (show 1 < K by omega),
                                  Nat.mod_eq_of_lt (by omega)]
                              rw [hu2_eq] at h2
                              by_cases hu1_a : u₁ + 1 < a₁ + 1
                              · simp only [show u₁ < a₁ + 1 by omega, ↓reduceIte] at h1
                                simp only [hu1_a, ↓reduceIte] at h2
                                simp only [List.any_eq_true, List.mem_range,
                                  decide_eq_true_eq] at h1 h2
                                rcases h1 with ⟨w₁, hw₁, rfl⟩; rcases h2 with ⟨w₂, hw₂, rfl⟩
                                have : 2 * r * (u₁ + 1 + 1) = 2 * r * (u₁ + 1) + 2 * r := by ring
                                omega
                              · by_cases hu1_b : u₁ < a₁ + 1
                                · simp only [hu1_b, ↓reduceIte] at h1
                                  simp only [hu1_a, show u₁ + 1 < 2 * a₁ + 3 by omega,
                                    ↓reduceIte] at h2
                                  simp only [List.any_eq_true, List.mem_range,
                                    decide_eq_true_eq] at h1 h2
                                  rcases h1 with ⟨w₁, hw₁, rfl⟩; rcases h2 with ⟨w₂, hw₂, rfl⟩
                                  have : u₁ + 1 - (a₁ + 1) = 0 := by omega
                                  rw [this]; have := h2r_mul 1 (u₁ + 1) (by omega); omega
                                · by_cases hu1_c : u₁ + 1 < 2 * a₁ + 3
                                  · simp only [hu1_b, show u₁ < 2 * a₁ + 3 by omega,
                                      ↓reduceIte] at h1
                                    simp only [hu1_a, hu1_c, ↓reduceIte] at h2
                                    simp only [List.any_eq_true, List.mem_range,
                                      decide_eq_true_eq] at h1 h2
                                    rcases h1 with ⟨w₁, hw₁, rfl⟩; rcases h2 with ⟨w₂, hw₂, rfl⟩
                                    have hsub_u : u₁ + 1 - (a₁ + 1) = u₁ - (a₁ + 1) + 1 := by omega
                                    have hstep : 2 * r * (u₁ - (a₁ + 1) + 1) =
                                        2 * r * (u₁ - (a₁ + 1)) + 2 * r := by ring
                                    rw [hsub_u]; omega
                                  · simp only [hu1_b, show u₁ < 2 * a₁ + 3 by omega,
                                      ↓reduceIte] at h1
                                    simp only [hu1_a, hu1_c, ↓reduceIte] at h2
                                    simp only [List.any_eq_true, List.mem_range,
                                      decide_eq_true_eq] at h1 h2
                                    rcases h1 with ⟨w₁, hw₁, rfl⟩; rcases h2 with ⟨w₂, hw₂, rfl⟩
                                    have hsub_u : u₁ - (a₁ + 1) = a₁ + 1 := by omega
                                    have := h2r_mul 1 (a₁ + 1) (by omega)
                                    rw [hsub_u]; omega
              · -- Gate transition: `vi₂ = vi₁ + 1`, `s₁ = iffGateRowCount c a₁ - 1`, `s₂ = 0`!
                have hvi_step : vi₁ < vi₂ := by
                  by_contra hge
                  have hlt : vi₂ < vi₁ := by omega
                  have hdisj := iffBaseRow_mono_disj (c := c) hvi₂ hlt
                  omega
                have hgap_col : gateBlockStart φ vi₁ + (a₁ + 2) ≤ gateBlockStart φ vi₂ := by
                  have := gateBlockStart_mono_disj hvi₁ hvi₂ hvi_step; omega
                have hgap_gcol : gcol₁ + 2 * r * (a₁ + 2) ≤ gcol₂ := by
                  dsimp [gcol₁, gcol₂]
                  calc 2 * r * gateBlockStart φ vi₁ + 2 * r * (a₁ + 2)
                      = 2 * r * (gateBlockStart φ vi₁ + (a₁ + 2)) := by ring
                    _ ≤ 2 * r * gateBlockStart φ vi₂ := Nat.mul_le_mul_left _ hgap_col
                have hdisj12 : iffBaseRow c φ vi₁ + iffGateRowCount c a₁ ≤ iffBaseRow c φ vi₂ :=
                  iffBaseRow_mono_disj (c := c) hvi₁ hvi_step
                have hs20 : s₂ = 0 := by omega
                have hs1_last : s₁ = iffGateRowCount c a₁ - 1 := by omega
                have hsub1 : i - iffBaseRow c φ vi₁ = s₁ := by omega
                have hsub2 : i + 1 - iffBaseRow c φ vi₂ = 0 := by omega
                rw [hsub1] at h1; rw [hsub2] at h2
                -- Row `s₁` is either `a₁ + 3` (`c = 1`, `Even(0)`) or filler `Odd(0)` (`c > 1`);
                -- both `< gcol₁ + 2r`!
                have hj1_lt : j₁ < gcol₁ + 2 * r := by
                  by_cases hc1 : c = 1
                  · have hs1_eq : s₁ = a₁ + 3 := by
                      rw [hs1_last, hc1]; simp only [iffGateRowCount_eq]; simp
                    rw [hs1_eq] at h1
                    simp only [show a₁ + 3 ≠ 0 by omega, show a₁ + 3 ≠ 1 by omega,
                      show ¬ a₁ + 3 < a₁ + 2 by omega, show a₁ + 3 ≠ a₁ + 2 by omega, ↓reduceIte,
                      List.any_eq_true, List.mem_range, decide_eq_true_eq] at h1
                    rcases h1 with ⟨w, hw, rfl⟩; omega
                  · have hpos : 2 * (a₁ + 2) ≤ (c - 1) * (2 * (a₁ + 2)) :=
                      Nat.le_mul_of_pos_left _ (by omega)
                    have hs1_ge : a₁ + 4 ≤ s₁ := by
                      rw [hs1_last]; simp only [iffGateRowCount_eq]; omega
                    have hu_last : (s₁ - (a₁ + 4)) % (2 * (a₁ + 2)) = 2 * a₁ + 3 := by
                      have : s₁ - (a₁ + 4) + 1 = (c - 1) * (2 * (a₁ + 2)) := by
                        rw [hs1_last]; simp only [iffGateRowCount_eq]; omega
                      have hsub_c : s₁ - (a₁ + 4) = (c - 2) * (2 * (a₁ + 2)) + (2 * a₁ + 3) := by
                        have : (c - 1) * (2 * (a₁ + 2)) =
                          (c - 2) * (2 * (a₁ + 2)) + 2 * (a₁ + 2) := by
                          conv_lhs => rw [show c - 1 = (c - 2) + 1 by omega, Nat.succ_mul]
                        omega
                      rw [hsub_c, Nat.mul_comm (c - 2) _, Nat.mul_add_mod,
                        Nat.mod_eq_of_lt (by omega)]
                    simp only [show s₁ ≠ 0 by omega, show s₁ ≠ 1 by omega,
                      show ¬ s₁ < a₁ + 2 by omega, show s₁ ≠ a₁ + 2 by omega,
                      show s₁ ≠ a₁ + 3 by omega, ↓reduceIte] at h1
                    rw [hu_last] at h1
                    simp only [show ¬ 2 * a₁ + 3 < a₁ + 1 by omega,
                      show ¬ 2 * a₁ + 3 < 2 * a₁ + 3 by omega, ↓reduceIte, List.any_eq_true,
                      List.mem_range, decide_eq_true_eq] at h1
                    rcases h1 with ⟨w, hw, rfl⟩; omega
                -- And `j₂ ≥ gcol₂ + (2 * r - 1)` (actually `≥ gcol₂` with `gcol₁ + 6r ≤ gcol₂`!)
                have hj2_ge : gcol₂ ≤ j₂ := by
                  simp only [↓reduceIte] at h2
                  split_ifs at h2
                  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
                      List.mem_range] at h2
                    rcases h2 with rfl | ⟨u, hu, rfl⟩ <;> omega
                  · simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h2
                    rcases h2 with ⟨u, hu, rfl⟩; omega
                have hgap2 : 2 * r * 1 + 2 * r ≤ 2 * r * (a₁ + 2) := h2r_mul 1 (a₁ + 2) (by omega)
                omega


end Papers.arxiv_2411_02251
