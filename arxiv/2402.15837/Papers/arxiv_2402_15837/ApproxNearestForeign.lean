module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.LSO
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O_ε(n log n)` Approximate Nearest Foreign Neighbor (Lemma 2 / `lem-anfn`)

This module proves **Lemma 2 (`lem-anfn`, `main.tex:222-240`)** completely unconditionally under
standard Lean axioms for any fixed dimension `d` and any `L_p`-norm (`1 ≤ p ≤ ∞`), including the
Euclidean norm `p = 2`.

Combining `lso_betweenness` from `LSO.lean` with `Cslib`'s `TimeM.mergeSort` (`O(n log n)`) and
forward/backward `(last1, last2)` linear scans yields a `(1 + ε)`-approximate nearest foreign
neighbor for every point in `O_{d,ε}(n log n)` time.

## Main definitions

- `lsoPassCount`, `anfnConst`: explicit `O_{d,ε}(1)` constants depending only on `d` and `ε`.
- `approxNearestForeignAlgo`: the `O_{d,ε}(n log n)` algorithm in `TimeM ℕ`.

## Main results

- `approxNearestForeignAlgo_spec` (**Lemma 2 / `lem-anfn`, `main.tex:222-240`**): correctness and
  `O_{d,ε}(n log n)` time bound for computing `(1 + ε)`-approximate nearest foreign neighbors.
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal
open Cslib.Algorithms.Lean

/-! ### Rescaling to `[0, 1/2)^d` -/

/-- Pure rescaling of an indexed point set into `[0, 1/2)^d` via coordinate-wise min/max. -/
private noncomputable def rescalePts {d : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) : (Fin I.size → LpPoint d p) × ℝ :=
  let mins : Fin d → ℝ := fun k =>
    if h : (Finset.univ : Finset (Fin I.size)).Nonempty then
      Finset.univ.inf' h (fun i => I.pt i k)
    else 0
  let maxs : Fin d → ℝ := fun k =>
    if h : (Finset.univ : Finset (Fin I.size)).Nonempty then
      Finset.univ.sup' h (fun i => I.pt i k)
    else 0
  let span : ℝ :=
    if hd : (Finset.univ : Finset (Fin d)).Nonempty then
      Finset.univ.sup' hd (fun k => maxs k - mins k)
    else 0
  let L : ℝ := 2 * span + 1
  (fun i => WithLp.toLp p fun k => (I.pt i k - mins k) / L, L)

private theorem rescalePts_spec {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}
    (I : IndexedPointSet d p C) :
    let pts' := (rescalePts I).1
    let L := (rescalePts I).2
    0 < L ∧
    (∀ i : Fin I.size, ∀ k : Fin d, 0 ≤ pts' i k ∧ pts' i k < 1 / 2) ∧
    (∀ i j : Fin I.size, dist (pts' i) (pts' j) = dist (I.pt i) (I.pt j) / L) := by
  let mins : Fin d → ℝ := fun k =>
    if h : (Finset.univ : Finset (Fin I.size)).Nonempty then
      Finset.univ.inf' h (fun i => I.pt i k)
    else 0
  let maxs : Fin d → ℝ := fun k =>
    if h : (Finset.univ : Finset (Fin I.size)).Nonempty then
      Finset.univ.sup' h (fun i => I.pt i k)
    else 0
  let span : ℝ :=
    if hd : (Finset.univ : Finset (Fin d)).Nonempty then
      Finset.univ.sup' hd (fun k => maxs k - mins k)
    else 0
  have hmins_le_maxs : ∀ k : Fin d, mins k ≤ maxs k := by
    intro k
    by_cases h : (Finset.univ : Finset (Fin I.size)).Nonempty
    · obtain ⟨i, hi⟩ := id h
      simp only [mins, maxs, dite_eq_left h]
      exact (Finset.inf'_le (fun j => I.pt j k) hi).trans (Finset.le_sup' (fun j => I.pt j k) hi)
    · simp [mins, maxs, dite_eq_right h]
  have hspan_nonneg : 0 ≤ span := by
    by_cases hd : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨k, hk⟩ := id hd
      simp only [span, dite_eq_left hd]
      have h1 : 0 ≤ maxs k - mins k := sub_nonneg.mpr (hmins_le_maxs k)
      have h2 := Finset.le_sup' (f := fun j => maxs j - mins j) hk
      linarith
    · simp [span, dite_eq_right hd]
  let L : ℝ := 2 * span + 1
  have hL_pos : 0 < L := by linarith
  refine ⟨hL_pos, ?_, ?_⟩
  · intro i k
    have hne : (Finset.univ : Finset (Fin I.size)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hd : (Finset.univ : Finset (Fin d)).Nonempty := ⟨k, Finset.mem_univ k⟩
    have hmin_le : mins k ≤ I.pt i k := by
      simp only [mins, dite_eq_left hne]
      exact Finset.inf'_le (fun j => I.pt j k) (Finset.mem_univ i)
    have hle_max : I.pt i k ≤ maxs k := by
      simp only [maxs, dite_eq_left hne]
      exact Finset.le_sup' (fun j => I.pt j k) (Finset.mem_univ i)
    have hle_span : maxs k - mins k ≤ span := by
      simp only [span, dite_eq_left hd]
      exact Finset.le_sup' (f := fun j => maxs j - mins j) (Finset.mem_univ k)
    change 0 ≤ (I.pt i k - mins k) / L ∧ (I.pt i k - mins k) / L < 1 / 2
    constructor
    · exact div_nonneg (by linarith) hL_pos.le
    · rw [div_lt_iff₀ hL_pos]
      change I.pt i k - mins k < 1 / 2 * (2 * span + 1)
      linarith
  · intro i j
    change dist (WithLp.toLp p fun k => (I.pt i k - mins k) / L)
        (WithLp.toLp p fun k => (I.pt j k - mins k) / L) = dist (I.pt i) (I.pt j) / L
    have hsub : (WithLp.toLp p fun k => (I.pt i k - mins k) / L) -
        (WithLp.toLp p fun k => (I.pt j k - mins k) / L) =
        L⁻¹ • (I.pt i - I.pt j) := by
      ext k
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (I.pt i k - mins k) / L - (I.pt j k - mins k) / L = L⁻¹ * (I.pt i k - I.pt j k)
      ring
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL_pos), div_eq_inv_mul]

/-! ### LSO linear order on `Fin n` -/

/-- Wrapper indexing `Fin n` ordered by LSO parameter `ι` on rescaled points. -/
private structure LSOIdx {d n t : ℕ} (pts : Fin n → Fin d → ℝ) (ι : LSOParam d t) where
  val : Fin n

private def lsoIdxLe {d n t : ℕ} (pts : Fin n → Fin d → ℝ) (ι : LSOParam d t)
    (a b : LSOIdx pts ι) : Prop :=
  let sh (i : Fin n) : Fin d → ℝ := fun k => pts i k + shiftVal (ι.1 k)
  let α : Fin d → ℕ := fun k => (ι.2.2.1 k).1
  let β : Fin d → ℕ := fun k => (ι.2.2.2 k).1
  lsoLt t ι.2.1 α β (sh a.val) (sh b.val) ∨ a.val = b.val

@[instance_reducible]
private noncomputable def lsoIdxLinearOrder {d n t : ℕ} (ht : 0 < t)
    (pts : Fin n → Fin d → ℝ) (hnonneg : ∀ i k, 0 ≤ pts i k)
    (hinj : Function.Injective pts) (ι : LSOParam d t) :
    LinearOrder (LSOIdx pts ι) := by
  classical
  let sh (i : Fin n) : Fin d → ℝ := fun k => pts i k + shiftVal (ι.1 k)
  let α : Fin d → ℕ := fun k => (ι.2.2.1 k).1
  let β : Fin d → ℕ := fun k => (ι.2.2.2 k).1
  have hsh_nonneg : ∀ i k, 0 ≤ sh i k := fun i k => by
    exact add_nonneg (hnonneg i k) (shiftVal_nonneg (ι.1 k))
  have hsh_inj : Function.Injective sh := by
    intro i j hij
    apply hinj
    funext k
    have := congrFun hij k
    simp only [sh] at this
    linarith
  exact
    { le := lsoIdxLe pts ι
      lt := fun a b => lsoLt t ι.2.1 α β (sh a.val) (sh b.val)
      le_refl := fun _ => Or.inr rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
        · exact Or.inl (lsoLt_trans ι.2.1 α β h1 h2)
        · exact Or.inl (h2 ▸ h1)
        · exact Or.inl (h1 ▸ h2)
        · exact Or.inr (h1.trans h2)
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro hlt
          refine ⟨Or.inl hlt, ?_⟩
          rintro (hba | heq)
          · exact lsoLt_irrefl ι.2.1 α β _ (lsoLt_trans ι.2.1 α β hlt hba)
          · exact lsoLt_irrefl ι.2.1 α β _ (heq ▸ hlt)
        · rintro ⟨hlt | heq, hnot⟩
          · exact hlt
          · exact absurd (Or.inr heq.symm) hnot
      le_antisymm := fun a b hab hba => by
        rcases hab with h1 | h1
        · rcases hba with h2 | h2
          · exact absurd (lsoLt_trans ι.2.1 α β h1 h2) (lsoLt_irrefl ι.2.1 α β _)
          · cases a; cases b; simpa using h2.symm
        · cases a; cases b; simpa using h1
      le_total := fun a b => by
        rcases lsoLt_trichotomous ht ι.2.1 α β (hsh_nonneg a.val) (hsh_nonneg b.val) with
          h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (hsh_inj h2))
        · exact Or.inr (Or.inl h3)
      toDecidableLE := fun a b => Classical.propDecidable _ }

/-! ### Linear-time `(last1, last2)` foreign-predecessor scan -/

/-- Update `best[i]` with `j` if `best[i]` is unset or `distFn i j` improves on it. -/
private noncomputable def updateBest {n : ℕ} (distFn : Fin n → Fin n → ℝ)
    (best : Array (Option (Fin n))) (i j : Fin n) : Array (Option (Fin n)) := by
  classical
  exact match best.getD i.1 none with
  | none => best.setIfInBounds i.1 (some j)
  | some old =>
    if distFn i j < distFn i old then
      best.setIfInBounds i.1 (some j)
    else best

private theorem updateBest_size {n : ℕ} (distFn : Fin n → Fin n → ℝ)
    (best : Array (Option (Fin n))) (i j : Fin n) :
    (updateBest distFn best i j).size = best.size := by
  classical
  cases h : best.getD i.1 none with
  | none => simp [updateBest, h]
  | some old =>
    by_cases hlt : distFn i j < distFn i old
    · simp [updateBest, h, hlt]
    · simp [updateBest, h, hlt]

private theorem updateBest_getElem {n : ℕ} (distFn : Fin n → Fin n → ℝ)
    (best : Array (Option (Fin n))) (hsz : best.size = n) (i j k : Fin n) :
    let best' := updateBest distFn best i j
    (k ≠ i → best'[k.1]'(by rw [updateBest_size, hsz]; exact k.2) = best[k.1]'(by omega)) ∧
    (∃ w : Fin n, best'[i.1]'(by rw [updateBest_size, hsz]; exact i.2) = some w ∧
      distFn i w ≤ distFn i j ∧
      (∀ old : Fin n, best[i.1]'(by omega) = some old →
        (w = old ∨ w = j) ∧ distFn i w ≤ distFn i old) ∧
      (best[i.1]'(by omega) = none → w = j)) := by
  classical
  have hget : best.getD i.1 none = best[i.1]'(by omega) := by simp [Array.getD, hsz, i.2]
  cases hcur : best[i.1]'(by omega) with
  | none =>
    have hdef : updateBest distFn best i j = best.setIfInBounds i.1 (some j) := by
      simp [updateBest, hget, hcur]
    constructor
    · intro hki
      have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
      simp only [hdef]
      rw [Array.getElem_setIfInBounds (by omega)]
      simp [hne]
    · refine ⟨j, ?_, le_rfl, (fun old ho => by cases ho), fun _ => rfl⟩
      simp only [hdef]
      rw [Array.getElem_setIfInBounds (by omega)]
      simp
  | some old =>
    by_cases hlt : distFn i j < distFn i old
    · have hdef : updateBest distFn best i j = best.setIfInBounds i.1 (some j) := by
        simp [updateBest, hget, hcur, hlt]
      constructor
      · intro hki
        have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
        simp only [hdef]
        rw [Array.getElem_setIfInBounds (by omega)]
        simp [hne]
      · refine ⟨j, ?_, le_rfl, (fun o ho => ?_), (fun h => by cases h)⟩
        · simp only [hdef]
          rw [Array.getElem_setIfInBounds (by omega)]
          simp
        · cases ho; exact ⟨Or.inr rfl, hlt.le⟩
    · have hdef : updateBest distFn best i j = best := by
        simp [updateBest, hget, hcur, hlt]
      constructor
      · intro _
        simp only [hdef]
      · refine ⟨old, ?_, le_of_not_gt hlt, (fun o ho => ?_), (fun h => by cases h)⟩
        · simp only [hdef, hcur]
        · cases ho; exact ⟨Or.inl rfl, le_rfl⟩

/-- One linear-time pass over a list `L : List (Fin n)`, maintaining `(last1, last2)` (the most
recent point and the most recent point of a different color) to update each point's best foreign
neighbor candidate in `L.length` ticks. -/
private noncomputable def scanForeignPrev {n : ℕ} {C : Type*} (cl : Fin n → C)
    (distFn : Fin n → Fin n → ℝ) (L : List (Fin n)) (best : Array (Option (Fin n))) :
    TimeM ℕ (Array (Option (Fin n))) := do
  TimeM.tick L.length
  let rec go (xs : List (Fin n)) (l1 l2 : Option (Fin n))
      (acc : Array (Option (Fin n))) : Array (Option (Fin n)) := by
    classical
    exact match xs with
    | [] => acc
    | i :: rest =>
      let cand : Option (Fin n) :=
        match l1 with
        | none => none
        | some u => if cl u ≠ cl i then some u else l2
      let acc' :=
        match cand with
        | none => acc
        | some j => updateBest distFn acc i j
      let (l1', l2') :=
        match l1 with
        | none => (some i, none)
        | some u => if cl u = cl i then (some i, l2) else (some i, some u)
      go rest l1' l2' acc'
  pure (go L none none best)

private theorem scanForeignPrev_time {n : ℕ} {C : Type*} (cl : Fin n → C)
    (distFn : Fin n → Fin n → ℝ) (L : List (Fin n)) (best : Array (Option (Fin n))) :
    (scanForeignPrev cl distFn L best).time = L.length := by
  simp [scanForeignPrev]

private theorem scanForeignPrevGo_size {n : ℕ} {C : Type*} (cl : Fin n → C)
    (distFn : Fin n → Fin n → ℝ) (xs : List (Fin n)) (l1 l2 : Option (Fin n))
    (acc : Array (Option (Fin n))) :
    (scanForeignPrev.go cl distFn xs l1 l2 acc).size = acc.size := by
  classical
  induction xs generalizing l1 l2 acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [scanForeignPrev.go]
    rw [ih]
    cases l1 with
    | none => rfl
    | some u =>
      by_cases hcl : cl u ≠ cl i
      · simp [hcl, updateBest_size]
      · simp only [ite_eq_right hcl]
        cases l2 with
        | none => rfl
        | some v => exact updateBest_size distFn acc i v

/-- Uniqueness of splitting a `Nodup` list at an element `x`. -/
private theorem nodup_append_cons_eq_left {α : Type*} {a₁ a₂ b₁ b₂ : List α} {x : α}
    (hnd : (a₁ ++ x :: b₁).Nodup) (heq : a₁ ++ x :: b₁ = a₂ ++ x :: b₂) : a₁ = a₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => rfl
    | cons y rest =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      rw [List.nil_append, List.nodup_cons] at hnd
      exact absurd (by rw [htail]; simp) hnd.1
  | cons y rest ih =>
    cases a₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      rw [List.cons_append, List.nodup_cons] at hnd
      exact absurd (by simp) hnd.1
    | cons z rest₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      rw [List.cons_append, List.nodup_cons] at hnd
      rw [ih hnd.2 htail]

/-- Soundness and monotonicity of `scanForeignPrev.go`: all stored neighbors remain foreign and no
point's best distance ever worsens. -/
private theorem scanForeignPrevGo_sound_mono {n : ℕ} {C : Type*} (cl : Fin n → C)
    (distFn : Fin n → Fin n → ℝ) (xs : List (Fin n)) (l1 l2 : Option (Fin n))
    (acc : Array (Option (Fin n))) (hsz : acc.size = n)
    (hl12 : ∀ u v, l1 = some u → l2 = some v → cl v ≠ cl u)
    (hsound : ∀ i : Fin n, ∀ w : Fin n, acc[i.1]'(by omega) = some w → cl w ≠ cl i) :
    let acc' := scanForeignPrev.go cl distFn xs l1 l2 acc
    (∀ i : Fin n, ∀ w : Fin n,
      acc'[i.1]'(by rw [scanForeignPrevGo_size, hsz]; exact i.2) = some w → cl w ≠ cl i) ∧
    (∀ i : Fin n, ∀ old : Fin n, acc[i.1]'(by omega) = some old →
      ∃ w : Fin n, acc'[i.1]'(by rw [scanForeignPrevGo_size, hsz]; exact i.2) = some w ∧
        distFn i w ≤ distFn i old) := by
  classical
  induction xs generalizing l1 l2 acc with
  | nil =>
    exact ⟨hsound, fun i old ho => ⟨old, ho, le_rfl⟩⟩
  | cons i rest ih =>
    let cand : Option (Fin n) :=
      match l1 with
      | none => none
      | some u => if cl u ≠ cl i then some u else l2
    let acc1 :=
      match cand with
      | none => acc
      | some j => updateBest distFn acc i j
    let next1 : Option (Fin n) := some i
    let next2 : Option (Fin n) :=
      match l1 with
      | none => none
      | some u => if cl u = cl i then l2 else some u
    have hcand_cl : ∀ j : Fin n, cand = some j → cl j ≠ cl i := by
      intro j hj
      cases l1 with
      | none => simp [cand] at hj
      | some u =>
        simp only [cand] at hj
        by_cases hcl : cl u ≠ cl i
        · simp only [ite_eq_left hcl, Option.some.injEq] at hj
          rwa [← hj]
        · simp only [ite_eq_right hcl] at hj
          have hueq : cl u = cl i := not_not.mp hcl
          rw [← hueq]
          exact hl12 u j rfl hj
    have hacc1_sz : acc1.size = n := by
      cases hc : cand with
      | none => simp [acc1, hc, hsz]
      | some j => simp [acc1, hc, updateBest_size, hsz]
    have hacc1_sound : ∀ k w, acc1[k.1]'(by omega) = some w → cl w ≠ cl k := by
      intro k w hw
      cases hc : cand with
      | none =>
        simp only [acc1, hc] at hw
        exact hsound k w hw
      | some j =>
        simp only [acc1, hc] at hw
        have hup := updateBest_getElem distFn acc hsz i j k
        by_cases hki : k = i
        · subst hki
          obtain ⟨w', hw', _, hsome, hnone⟩ := hup.2
          rw [hw] at hw'
          cases hw'
          cases hcur : acc[k.1]'(by omega) with
          | none =>
            rw [hnone hcur]
            exact hcand_cl j hc
          | some old =>
            rcases (hsome old hcur).1 with hwo | hwj
            · rw [hwo]; exact hsound k old hcur
            · rw [hwj]; exact hcand_cl j hc
        · rw [hup.1 hki] at hw
          exact hsound k w hw
    have hacc1_mono : ∀ k old, acc[k.1]'(by omega) = some old →
        ∃ w, acc1[k.1]'(by omega) = some w ∧ distFn k w ≤ distFn k old := by
      intro k old ho
      cases hc : cand with
      | none => exact ⟨old, by simpa [acc1, hc] using ho, le_rfl⟩
      | some j =>
        have hup := updateBest_getElem distFn acc hsz i j k
        by_cases hki : k = i
        · subst hki
          obtain ⟨w', hw', _, hsome, _⟩ := hup.2
          exact ⟨w', by simpa [acc1, hc] using hw', (hsome old ho).2⟩
        · exact ⟨old, by simpa [acc1, hc, hup.1 hki] using ho, le_rfl⟩
    have hnext12 : ∀ u v, next1 = some u → next2 = some v → cl v ≠ cl u := by
      intro u v hu hv
      simp only [next1, Option.some.injEq] at hu
      subst hu
      cases l1 with
      | none => simp [next2] at hv
      | some u' =>
        simp only [next2] at hv
        by_cases hcl : cl u' = cl i
        · simp only [ite_eq_left hcl] at hv
          rw [← hcl]
          exact hl12 u' v rfl hv
        · simp only [ite_eq_right hcl, Option.some.injEq] at hv
          rwa [← hv]
    have hstep_eq : scanForeignPrev.go cl distFn (i :: rest) l1 l2 acc =
        scanForeignPrev.go cl distFn rest next1 next2 acc1 := by
      simp only [scanForeignPrev.go, cand, acc1, next1, next2]
      cases l1 with
      | none => rfl
      | some u =>
        by_cases hcl : cl u = cl i
        · simp [hcl]
        · simp [hcl]
    obtain ⟨ih_sound, ih_mono⟩ := ih next1 next2 acc1 hacc1_sz hnext12 hacc1_sound
    refine ⟨?_, fun k old ho => ?_⟩
    · intro k w hw
      exact ih_sound k w (by simpa only [hstep_eq] using hw)
    · obtain ⟨w₁, hw₁, hle₁⟩ := hacc1_mono k old ho
      obtain ⟨w₂, hw₂, hle₂⟩ := ih_mono k w₁ hw₁
      exact ⟨w₂, by simpa only [hstep_eq] using hw₂, hle₂.trans hle₁⟩

/-- Core invariant of `scanForeignPrev.go`: whenever `i` appears in `xs` after a prefix `pre`
containing a foreign neighbor `q` of `i`, the final `best[i]` is at least as close to `i` as some
foreign neighbor `r` lying in `pre` at or after `q`. -/
private theorem scanForeignPrevGo_covers_between {n : ℕ} {C : Type*} (cl : Fin n → C)
    (distFn : Fin n → Fin n → ℝ) (xs : List (Fin n)) (pre : List (Fin n))
    (l1 l2 : Option (Fin n)) (acc : Array (Option (Fin n))) (hsz : acc.size = n)
    (hl12 : ∀ u v, l1 = some u → l2 = some v → cl v ≠ cl u)
    (hsound : ∀ i w, acc[i.1]'(by omega) = some w → cl w ≠ cl i)
    (hinv_l1 : ∀ u, l1 = some u → ∃ p₁, pre = p₁ ++ [u])
    (hinv_l1_none : l1 = none → pre = [])
    (hinv_l2 : ∀ u, l1 = some u →
      (l2 = none → ∀ y ∈ pre, cl y = cl u) ∧
      (∀ v, l2 = some v → ∃ p₁ p₂, pre = p₁ ++ [v] ++ p₂ ∧ ∀ y ∈ p₂, cl y = cl u))
    (i : Fin n) (hi : i ∈ xs) :
    ∀ p_a p_b : List (Fin n), ∀ q : Fin n,
      pre ++ xs = p_a ++ [q] ++ p_b ∧ i ∈ p_b →
      cl q ≠ cl i →
      (pre ++ xs).Nodup →
      ∃ r ∈ (pre ++ xs),
        (∃ a b c, pre ++ xs = a ++ [q] ++ b ++ [i] ++ c ∧ (r = q ∨ r ∈ b)) ∧
        cl r ≠ cl i ∧
        ∃ w : Fin n,
          (scanForeignPrev.go cl distFn xs l1 l2 acc)[i.1]'(by
            rw [scanForeignPrevGo_size, hsz]; exact i.2) = some w ∧
          distFn i w ≤ distFn i r := by
  classical
  induction xs generalizing pre l1 l2 acc with
  | nil => cases hi
  | cons x rest ih =>
    let cand : Option (Fin n) :=
      match l1 with
      | none => none
      | some u => if cl u ≠ cl x then some u else l2
    let acc1 :=
      match cand with
      | none => acc
      | some j => updateBest distFn acc x j
    let next1 : Option (Fin n) := some x
    let next2 : Option (Fin n) :=
      match l1 with
      | none => none
      | some u => if cl u = cl x then l2 else some u
    have hstep_eq : scanForeignPrev.go cl distFn (x :: rest) l1 l2 acc =
        scanForeignPrev.go cl distFn rest next1 next2 acc1 := by
      simp only [scanForeignPrev.go, cand, acc1, next1, next2]
      cases l1 with
      | none => rfl
      | some u =>
        by_cases hcl : cl u = cl x
        · simp [hcl]
        · simp [hcl]
    have hcand_cl : ∀ j : Fin n, cand = some j → cl j ≠ cl x := by
      intro j hj
      cases l1 with
      | none => simp [cand] at hj
      | some u =>
        simp only [cand] at hj
        by_cases hcl : cl u ≠ cl x
        · simp only [ite_eq_left hcl, Option.some.injEq] at hj; rwa [← hj]
        · simp only [ite_eq_right hcl] at hj
          have hueq : cl u = cl x := not_not.mp hcl
          rw [← hueq]; exact hl12 u j rfl hj
    have hacc1_sz : acc1.size = n := by
      cases hc : cand with
      | none => simp [acc1, hc, hsz]
      | some j => simp [acc1, hc, updateBest_size, hsz]
    have hacc1_sound : ∀ k w, acc1[k.1]'(by omega) = some w → cl w ≠ cl k := by
      intro k w hw
      cases hc : cand with
      | none => simp only [acc1, hc] at hw; exact hsound k w hw
      | some j =>
        simp only [acc1, hc] at hw
        have hup := updateBest_getElem distFn acc hsz x j k
        by_cases hkx : k = x
        · subst hkx
          obtain ⟨w', hw', _, hsome, hnone⟩ := hup.2
          rw [hw] at hw'; cases hw'
          cases hcur : acc[k.1]'(by omega) with
          | none => rw [hnone hcur]; exact hcand_cl j hc
          | some old =>
            rcases (hsome old hcur).1 with hwo | hwj
            · rw [hwo]; exact hsound k old hcur
            · rw [hwj]; exact hcand_cl j hc
        · rw [hup.1 hkx] at hw; exact hsound k w hw
    have hnext12 : ∀ u v, next1 = some u → next2 = some v → cl v ≠ cl u := by
      intro u v hu hv
      simp only [next1, Option.some.injEq] at hu; subst hu
      cases l1 with
      | none => simp [next2] at hv
      | some u' =>
        simp only [next2] at hv
        by_cases hcl : cl u' = cl x
        · simp only [ite_eq_left hcl] at hv; rw [← hcl]; exact hl12 u' v rfl hv
        · simp only [ite_eq_right hcl, Option.some.injEq] at hv; rwa [← hv]
    intro p_a p_b q ⟨hsplit, hipb⟩ hcl_qi hnd
    rw [List.mem_cons] at hi
    rcases hi with rfl | hirest
    · -- `i = x`: `q` must lie in `pre` because `pre ++ i :: rest = (p_a ++ [q] ++ b₁) ++ i :: b₂`.
      have hq_pre : q ∈ pre := by
        obtain ⟨b₁, b₂, hpb_eq⟩ := List.append_of_mem hipb
        have heq_split : pre ++ i :: rest = (p_a ++ [q] ++ b₁) ++ i :: b₂ := by
          simpa [hpb_eq, List.append_assoc] using hsplit
        have hpre_eq := nodup_append_cons_eq_left hnd heq_split
        rw [hpre_eq]
        simp
      cases l1 with
      | none =>
        rw [hinv_l1_none rfl] at hq_pre
        cases hq_pre
      | some u =>
        have hpre_u := hinv_l1 u rfl
        have hcand_some : ∃ r, cand = some r ∧ cl r ≠ cl i ∧
            ∃ pre₁ pre₂, pre = pre₁ ++ [r] ++ pre₂ ∧ ∀ y ∈ pre₂, cl y = cl i := by
          by_cases hclu : cl u ≠ cl i
          · obtain ⟨p₁, hp₁⟩ := hpre_u
            refine ⟨u, ?_, hclu, p₁, [], by simp [hp₁], fun _ h => by cases h⟩
            change (if cl u ≠ cl i then some u else l2) = some u
            exact ite_eq_left hclu
          · have hueq : cl u = cl i := not_not.mp hclu
            cases l2 with
            | none =>
              exfalso
              have hall := (hinv_l2 u rfl).1 rfl q hq_pre
              exact hcl_qi (hall.trans hueq)
            | some v =>
              obtain ⟨p₁, p₂, hp₁₂, hall⟩ := (hinv_l2 u rfl).2 v rfl
              refine ⟨v, ?_, ?_, p₁, p₂, hp₁₂, fun y hy => (hall y hy).trans hueq⟩
              · change (if cl u ≠ cl i then some u else some v) = some v
                exact ite_eq_right hclu
              · rw [← hueq]
                exact hl12 u v rfl rfl
        obtain ⟨r, hcand_r, hclr, pre₁, pre₂, hpre_eq, hpre₂_cl⟩ := hcand_some
        have hq_not_pre₂ : q ∉ pre₂ := fun hq₂ => hcl_qi (hpre₂_cl q hq₂)
        have hq_in : q ∈ pre₁ ++ [r] := by
          have : q ∈ pre₁ ++ [r] ++ pre₂ := hpre_eq ▸ hq_pre
          rw [List.mem_append] at this
          rcases this with h | h
          · exact h
          · exact absurd h hq_not_pre₂
        have hbetween : ∃ a b c,
            pre ++ (i :: rest) = a ++ [q] ++ b ++ [i] ++ c ∧ (r = q ∨ r ∈ b) := by
          rw [List.mem_append, List.mem_singleton] at hq_in
          rcases hq_in with hq₁ | rfl
          · obtain ⟨a, b₁, hpre₁_eq⟩ := List.append_of_mem hq₁
            refine ⟨a, b₁ ++ [r] ++ pre₂, rest, ?_, Or.inr (by simp)⟩
            rw [hpre_eq, hpre₁_eq]
            simp [List.append_assoc]
          · refine ⟨pre₁, pre₂, rest, ?_, Or.inl rfl⟩
            rw [hpre_eq]
            simp [List.append_assoc]
        have hr_mem : r ∈ pre ++ (i :: rest) := by
          rw [hpre_eq]
          simp
        have hup := updateBest_getElem distFn acc hsz i r i
        obtain ⟨w₁, hw₁, hle₁, _, _⟩ := hup.2
        have hacc1_eq : acc1[i.1]'(by omega) = some w₁ := by
          simpa [acc1, hcand_r] using hw₁
        have hmono := (scanForeignPrevGo_sound_mono cl distFn rest next1 next2 acc1 hacc1_sz
          hnext12 hacc1_sound).2 i w₁ hacc1_eq
        obtain ⟨w₂, hw₂, hle₂⟩ := hmono
        refine ⟨r, hr_mem, hbetween, hclr, w₂, ?_, hle₂.trans hle₁⟩
        have hget_eq : ∀ (a b : Array (Option (Fin n))) (h : a = b)
            (ha : i.1 < a.size) (hb : i.1 < b.size), a[i.1]'ha = b[i.1]'hb :=
          fun _ _ h _ _ => by subst h; rfl
        exact (hget_eq _ _ hstep_eq _ _).trans hw₂
    · -- `i ∈ rest`: advance `pre` to `pre ++ [x]` and invoke IH.
      have hpre_eq : (pre ++ [x]) ++ rest = pre ++ (x :: rest) := by simp
      have hinv1' : ∀ u, next1 = some u → ∃ p₁, pre ++ [x] = p₁ ++ [u] := by
        intro u hu
        simp only [next1, Option.some.injEq] at hu
        exact ⟨pre, by rw [hu]⟩
      have hinv1_none' : next1 = none → pre ++ [x] = [] := by
        intro h
        dsimp only [next1] at h
        cases h
      have hinv2' : ∀ u, next1 = some u →
          (next2 = none → ∀ y ∈ pre ++ [x], cl y = cl u) ∧
          (∀ v, next2 = some v →
            ∃ p₁ p₂, pre ++ [x] = p₁ ++ [v] ++ p₂ ∧ ∀ y ∈ p₂, cl y = cl u) := by
        intro u hu
        simp only [next1, Option.some.injEq] at hu
        subst hu
        cases l1 with
        | none =>
          have hpre_nil := hinv_l1_none rfl
          constructor
          · intro _ y hy
            simp only [hpre_nil, List.nil_append, List.mem_singleton] at hy
            rw [hy]
          · intro v hv
            change none = some v at hv
            cases hv
        | some u' =>
          by_cases hcl : cl u' = cl x
          · have hnext2_eq : next2 = l2 := by
              change (if cl u' = cl x then l2 else some u') = l2
              exact ite_eq_left hcl
            rw [hnext2_eq]
            constructor
            · intro hl2 y hy
              rw [List.mem_append, List.mem_singleton] at hy
              rcases hy with hyp | rfl
              · exact ((hinv_l2 u' rfl).1 hl2 y hyp).trans hcl
              · rfl
            · intro v hl2
              obtain ⟨p₁, p₂, hp₁₂, hall⟩ := (hinv_l2 u' rfl).2 v hl2
              refine ⟨p₁, p₂ ++ [x], by rw [hp₁₂]; simp [List.append_assoc], fun y hy => ?_⟩
              rw [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy₂ | rfl
              · exact (hall y hy₂).trans hcl
              · rfl
          · have hnext2_eq : next2 = some u' := by
              change (if cl u' = cl x then l2 else some u') = some u'
              exact ite_eq_right hcl
            rw [hnext2_eq]
            constructor
            · intro h; cases h
            · intro v hv
              cases hv
              obtain ⟨p₁, hp₁⟩ := hinv_l1 u' rfl
              refine ⟨p₁, [x], by rw [hp₁], fun y hy => ?_⟩
              simp only [List.mem_singleton] at hy
              rw [hy]
      have hih := ih (pre ++ [x]) next1 next2 acc1 hacc1_sz hnext12 hacc1_sound
        hinv1' hinv1_none' hinv2' hirest p_a p_b q ⟨hpre_eq.trans hsplit, hipb⟩ hcl_qi
        (hpre_eq.symm ▸ hnd)
      simpa only [hpre_eq, hstep_eq] using hih

/-! ### Full LSO pass and `O_{d,ε}(n log n)` algorithm -/

/-- One LSO ordering pass: sort `Fin n` by `ι`, then run `scanForeignPrev` forward and backward,
charging at most `n * Nat.clog 2 n + 2 * n` ticks. -/
private noncomputable def lsoPass {d n t : ℕ} {C : Type*} (ht : 0 < t)
    (pts : Fin n → Fin d → ℝ) (hnonneg : ∀ i k, 0 ≤ pts i k) (hinj : Function.Injective pts)
    (cl : Fin n → C) (distFn : Fin n → Fin n → ℝ)
    (ι : LSOParam d t) (best : Array (Option (Fin n))) : TimeM ℕ (Array (Option (Fin n))) := do
  let sortedL ← @TimeM.mergeSort (LSOIdx pts ι) (lsoIdxLinearOrder ht pts hnonneg hinj ι)
    ((List.finRange n).map LSOIdx.mk)
  let L := sortedL.map LSOIdx.val
  let best1 ← scanForeignPrev cl distFn L best
  scanForeignPrev cl distFn L.reverse best1

private theorem lsoPass_time {d n t : ℕ} {C : Type*} (ht : 0 < t)
    (pts : Fin n → Fin d → ℝ) (hnonneg : ∀ i k, 0 ≤ pts i k) (hinj : Function.Injective pts)
    (cl : Fin n → C) (distFn : Fin n → Fin n → ℝ)
    (ι : LSOParam d t) (best : Array (Option (Fin n))) :
    (lsoPass ht pts hnonneg hinj cl distFn ι best).time ≤ n * Nat.clog 2 n + 2 * n := by
  have hcorr := @TimeM.mergeSort_correct (LSOIdx pts ι) (lsoIdxLinearOrder ht pts hnonneg hinj ι)
    ((List.finRange n).map (LSOIdx.mk (pts := pts) (ι := ι)))
  have htime := @TimeM.mergeSort_time (LSOIdx pts ι) (lsoIdxLinearOrder ht pts hnonneg hinj ι)
    ((List.finRange n).map (LSOIdx.mk (pts := pts) (ι := ι)))
  have hlen : ((@TimeM.mergeSort (LSOIdx pts ι) (lsoIdxLinearOrder ht pts hnonneg hinj ι)
      ((List.finRange n).map LSOIdx.mk)).ret.map LSOIdx.val).length = n := by
    rw [List.length_map, hcorr.2.length_eq, List.length_map, List.length_finRange]
  simp only [lsoPass, TimeM.time_bind, scanForeignPrev_time, List.length_reverse, hlen]
  simp only [List.length_map, List.length_finRange] at htime
  omega

private theorem lsoPass_size {d n t : ℕ} {C : Type*} (ht : 0 < t)
    (pts : Fin n → Fin d → ℝ) (hnonneg : ∀ i k, 0 ≤ pts i k) (hinj : Function.Injective pts)
    (cl : Fin n → C) (distFn : Fin n → Fin n → ℝ)
    (ι : LSOParam d t) (best : Array (Option (Fin n))) :
    (lsoPass ht pts hnonneg hinj cl distFn ι best).ret.size = best.size := by
  simp only [lsoPass, TimeM.ret_bind, scanForeignPrev, TimeM.ret_pure, scanForeignPrevGo_size]

private theorem foldlM_lsoPass_size {d n t : ℕ} {C : Type*} (ht : 0 < t)
    (pts : Fin n → Fin d → ℝ) (hnonneg : ∀ i k, 0 ≤ pts i k) (hinj : Function.Injective pts)
    (cl : Fin n → C) (distFn : Fin n → Fin n → ℝ)
    (params : List (LSOParam d t)) (best : Array (Option (Fin n))) :
    (params.foldlM (fun acc ι => lsoPass ht pts hnonneg hinj cl distFn ι acc) best).ret.size =
      best.size := by
  induction params generalizing best with
  | nil => simp
  | cons ι rest ih =>
    simp only [List.foldlM_cons, TimeM.ret_bind]
    rw [ih, lsoPass_size]

/-- Explicit `O_{d,ε}(1)` number of LSO passes. -/
public noncomputable def lsoPassCount (d : ℕ) (ε : ℝ) : ℕ :=
  Fintype.card (LSOParam d (lsoScaleBits d ε))

/-- Explicit `O_{d,ε}(1)` time constant for Lemma 2 (`lem-anfn`). -/
public noncomputable def anfnConst (d : ℕ) (ε : ℝ) : ℕ :=
  2 * lsoPassCount d ε + d + 4

/-- **Algorithm for Lemma 2 (`lem-anfn`, `main.tex:222-240`)**: computes a `(1 + ε)`-approximate
nearest foreign neighbor `ann : Fin I.size → Fin I.size` in `O_{d,ε}(n log n)` time under any
`L_p`-norm (`1 ≤ p ≤ ∞`). -/
public noncomputable def approxNearestForeignAlgo {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}
    (I : IndexedPointSet d p C) (ε : ℝ) : TimeM ℕ (Fin I.size → Fin I.size) := do
  TimeM.tick (d * I.size + I.size + 1)
  let pts' := (rescalePts I).1
  let t := lsoScaleBits d ε
  let ht := lsoScaleBits_pos d ε
  let coords : Fin I.size → Fin d → ℝ := fun i k => pts' i k
  have hspec := rescalePts_spec I
  have hnonneg : ∀ i k, 0 ≤ coords i k := fun i k => (hspec.2.1 i k).1
  have hinj : Function.Injective coords := by
    intro i j hij
    apply I.pt_injective
    have hd0 : dist (pts' i) (pts' j) = 0 := by
      have : pts' i = pts' j := PiLp.ext (congrFun hij)
      rw [this, dist_self]
    have hd := hspec.2.2 i j
    rw [hd0, eq_comm, div_eq_zero_iff] at hd
    rcases hd with h | h
    · exact dist_eq_zero.mp h
    · linarith [hspec.1]
  TimeM.tick I.size
  let initBest : Array (Option (Fin I.size)) := Array.replicate I.size none
  let allParams : List (LSOParam d t) := (Finset.univ : Finset (LSOParam d t)).toList
  let clFn : Fin I.size → C := fun i => I.cl (I.pt i)
  let distFn : Fin I.size → Fin I.size → ℝ := fun i j => dist (I.pt i) (I.pt j)
  let finalBest ← allParams.foldlM
    (fun acc ι => lsoPass ht coords hnonneg hinj clFn distFn ι acc) initBest
  pure fun i => (finalBest.getD i.1 none).getD i

private theorem foldlM_lsoPass_spec {d n t : ℕ} {C : Type*} (ht : 0 < t)
    (pts : Fin n → Fin d → ℝ) (hnonneg : ∀ i k, 0 ≤ pts i k) (hinj : Function.Injective pts)
    (cl : Fin n → C) (distFn : Fin n → Fin n → ℝ)
    (params : List (LSOParam d t)) (best : Array (Option (Fin n))) (hsz : best.size = n)
    (hsound : ∀ i w, best[i.1]'(by omega) = some w → cl w ≠ cl i) :
    let res := params.foldlM (fun acc ι => lsoPass ht pts hnonneg hinj cl distFn ι acc) best
    have hres_sz : res.ret.size = n := by
      rw [foldlM_lsoPass_size, hsz]
    res.time ≤ params.length * (n * Nat.clog 2 n + 2 * n) ∧
    (∀ i w, res.ret[i.1]'(by omega) = some w → cl w ≠ cl i) ∧
    (∀ i old, best[i.1]'(by omega) = some old →
      ∃ w, res.ret[i.1]'(by omega) = some w ∧ distFn i w ≤ distFn i old) ∧
    (∀ ι ∈ params, ∀ i q : Fin n, cl q ≠ cl i →
      let sh (u : Fin n) : Fin d → ℝ := fun k => pts u k + shiftVal (ι.1 k)
      let α : Fin d → ℕ := fun k => (ι.2.2.1 k).1
      let β : Fin d → ℕ := fun k => (ι.2.2.2 k).1
      (lsoLt t ι.2.1 α β (sh q) (sh i) →
        ∃ r : Fin n, cl r ≠ cl i ∧
          (r = q ∨ (lsoLt t ι.2.1 α β (sh q) (sh r) ∧ lsoLt t ι.2.1 α β (sh r) (sh i))) ∧
          ∃ w, res.ret[i.1]'(by omega) = some w ∧ distFn i w ≤ distFn i r) ∧
      (lsoLt t ι.2.1 α β (sh i) (sh q) →
        ∃ r : Fin n, cl r ≠ cl i ∧
          (r = q ∨ (lsoLt t ι.2.1 α β (sh i) (sh r) ∧ lsoLt t ι.2.1 α β (sh r) (sh q))) ∧
          ∃ w, res.ret[i.1]'(by omega) = some w ∧ distFn i w ≤ distFn i r)) := by
  classical
  induction params generalizing best with
  | nil =>
    refine ⟨by simp, hsound, fun i old ho => ⟨old, ho, le_rfl⟩,
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons ι rest ih =>
    let step := lsoPass ht pts hnonneg hinj cl distFn ι best
    have hstep_sz : step.ret.size = n := by rw [lsoPass_size, hsz]
    have hstep_time : step.time ≤ n * Nat.clog 2 n + 2 * n := lsoPass_time ht pts hnonneg hinj
      cl distFn ι best
    let sortedL := (@TimeM.mergeSort (LSOIdx pts ι) (lsoIdxLinearOrder ht pts hnonneg hinj ι)
      ((List.finRange n).map LSOIdx.mk)).ret
    let L := sortedL.map LSOIdx.val
    have hcorr := @TimeM.mergeSort_correct (LSOIdx pts ι) (lsoIdxLinearOrder ht pts hnonneg hinj ι)
      ((List.finRange n).map (LSOIdx.mk (pts := pts) (ι := ι)))
    have hL_perm : L.Perm (List.finRange n) := by
      simpa [L, sortedL, List.map_map, Function.comp_def] using hcorr.2.map LSOIdx.val
    have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr (List.nodup_finRange n)
    have hL_pw : L.Pairwise fun a b =>
        lsoLt t ι.2.1 (fun k => (ι.2.2.1 k).1) (fun k => (ι.2.2.2 k).1)
          (fun k => pts a k + shiftVal (ι.1 k)) (fun k => pts b k + shiftVal (ι.1 k)) ∨ a = b := by
      have hpw : sortedL.Pairwise fun a b =>
          lsoLt t ι.2.1 (fun k => (ι.2.2.1 k).1) (fun k => (ι.2.2.2 k).1)
            (fun k => pts a.val k + shiftVal (ι.1 k))
            (fun k => pts b.val k + shiftVal (ι.1 k)) ∨ a.val = b.val :=
        hcorr.1.imp fun {a b} hab => hab
      simpa [L, List.pairwise_map] using hpw
    let best1 := (scanForeignPrev cl distFn L best).ret
    have hb1_sz : best1.size = n := by
      simp only [best1, scanForeignPrev, TimeM.ret_bind, TimeM.ret_pure, scanForeignPrevGo_size,
        hsz]
    have hb1_sm := scanForeignPrevGo_sound_mono cl distFn L none none best hsz
      (fun _ _ h => by cases h) hsound
    have hb2_sm := scanForeignPrevGo_sound_mono cl distFn L.reverse none none best1 hb1_sz
      (fun _ _ h => by cases h) hb1_sm.1
    have hstep_sound : ∀ i w, step.ret[i.1]'(by omega) = some w → cl w ≠ cl i := hb2_sm.1
    have hstep_mono : ∀ i old, best[i.1]'(by omega) = some old →
        ∃ w, step.ret[i.1]'(by omega) = some w ∧ distFn i w ≤ distFn i old := by
      intro i old ho
      obtain ⟨w1, hw1, hl1⟩ := hb1_sm.2 i old ho
      obtain ⟨w2, hw2, hl2⟩ := hb2_sm.2 i w1 hw1
      exact ⟨w2, hw2, hl2.trans hl1⟩
    obtain ⟨ih_time, ih_sound, ih_mono, ih_cov⟩ := ih step.ret hstep_sz hstep_sound
    let restRes : TimeM ℕ (Array (Option (Fin n))) :=
      rest.foldlM (fun acc ι => lsoPass ht pts hnonneg hinj cl distFn ι acc) step.ret
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.foldlM_cons, TimeM.time_bind, List.length_cons]
      change step.time + restRes.time ≤ (rest.length + 1) * (n * Nat.clog 2 n + 2 * n)
      have h2 : restRes.time ≤ rest.length * (n * Nat.clog 2 n + 2 * n) := ih_time
      calc step.time + restRes.time
          ≤ (n * Nat.clog 2 n + 2 * n) + rest.length * (n * Nat.clog 2 n + 2 * n) :=
            Nat.add_le_add hstep_time h2
        _ = (rest.length + 1) * (n * Nat.clog 2 n + 2 * n) := by ring
    · simpa [List.foldlM_cons, step] using ih_sound
    · intro i old ho
      obtain ⟨w1, hw1, hl1⟩ := hstep_mono i old ho
      obtain ⟨w2, hw2, hl2⟩ := ih_mono i w1 hw1
      exact ⟨w2, by simpa [List.foldlM_cons, step] using hw2, hl2.trans hl1⟩
    · intro ι' hι' i q hcl_qi
      rw [List.mem_cons] at hι'
      rcases hι' with rfl | hrest
      · let sh (u : Fin n) : Fin d → ℝ := fun k => pts u k + shiftVal (ι'.1 k)
        let α : Fin d → ℕ := fun k => (ι'.2.2.1 k).1
        let β : Fin d → ℕ := fun k => (ι'.2.2.2 k).1
        have hmem_i : i ∈ L := hL_perm.mem_iff.mpr (List.mem_finRange i)
        have hmem_q : q ∈ L := hL_perm.mem_iff.mpr (List.mem_finRange q)
        have hpw_strict : ∀ a b c : List (Fin n), ∀ u v : Fin n,
            L = a ++ [u] ++ b ++ [v] ++ c → lsoLt t ι'.2.1 α β (sh u) (sh v) := by
          intro a b c u v hEq
          have hpw := hL_pw
          have hnd := hL_nd
          rw [hEq] at hpw hnd
          have hrel : lsoLt t ι'.2.1 α β (sh u) (sh v) ∨ u = v := by
            have h1 := (List.pairwise_append.mp (by simpa [List.append_assoc] using hpw)).2.1
            rw [List.pairwise_cons] at h1
            exact h1.1 v (by simp)
          have hne : u ≠ v := by
            have h1 := (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.1
            rw [List.nodup_cons] at h1
            intro heq; subst heq; exact h1.1 (by simp)
          exact hrel.resolve_right hne
        constructor
        · intro hlt_qi
          obtain ⟨a, b, hLa⟩ := List.append_of_mem hmem_q
          have hi_in_b : i ∈ b := by
            have hm : i ∈ a ++ q :: b := hLa ▸ hmem_i
            rw [List.mem_append, List.mem_cons] at hm
            rcases hm with hia | rfl | hib
            · exfalso
              obtain ⟨a₁, a₂, ha_eq⟩ := List.append_of_mem hia
              have hlt_iq := hpw_strict a₁ a₂ b i q (by rw [hLa, ha_eq]; simp [List.append_assoc])
              exact lsoLt_irrefl ι'.2.1 α β _ (lsoLt_trans ι'.2.1 α β hlt_qi hlt_iq)
            · exact absurd rfl hcl_qi
            · exact hib
          have hcov := scanForeignPrevGo_covers_between cl distFn L [] none none best hsz
            (fun _ _ h => by cases h) hsound (fun _ h => by cases h) (fun _ => rfl)
            (fun _ h => by cases h) i hmem_i a b q ⟨by simpa [List.append_assoc] using hLa, hi_in_b⟩
            hcl_qi (by simpa using hL_nd)
          obtain ⟨r, _, ⟨p₁, p₂, p₃, hL_eq, hr_pos⟩, hclr, w1, hw1, hle1⟩ := hcov
          obtain ⟨w2, hw2, hle2⟩ := hb2_sm.2 i w1 hw1
          obtain ⟨w3, hw3, hle3⟩ := ih_mono i w2 hw2
          refine ⟨r, hclr, ?_, w3, by simpa [List.foldlM_cons, step] using hw3,
            (hle3.trans hle2).trans hle1⟩
          rcases hr_pos with rfl | hr₂
          · exact Or.inl rfl
          · right
            obtain ⟨b₁, b₂, hb_eq⟩ := List.append_of_mem hr₂
            have hL_full : L = p₁ ++ [q] ++ b₁ ++ [r] ++ (b₂ ++ [i] ++ p₃) := by
              simpa [hb_eq, List.append_assoc] using hL_eq
            have hL_full2 : L = (p₁ ++ [q] ++ b₁) ++ [r] ++ b₂ ++ [i] ++ p₃ := by
              simpa [hb_eq, List.append_assoc] using hL_eq
            exact ⟨hpw_strict p₁ b₁ (b₂ ++ [i] ++ p₃) q r hL_full,
              hpw_strict (p₁ ++ [q] ++ b₁) b₂ p₃ r i hL_full2⟩
        · intro hlt_iq
          have hmem_i_rev : i ∈ L.reverse := List.mem_reverse.mpr hmem_i
          have hmem_q_rev : q ∈ L.reverse := List.mem_reverse.mpr hmem_q
          obtain ⟨a, b, hLra⟩ := List.append_of_mem hmem_q_rev
          have hi_in_b : i ∈ b := by
            have hm : i ∈ a ++ q :: b := hLra ▸ hmem_i_rev
            rw [List.mem_append, List.mem_cons] at hm
            rcases hm with hia | rfl | hib
            · exfalso
              obtain ⟨a₁, a₂, ha_eq⟩ := List.append_of_mem hia
              have hL_orig : L = b.reverse ++ [q] ++ a₂.reverse ++ [i] ++ a₁.reverse := by
                have hrev := congrArg List.reverse hLra
                rw [List.reverse_reverse, ha_eq] at hrev
                simpa [List.append_assoc] using hrev
              have hlt_qi := hpw_strict b.reverse a₂.reverse a₁.reverse q i hL_orig
              exact lsoLt_irrefl ι'.2.1 α β _ (lsoLt_trans ι'.2.1 α β hlt_iq hlt_qi)
            · exact absurd rfl hcl_qi
            · exact hib
          have hcov := scanForeignPrevGo_covers_between cl distFn L.reverse [] none none best1
            hb1_sz (fun _ _ h => by cases h) hb1_sm.1 (fun _ h => by cases h) (fun _ => rfl)
            (fun _ h => by cases h) i hmem_i_rev a b q
            ⟨by simpa [List.append_assoc] using hLra, hi_in_b⟩ hcl_qi
            (by simpa [List.nodup_reverse] using hL_nd)
          obtain ⟨r, _, ⟨p₁, p₂, p₃, hLr_eq, hr_pos⟩, hclr, w2, hw2, hle2⟩ := hcov
          obtain ⟨w3, hw3, hle3⟩ := ih_mono i w2 hw2
          refine ⟨r, hclr, ?_, w3, by simpa [List.foldlM_cons, step] using hw3, hle3.trans hle2⟩
          rcases hr_pos with rfl | hr₂
          · exact Or.inl rfl
          · right
            obtain ⟨b₁, b₂, hb_eq⟩ := List.append_of_mem hr₂
            have hL_orig : L =
                p₃.reverse ++ [i] ++ b₂.reverse ++ [r] ++
                  (b₁.reverse ++ [q] ++ p₁.reverse) := by
              have hrev := congrArg List.reverse hLr_eq
              simp only [List.nil_append, List.reverse_reverse] at hrev
              rw [hb_eq] at hrev
              simpa [List.append_assoc] using hrev
            have hL_orig2 : L =
                (p₃.reverse ++ [i] ++ b₂.reverse) ++ [r] ++
                  b₁.reverse ++ [q] ++ p₁.reverse := by
              simpa [List.append_assoc] using hL_orig
            exact ⟨hpw_strict p₃.reverse b₂.reverse (b₁.reverse ++ [q] ++ p₁.reverse) i r hL_orig,
              hpw_strict (p₃.reverse ++ [i] ++ b₂.reverse) b₁.reverse p₁.reverse r q hL_orig2⟩
      · simpa [List.foldlM_cons, step] using ih_cov ι' hrest i q hcl_qi

/-- **Lemma 2 (`lem-anfn`, `main.tex:222-240`)**: Given a set `S` of `n` colored points in `ℝ^d`
under any `L_p`-norm (`1 ≤ p ≤ ∞`, including Euclidean `p = 2`) where every point has a foreign
neighbor, `approxNearestForeignAlgo I ε` computes in `O_{d,ε}(n log n)` time a map `ann` assigning
every point a `(1 + ε)`-approximate nearest foreign neighbor in `S`. -/
theorem approxNearestForeignAlgo_spec {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}
    (I : IndexedPointSet d p C) {ε : ℝ} (hε : 0 < ε)
    (hfn : HasForeignNeighbor I.toFinset I.cl) :
    let res := approxNearestForeignAlgo I ε
    (∀ i : Fin I.size, IsApproxNearestForeign I.toFinset I.cl (1 + ε) (I.pt i) (I.pt (res.ret i))) ∧
    res.time ≤ anfnConst d ε * (I.size * Nat.clog 2 I.size + I.size + 1) := by
  classical
  have hresc := rescalePts_spec I
  let pts' := (rescalePts I).1
  let L := (rescalePts I).2
  let t := lsoScaleBits d ε
  let ht := lsoScaleBits_pos d ε
  let coords : Fin I.size → Fin d → ℝ := fun i k => pts' i k
  have hnonneg : ∀ i k, 0 ≤ coords i k := fun i k => (hresc.2.1 i k).1
  have hinj : Function.Injective coords := by
    intro i j hij
    apply I.pt_injective
    have hd0 : dist (pts' i) (pts' j) = 0 := by
      have : pts' i = pts' j := PiLp.ext (congrFun hij)
      rw [this, dist_self]
    have hd := hresc.2.2 i j
    rw [hd0, eq_comm, div_eq_zero_iff] at hd
    rcases hd with h | h
    · exact dist_eq_zero.mp h
    · linarith [hresc.1]
  let allParams : List (LSOParam d t) := (Finset.univ : Finset (LSOParam d t)).toList
  let clFn : Fin I.size → C := fun i => I.cl (I.pt i)
  let distFn : Fin I.size → Fin I.size → ℝ := fun i j => dist (I.pt i) (I.pt j)
  let foldRes : TimeM ℕ (Array (Option (Fin I.size))) :=
    allParams.foldlM (fun acc ι => lsoPass ht coords hnonneg hinj clFn distFn ι acc)
      (Array.replicate I.size none)
  have hsz : foldRes.ret.size = I.size := by
    rw [foldlM_lsoPass_size]
    simp
  have hfold := foldlM_lsoPass_spec ht coords hnonneg hinj clFn distFn allParams
    (Array.replicate I.size none) (by simp) (fun i w hw => by simp at hw)
  rcases hfold with ⟨htime, hsound, _, hcov⟩
  refine ⟨?_, ?_⟩
  · intro i
    have hfn_i := hasForeignNeighbor_iff.mp hfn (I.pt i) (I.pt_mem_toFinset i)
    obtain ⟨y, hyS, hcl_y, hy_eq⟩ := exists_foreign_dist_eq_exactPhi hfn_i
    obtain ⟨q, hq_eq⟩ := (I.mem_toFinset_iff y).mp hyS
    have hcl_qi : clFn q ≠ clFn i := by simpa [clFn, hq_eq] using hcl_y
    have hne_iq : pts' i ≠ pts' q := fun h => by
      have : i = q := hinj (funext fun k => congrFun (congrArg WithLp.ofLp h) k)
      exact hcl_qi (by rw [this])
    obtain ⟨ι, hlt_iq, hbet⟩ := lso_betweenness hε (hresc.2.1 i) (hresc.2.1 q) hne_iq
    have hι_mem : ι ∈ allParams := Finset.mem_toList.mpr (Finset.mem_univ ι)
    have hdir := (hcov ι hι_mem i q hcl_qi).2 hlt_iq
    obtain ⟨r, hcl_r, hr_case, w, hw_eq, hle_wr⟩ := hdir
    have hret_eq : (approxNearestForeignAlgo I ε).ret i = w := by
      change (foldRes.ret.getD i.1 none).getD i = w
      have hlt_sz : i.1 < foldRes.ret.size := by omega
      have hget : foldRes.ret.getD i.1 none = foldRes.ret[i.1]'hlt_sz := by
        simp [Array.getD, hlt_sz]
      rw [hget, hw_eq]
      rfl
    rw [hret_eq, isApproxNearestForeign_iff]
    refine ⟨I.pt_mem_toFinset w, hsound i w hw_eq, fun z hzS hcl_z => ?_⟩
    have hdist_iq_le : dist (I.pt i) (I.pt q) ≤ dist (I.pt i) z := by
      rw [hq_eq, hy_eq]
      exact exactPhi_le_dist hzS hcl_z
    have hdist_ir : dist (I.pt i) (I.pt r) ≤ (1 + ε) * dist (I.pt i) (I.pt q) := by
      rcases hr_case with rfl | ⟨h1, h2⟩
      · have hnn : 0 ≤ dist (I.pt i) (I.pt r) := dist_nonneg
        nlinarith
      · have hdist_rescaled : dist (pts' r) (pts' i) ≤ ε * dist (pts' i) (pts' q) ∨
            dist (pts' r) (pts' q) ≤ ε * dist (pts' i) (pts' q) :=
          hbet (pts' r) (hresc.2.1 r) h1 h2
        have hL_pos : 0 < L := hresc.1
        rcases hdist_rescaled with hclose_i | hclose_q
        · rw [hresc.2.2 r i, hresc.2.2 i q] at hclose_i
          have hclose_i' : dist (I.pt r) (I.pt i) / L ≤ (ε * dist (I.pt i) (I.pt q)) / L := by
            simpa [mul_div_assoc] using hclose_i
          have hci := (div_le_div_iff_of_pos_right hL_pos).mp hclose_i'
          rw [dist_comm] at hci
          nlinarith [dist_nonneg (x := I.pt i) (y := I.pt q)]
        · rw [hresc.2.2 r q, hresc.2.2 i q] at hclose_q
          have hclose_q' : dist (I.pt r) (I.pt q) / L ≤ (ε * dist (I.pt i) (I.pt q)) / L := by
            simpa [mul_div_assoc] using hclose_q
          have hcq := (div_le_div_iff_of_pos_right hL_pos).mp hclose_q'
          have htri := dist_triangle (I.pt i) (I.pt q) (I.pt r)
          rw [dist_comm (I.pt q) (I.pt r)] at htri
          linarith
    have hw_le : dist (I.pt i) (I.pt w) ≤ dist (I.pt i) (I.pt r) := hle_wr
    have h1ε : (0 : ℝ) ≤ 1 + ε := by linarith
    calc dist (I.pt i) (I.pt w)
        ≤ dist (I.pt i) (I.pt r) := hw_le
      _ ≤ (1 + ε) * dist (I.pt i) (I.pt q) := hdist_ir
      _ ≤ (1 + ε) * dist (I.pt i) z := mul_le_mul_of_nonneg_left hdist_iq_le h1ε
  · simp only [approxNearestForeignAlgo, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero]
    have hlen_params : allParams.length = lsoPassCount d ε := by
      simp only [allParams, lsoPassCount, Finset.length_toList, Finset.card_univ]
      rfl
    have htime_fold :
        foldRes.time ≤ lsoPassCount d ε * (I.size * Nat.clog 2 I.size + 2 * I.size) := by
      simpa [foldRes, hlen_params] using htime
    change d * I.size + I.size + 1 + (I.size + foldRes.time) ≤
      anfnConst d ε * (I.size * Nat.clog 2 I.size + I.size + 1)
    have hfold2 : foldRes.time ≤
        2 * lsoPassCount d ε * (I.size * Nat.clog 2 I.size + I.size + 1) := by
      calc foldRes.time
          ≤ lsoPassCount d ε * (I.size * Nat.clog 2 I.size + 2 * I.size) := htime_fold
        _ ≤ lsoPassCount d ε * (2 * (I.size * Nat.clog 2 I.size + I.size + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * lsoPassCount d ε * (I.size * Nat.clog 2 I.size + I.size + 1) := by ring
    have hlin : d * I.size + I.size + 1 + I.size ≤
        (d + 4) * (I.size * Nat.clog 2 I.size + I.size + 1) := by
      have hd_le : d * I.size ≤ d * (I.size * Nat.clog 2 I.size + I.size + 1) :=
        Nat.mul_le_mul_left d (by omega)
      have h4 : I.size + 1 + I.size ≤ 4 * (I.size * Nat.clog 2 I.size + I.size + 1) := by omega
      calc d * I.size + I.size + 1 + I.size
          = d * I.size + (I.size + 1 + I.size) := by ring
        _ ≤ d * (I.size * Nat.clog 2 I.size + I.size + 1) +
            4 * (I.size * Nat.clog 2 I.size + I.size + 1) := Nat.add_le_add hd_le h4
        _ = (d + 4) * (I.size * Nat.clog 2 I.size + I.size + 1) := by ring
    unfold anfnConst
    calc d * I.size + I.size + 1 + (I.size + foldRes.time)
        = (d * I.size + I.size + 1 + I.size) + foldRes.time := by ring
      _ ≤ (d + 4) * (I.size * Nat.clog 2 I.size + I.size + 1) +
          2 * lsoPassCount d ε * (I.size * Nat.clog 2 I.size + I.size + 1) :=
        Nat.add_le_add hlin hfold2
      _ = (2 * lsoPassCount d ε + d + 4) * (I.size * Nat.clog 2 I.size + I.size + 1) := by ring

end Papers.arxiv_2402_15837
