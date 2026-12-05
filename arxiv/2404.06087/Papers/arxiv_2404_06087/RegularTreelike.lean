module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2404_06087.ConfigModel

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Local Treelikeness Under Residual Configuration Edge Addition and Random Regular Models

This module proves **Lemma 4.3** (`main.tex:452-460`) and **Lemma 4.4** (`main.tex:462-487`) from
the configuration-model primitives in `ConfigModel.lean`:

- `expect_nonTreelike_residualConfig_le`: explicit non-asymptotic bound on expected non-treelike
  `l`-neighbourhoods after residual configuration-model edge addition.
- `lemma_4_5_edge_addition_preserves_treelike`: **Lemma 4.5** (`main.tex:452-460`).
- `lemma_4_6_regular_locally_treelike`: **Lemma 4.6** (`main.tex:462-487`).
-/

open Filter Topology TauCeti Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2404_06087

public section

/-! ### Cycle encoding and expectation bound for residual configuration edge addition -/

private noncomputable def enumEdgeOf {n q D : ℕ} (H₀ : UniformHypergraph q (Fin n))
    (v : Fin n) (idx : Fin D) : Finset (Fin n) := by
  classical
  let inc := H₀.edges.filter (v ∈ ·)
  exact if h : idx.1 < inc.card then (inc.equivFin.symm ⟨idx.1, h⟩).1 else ∅

private lemma exists_enumEdgeOf {n q D : ℕ} {H₀ : UniformHypergraph q (Fin n)}
    (hdeg : ∀ v, vertexDegree H₀ v ≤ D) {v : Fin n} {e : Finset (Fin n)}
    (he : e ∈ H₀.edges) (hv : v ∈ e) :
    ∃ idx : Fin D, enumEdgeOf H₀ v idx = e := by
  classical
  let inc := H₀.edges.filter (v ∈ ·)
  have hmem : e ∈ inc := Finset.mem_filter.mpr ⟨he, hv⟩
  let k := inc.equivFin ⟨e, hmem⟩
  have hk_lt : k.1 < D :=
    lt_of_lt_of_le k.2 (by simpa [inc, vertexDegree_eq_card_filter] using hdeg v)
  refine ⟨⟨k.1, hk_lt⟩, ?_⟩
  simp only [enumEdgeOf, inc, k.2, ↓reduceDIte]
  have heq : (⟨k.1, k.2⟩ : Fin inc.card) = k := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

private noncomputable def enumVertOf {n q : ℕ} (e : Finset (Fin n)) (v0 : Fin n)
    (idx : Fin q) : Fin n := by
  classical
  exact if h : idx.1 < e.card then (e.equivFin.symm ⟨idx.1, h⟩).1 else v0

private lemma exists_enumVertOf {n q : ℕ} {e : Finset (Fin n)} (hcard : e.card = q)
    (v0 : Fin n) {w : Fin n} (hw : w ∈ e) :
    ∃ idx : Fin q, enumVertOf e v0 idx = w := by
  classical
  let k := e.equivFin ⟨w, hw⟩
  refine ⟨⟨k.1, hcard ▸ k.2⟩, ?_⟩
  simp only [enumVertOf, k.2, ↓reduceDIte]
  have heq : (⟨k.1, k.2⟩ : Fin e.card) = k := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

private noncomputable def enumStubOf {n R D : ℕ} (owner : Fin R → Fin n) (h0 : Fin R)
    (v : Fin n) (idx : Fin D) : Fin R := by
  classical
  let st := Finset.univ.filter (fun h : Fin R ↦ owner h = v)
  exact if h : idx.1 < st.card then (st.equivFin.symm ⟨idx.1, h⟩).1 else h0

private lemma exists_enumStubOf {n R D : ℕ} {owner : Fin R → Fin n}
    (hr : ∀ v, (Finset.univ.filter (fun h : Fin R ↦ owner h = v)).card ≤ D)
    (h0 : Fin R) {v : Fin n} {h : Fin R} (hown : owner h = v) :
    ∃ idx : Fin D, enumStubOf owner h0 v idx = h := by
  classical
  let st := Finset.univ.filter (fun h : Fin R ↦ owner h = v)
  have hmem : h ∈ st := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hown⟩
  let k := st.equivFin ⟨h, hmem⟩
  have hk_lt : k.1 < D := lt_of_lt_of_le k.2 (hr v)
  refine ⟨⟨k.1, hk_lt⟩, ?_⟩
  simp only [enumStubOf, st, k.2, ↓reduceDIte]
  have heq : (⟨k.1, k.2⟩ : Fin st.card) = k := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

/-- Per-step code payload: `(Fin D × Fin R)` for a new (added) edge step, `(Fin D × Fin q)` for an
old (base) edge step. -/
private def StepType (R q D : ℕ) : Bool → Type
  | true => Fin D × Fin R
  | false => Fin D × Fin q

private instance instFintypeStepType (R q D : ℕ) : (b : Bool) → Fintype (StepType R q D b)
  | true => inferInstanceAs (Fintype (Fin D × Fin R))
  | false => inferInstanceAs (Fintype (Fin D × Fin q))

private def StepType.toNew {R q D : ℕ} {b : Bool} (hb : b = true) (s : StepType R q D b) :
    Fin D × Fin R := by
  subst hb; exact s

private def StepType.toOld {R q D : ℕ} {b : Bool} (hb : b = false) (s : StepType R q D b) :
    Fin D × Fin q := by
  subst hb; exact s

private def StepType.ofNew {R q D : ℕ} {b : Bool} (hb : b = true) (pr : Fin D × Fin R) :
    StepType R q D b := by
  subst hb; exact pr

private def StepType.ofOld {R q D : ℕ} {b : Bool} (hb : b = false) (pr : Fin D × Fin q) :
    StepType R q D b := by
  subst hb; exact pr

private lemma StepType.toNew_ofNew {R q D : ℕ} {b : Bool} (hb : b = true) (pr : Fin D × Fin R) :
    StepType.toNew (q := q) hb (StepType.ofNew (q := q) hb pr) = pr := by
  subst hb; rfl

private lemma StepType.toOld_ofOld {R q D : ℕ} {b : Bool} (hb : b = false) (pr : Fin D × Fin q) :
    StepType.toOld (R := R) hb (StepType.ofOld (R := R) hb pr) = pr := by
  subst hb; rfl

/-- Code space for a length-`k` cycle with closing edge new (`isNew : Fin (k - 1) → Bool` marking
which of the first `k - 1` steps use added edges). -/
private abbrev CycleCode (R q D k : ℕ) (isNew : Fin (k - 1) → Bool) :=
  Fin R × (∀ i : Fin (k - 1), StepType R q D (isNew i)) × Fin D

/-- Exact cardinality of `CycleCode R q D k isNew`: `R^t * D^k * q^(k - t)` where
`t = 1 + #{i | isNew i = true}`. -/
private lemma card_cycleCode {R q D k : ℕ} (hk : 1 ≤ k) (isNew : Fin (k - 1) → Bool) :
    Fintype.card (CycleCode R q D k isNew) =
      R ^ (1 + (Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i = true)).card) *
      D ^ k *
      q ^ (k - (1 + (Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i = true)).card)) := by
  classical
  let S := Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i = true)
  let Sc := Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i ≠ true)
  have hcard_sum : S.card + Sc.card = k - 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k - 1)))) (p := fun i ↦ isNew i = true)
    simpa [S, Sc, Finset.card_univ, Fintype.card_fin] using h
  have hsub : k - (1 + S.card) = Sc.card := by omega
  have hcard_true : Fintype.card (StepType R q D true) = D * R := by
    exact (Fintype.card_prod (Fin D) (Fin R)).trans (by simp)
  have hcard_false : Fintype.card (StepType R q D false) = D * q := by
    exact (Fintype.card_prod (Fin D) (Fin q)).trans (by simp)
  have hprod :
      (∏ i : Fin (k - 1), Fintype.card (StepType R q D (isNew i))) =
        (D * R) ^ S.card * (D * q) ^ Sc.card := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset (Fin (k - 1)))) (p := fun i ↦ isNew i = true)
      (f := fun i ↦ Fintype.card (StepType R q D (isNew i)))
    rw [← hsplit]
    have h1 : ∏ i ∈ S, Fintype.card (StepType R q D (isNew i)) = (D * R) ^ S.card := by
      calc ∏ i ∈ S, Fintype.card (StepType R q D (isNew i))
          = ∏ _i ∈ S, (D * R) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have htrue : isNew i = true := (Finset.mem_filter.mp hi).2
            rw [htrue, hcard_true]
        _ = (D * R) ^ S.card := Finset.prod_const _
    have h2 : ∏ i ∈ Sc, Fintype.card (StepType R q D (isNew i)) = (D * q) ^ Sc.card := by
      calc ∏ i ∈ Sc, Fintype.card (StepType R q D (isNew i))
          = ∏ _i ∈ Sc, (D * q) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hfalse : isNew i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
            rw [hfalse, hcard_false]
        _ = (D * q) ^ Sc.card := Finset.prod_const _
    rw [h1, h2]
  change Fintype.card (CycleCode R q D k isNew) = R ^ (1 + S.card) * D ^ k * q ^ (k - (1 + S.card))
  simp only [CycleCode, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hprod, hsub]
  rw [mul_pow, mul_pow, pow_add, pow_one]
  have hk_eq : k = 1 + S.card + Sc.card := by omega
  have hDk : D ^ k = D * D ^ S.card * D ^ Sc.card := by
    conv_lhs => rw [hk_eq]
    rw [pow_add, pow_add, pow_one]
  rw [hDk]
  ring

/-- Decode the vertex sequence `u 0, ..., u (k - 1)` from a `CycleCode`. -/
private noncomputable def decodeVert {n q R D k : ℕ} (H₀ : UniformHypergraph q (Fin n))
    (owner : Fin R → Fin n) (isNew : Fin (k - 1) → Bool)
    (code : CycleCode R q D k isNew) : ∀ j : ℕ, j < k → Fin n
  | 0, _ => owner code.1
  | j + 1, hj =>
    let uPrev := decodeVert H₀ owner isNew code j (by omega)
    let i : Fin (k - 1) := ⟨j, by omega⟩
    let step := code.2.1 i
    if hnew : isNew i = true then
      owner (StepType.toNew hnew step).2
    else
      let pr := StepType.toOld (Bool.eq_false_iff.mpr hnew) step
      let e := enumEdgeOf H₀ uPrev pr.1
      enumVertOf e uPrev pr.2

/-- Decode the list of stub pairs `(a, c)` for the new steps (first `k - 1` steps marked `isNew`,
plus the closing step `k - 1`). -/
private noncomputable def decodePairs {n q R D k : ℕ} (hk : 1 ≤ k)
    (H₀ : UniformHypergraph q (Fin n)) (owner : Fin R → Fin n)
    (isNew : Fin (k - 1) → Bool) (code : CycleCode R q D k isNew) : List (Fin R × Fin R) :=
  let stepPairs : List (Fin R × Fin R) :=
    (List.finRange (k - 1)).filterMap fun i ↦
      if hnew : isNew i = true then
        let uPrev := decodeVert H₀ owner isNew code i.1 (by have := i.2; omega)
        let pr := StepType.toNew hnew (code.2.1 i)
        some (enumStubOf owner code.1 uPrev pr.1, pr.2)
      else none
  let uLast := decodeVert H₀ owner isNew code (k - 1) (by omega)
  (enumStubOf owner code.1 uLast code.2.2, code.1) :: stepPairs

private lemma decodePairs_length {n q R D k : ℕ} (hk : 1 ≤ k)
    (H₀ : UniformHypergraph q (Fin n)) (owner : Fin R → Fin n)
    (isNew : Fin (k - 1) → Bool) (code : CycleCode R q D k isNew) :
    (decodePairs hk H₀ owner isNew code).length =
      1 + (Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i = true)).card := by
  classical
  simp only [decodePairs, List.length_cons]
  have hfm :
      ((List.finRange (k - 1)).filterMap fun i : Fin (k - 1) ↦
        if hnew : isNew i = true then
          let uPrev := decodeVert H₀ owner isNew code i.1 (by have := i.2; omega)
          let pr := StepType.toNew hnew (code.2.1 i)
          some (enumStubOf owner code.1 uPrev pr.1, pr.2)
        else none).length =
      ((List.finRange (k - 1)).filter (fun i ↦ isNew i)).length := by
    generalize (List.finRange (k - 1)) = L
    induction L with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : isNew a = true
      · simp [ha, ih]
      · simp [ha, ih]
  rw [hfm]
  have hcard :
      ((List.finRange (k - 1)).filter (fun i ↦ isNew i)).length =
        (Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i = true)).card := by
    have hnodup : ((List.finRange (k - 1)).filter (fun i ↦ isNew i)).Nodup :=
      (List.nodup_finRange (k - 1)).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  rw [hcard]; omega

/-- Predicate that a decoded list of stub pairs has all `2 * L.length` stubs pairwise distinct and
every pair lying in the same valid `q`-block of `σ`. -/
private def pairsMatchPerm (q R : ℕ) (L : List (Fin R × Fin R)) (σ : Equiv.Perm (Fin R)) : Prop :=
  (L.flatMap (fun p ↦ [p.1, p.2])).Nodup ∧
    ∀ p ∈ L, (σ.symm p.1).1 / q = (σ.symm p.2).1 / q ∧ (σ.symm p.1).1 / q < R / q

/-- Probability that `pairsMatchPerm q R L σ` holds under uniform `σ : Equiv.Perm (Fin R)`. -/
private lemma prob_pairsMatchPerm_le {q R : ℕ} (hq : 1 ≤ q) (L : List (Fin R × Fin R))
    (hR : 4 * L.length ≤ R) :
    ((uniformOfFintype (Equiv.Perm (Fin R))).toOuterMeasure
      {σ | pairsMatchPerm q R L σ}).toReal ≤
      (4 * (q : ℝ) / (R : ℝ)) ^ L.length := by
  classical
  by_cases hnd : (L.flatMap (fun p ↦ [p.1, p.2])).Nodup
  · let t := L.length
    let s : Fin (2 * t) → Fin R := fun idx ↦
      let p := L[idx.1 / 2]'(by have := idx.2; omega)
      if idx.1 % 2 = 0 then p.1 else p.2
    have hflat_len_gen : ∀ M : List (Fin R × Fin R),
        (M.flatMap (fun p ↦ [p.1, p.2])).length = 2 * M.length := by
      intro M
      induction M with
      | nil => simp
      | cons a l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        omega
    have hflat_len : (L.flatMap (fun p ↦ [p.1, p.2])).length = 2 * t := hflat_len_gen L
    have hflat_get : ∀ idx : Fin (2 * t),
        (L.flatMap (fun p ↦ [p.1, p.2]))[idx.1]'(by rw [hflat_len]; exact idx.2) = s idx := by
      intro idx
      suffices h : ∀ (M : List (Fin R × Fin R)) (j : ℕ) (hj : j < 2 * M.length),
          (M.flatMap (fun p ↦ [p.1, p.2]))[j]'(by rw [hflat_len_gen M]; exact hj) =
            if j % 2 = 0 then (M[j / 2]'(by omega)).1 else (M[j / 2]'(by omega)).2 by
        exact h L idx.1 idx.2
      intro M
      induction M with
      | nil => intro j hj; simp at hj
      | cons a l ih =>
        intro j hj
        match j with
        | 0 => simp
        | 1 => simp
        | j' + 2 =>
          have h1 : (j' + 2) % 2 = j' % 2 := by omega
          have h2 : (j' + 2) / 2 = j' / 2 + 1 := by omega
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
            h1, h2]
          exact ih j' (by simp at hj; omega)
    have hs_inj : Function.Injective s := by
      intro i j hij
      rw [← hflat_get i, ← hflat_get j] at hij
      have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i.1, by rw [hflat_len]; exact i.2⟩)
        (a₂ := ⟨j.1, by rw [hflat_len]; exact j.2⟩) hij)
      exact Fin.ext hidx
    have hsub : {σ : Equiv.Perm (Fin R) | pairsMatchPerm q R L σ} ⊆
        {σ : Equiv.Perm (Fin R) |
          ∀ i : Fin t,
            (σ.symm (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q =
              (σ.symm (s ⟨2 * i.1 + 1, by have := i.2; omega⟩)).1 / q ∧
            (σ.symm (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q < R / q} := by
      intro σ hσ i
      have hmem : L[i.1]'i.2 ∈ L := List.getElem_mem i.2
      have hp := hσ.2 (L[i.1]'i.2) hmem
      have hs0 : s ⟨2 * i.1, by have := i.2; omega⟩ = (L[i.1]'i.2).1 := by
        simp only [s, show (2 * i.1) % 2 = 0 by omega, ↓reduceIte,
          show (2 * i.1) / 2 = i.1 by omega]
      have hs1 : s ⟨2 * i.1 + 1, by have := i.2; omega⟩ = (L[i.1]'i.2).2 := by
        simp only [s, show ¬((2 * i.1 + 1) % 2 = 0) by omega, ↓reduceIte,
          show (2 * i.1 + 1) / 2 = i.1 by omega]
      rw [hs0, hs1]; exact hp
    have hmono := ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _))
      ((uniformOfFintype (Equiv.Perm (Fin R))).toOuterMeasure.mono hsub)
    exact hmono.trans (perm_prob_disjoint_pairs_in_blocks hq hR s hs_inj)
  · have hemp : {σ : Equiv.Perm (Fin R) | pairsMatchPerm q R L σ} = ∅ := by
      ext σ; simp [pairsMatchPerm, hnd]
    rw [hemp, toOuterMeasure_toReal_eq_sum_ite]
    simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity

/-- Every short Berge cycle in `residualConfigHypergraph H₀ owner σ` using at least one added edge
yields a matching `CycleCode` whose root `owner code.1` is one of the cycle's vertices. -/
private lemma exists_cycleCode_of_added_cycle {n q R D : ℕ} (hq : 1 ≤ q)
    {H₀ : UniformHypergraph q (Fin n)} {owner : Fin R → Fin n}
    (hdeg : ∀ v, vertexDegree H₀ v ≤ D)
    (hr : ∀ v, (Finset.univ.filter (fun h : Fin R ↦ owner h = v)).card ≤ D)
    {σ : Equiv.Perm (Fin R)} {k : ℕ} (hk2 : 2 ≤ k)
    {u : Fin k → Fin n} {g : Fin k → Finset (Fin n)}
    (hu_inj : Function.Injective u) (hg_inj : Function.Injective g)
    (hg_mem : ∀ i : Fin k, g i ∈ (residualConfigHypergraph H₀ owner σ).edges)
    (hinc : ∀ i : Fin k, u i ∈ g i ∧ u ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ g i)
    {i₀ : Fin k} (hnew0 : g i₀ ∉ H₀.edges) :
    ∃ (isNew : Fin (k - 1) → Bool) (code : CycleCode R q D k isNew),
      (∃ i : Fin k, u i = owner code.1) ∧
      pairsMatchPerm q R (decodePairs (by omega) H₀ owner isNew code) σ := by
  classical
  -- Rotate the cycle by `shift = (i₀ + 1) % k` so that the rotated index `k - 1` is `i₀`
  let rot : Fin k → Fin k := fun i ↦ ⟨(i.1 + i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hrot_inj : Function.Injective rot := by
    intro a b hab
    have hval : (a.1 + i₀.1 + 1) % k = (b.1 + i₀.1 + 1) % k := congrArg Fin.val hab
    apply Fin.ext
    have ha := a.2; have hb := b.2
    have h1 : (a.1 + i₀.1 + 1) % k = (b.1 + i₀.1 + 1) % k := hval
    -- Rewrite via modular cancellation
    have hmod_add : ∀ x < k, ((x + i₀.1 + 1) % k + (k - (i₀.1 + 1) % k)) % k = x := by
      intro x hx
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hm : (i₀.1 + 1) % k < k := Nat.mod_lt _ (by omega)
      have hdiv := Nat.div_add_mod (i₀.1 + 1) k
      have heq : x + i₀.1 + 1 + (k - (i₀.1 + 1) % k) = x + k * ((i₀.1 + 1) / k + 1) := by
        rw [mul_add, mul_one]; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have ea := hmod_add a.1 ha
    have eb := hmod_add b.1 hb
    rw [h1] at ea
    exact ea.symm.trans eb
  have hrot_last : rot ⟨k - 1, by omega⟩ = i₀ := by
    apply Fin.ext
    dsimp only [rot]
    have hi := i₀.2
    have heq : k - 1 + i₀.1 + 1 = i₀.1 + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  let u' : Fin k → Fin n := fun i ↦ u (rot i)
  let g' : Fin k → Finset (Fin n) := fun i ↦ g (rot i)
  have hu'_inj : Function.Injective u' := hu_inj.comp hrot_inj
  have hg'_inj : Function.Injective g' := hg_inj.comp hrot_inj
  have hinc' : ∀ i : Fin k, u' i ∈ g' i ∧
      u' ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ g' i := by
    intro i
    have h := hinc (rot i)
    have hnext : rot ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
        ⟨((rot i).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [rot]
      have h1 : ((i.1 + 1) % k + i₀.1 + 1) % k = (i.1 + 1 + i₀.1 + 1) % k := by
        rw [add_assoc ((i.1 + 1) % k), Nat.mod_add_mod, ← add_assoc]
      have h2 : ((i.1 + i₀.1 + 1) % k + 1) % k = (i.1 + i₀.1 + 1 + 1) % k := Nat.mod_add_mod _ _ _
      rw [h1, h2]; congr 1; ring
    dsimp only [u', g']
    rw [hnext]; exact h
  -- For every index `i : Fin k` with `g' i ∉ H₀.edges`, pick block `blk i` and stubs `aStub i,
  -- cStub i`
  have hnew_block : ∀ (i : Fin k), g' i ∉ H₀.edges →
      ∃ (b : Fin (R / q)) (a c : Fin R),
        configBlock owner σ b = g' i ∧
        owner a = u' i ∧ owner c = u' ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∧
        (σ.symm a).1 / q = b.1 ∧ (σ.symm c).1 / q = b.1 := by
    intro i hni
    have hmem_cb : g' i ∈ (configBlocksHypergraph (q := q) owner σ).edges := by
      have hmem := hg_mem (rot i)
      rw [residualConfigHypergraph_edges] at hmem
      rcases Finset.mem_union.mp hmem with h0 | hcb
      · exact absurd h0 hni
      · exact hcb
    rw [configBlocksHypergraph_edges] at hmem_cb
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem_cb).1 with ⟨b, _, hb_eq⟩
    have hu1 : u' i ∈ configBlock (q := q) owner σ b := hb_eq.symm ▸ (hinc' i).1
    have hu2 : u' ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ configBlock (q := q) owner σ b :=
      hb_eq.symm ▸ (hinc' i).2
    rcases (mem_configBlock_iff owner σ b _).mp hu1 with ⟨j₁, hj₁⟩
    rcases (mem_configBlock_iff owner σ b _).mp hu2 with ⟨j₂, hj₂⟩
    have hbound1 : b.1 * q + j₁.1 < R := by
      have hb := b.2; have hj := j₁.2
      have hle : (b.1 + 1) * q ≤ (R / q) * q := Nat.mul_le_mul_right q hb
      have hmul : (R / q) * q ≤ R := Nat.div_mul_le_self R q; nlinarith
    have hbound2 : b.1 * q + j₂.1 < R := by
      have hb := b.2; have hj := j₂.2
      have hle : (b.1 + 1) * q ≤ (R / q) * q := Nat.mul_le_mul_right q hb
      have hmul : (R / q) * q ≤ R := Nat.div_mul_le_self R q; nlinarith
    refine ⟨b, σ ⟨b.1 * q + j₁.1, hbound1⟩, σ ⟨b.1 * q + j₂.1, hbound2⟩, hb_eq, hj₁, hj₂, ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply]
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₁.2, add_zero]
    · simp only [Equiv.symm_apply_apply]
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₂.2, add_zero]
  have hlast_new : g' ⟨k - 1, by omega⟩ ∉ H₀.edges := by
    simpa [g', hrot_last] using hnew0
  obtain ⟨bLast, cLast, aLast, hbLast, hcLast_own, haLast_own, hbLast_c, hbLast_a⟩ :=
    hnew_block ⟨k - 1, by omega⟩ hlast_new
  have haLast_own0 : owner aLast = u' ⟨0, by omega⟩ := by
    have hmod : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hmod] using haLast_own
  let isNew : Fin (k - 1) → Bool := fun i ↦ decide (g' ⟨i.1, by omega⟩ ∉ H₀.edges)
  -- Choose the per-step code fields
  have hstep_choice : ∀ i : Fin (k - 1),
      ∃ s : StepType R q D (isNew i),
        (∀ hnew : isNew i = true,
          let pr := StepType.toNew hnew s
          let a := enumStubOf owner aLast (u' ⟨i.1, by omega⟩) pr.1
          let c := pr.2
          ∃ b : Fin (R / q), configBlock owner σ b = g' ⟨i.1, by omega⟩ ∧
            owner a = u' ⟨i.1, by omega⟩ ∧ owner c = u' ⟨i.1 + 1, by omega⟩ ∧
            (σ.symm a).1 / q = b.1 ∧ (σ.symm c).1 / q = b.1) ∧
        (∀ hnot : isNew i ≠ true,
          let pr := StepType.toOld (Bool.eq_false_iff.mpr hnot) s
          enumVertOf (enumEdgeOf H₀ (u' ⟨i.1, by omega⟩) pr.1) (u' ⟨i.1, by omega⟩) pr.2 =
            u' ⟨i.1 + 1, by omega⟩) := by
    intro i
    by_cases hnew : isNew i = true
    · have hni : g' ⟨i.1, by omega⟩ ∉ H₀.edges := of_decide_eq_true hnew
      obtain ⟨b, a, c, hb_eq, ha_own, hc_own, hba, hbc⟩ := hnew_block ⟨i.1, by omega⟩ hni
      obtain ⟨idxA, hidxA⟩ := exists_enumStubOf hr aLast ha_own
      have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
      have hc_own' : owner c = u' ⟨i.1 + 1, by omega⟩ := by simpa [hmod] using hc_own
      refine ⟨StepType.ofNew hnew (idxA, c), ?_, fun hnot ↦ absurd hnew hnot⟩
      intro hnew'
      dsimp only
      rw [StepType.toNew_ofNew (q := q) hnew (idxA, c)]
      exact ⟨b, hb_eq, hidxA.symm ▸ ha_own, hc_own', hidxA.symm ▸ hba, hbc⟩
    · have hmem0 : g' ⟨i.1, by omega⟩ ∈ H₀.edges := by
        have hfalse : decide (g' ⟨i.1, by omega⟩ ∉ H₀.edges) = false := Bool.eq_false_iff.mpr hnew
        exact Classical.not_not.mp (of_decide_eq_false hfalse)
      obtain ⟨idxE, hidxE⟩ := exists_enumEdgeOf hdeg hmem0 (hinc' ⟨i.1, by omega⟩).1
      have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
      have hu_next : u' ⟨i.1 + 1, by omega⟩ ∈ g' ⟨i.1, by omega⟩ := by
        simpa [hmod] using (hinc' ⟨i.1, by omega⟩).2
      obtain ⟨idxV, hidxV⟩ := exists_enumVertOf (H₀.edge_card _ hmem0)
        (u' ⟨i.1, by omega⟩) hu_next
      have hfalse : isNew i = false := Bool.eq_false_iff.mpr hnew
      refine ⟨StepType.ofOld hfalse (idxE, idxV), fun hn ↦ absurd hn hnew, fun _ ↦ ?_⟩
      dsimp only
      rw [StepType.toOld_ofOld (R := R) hfalse (idxE, idxV), hidxE, hidxV]
  obtain ⟨idxCLast, hidxCLast⟩ := exists_enumStubOf hr aLast hcLast_own
  let code : CycleCode R q D k isNew :=
    (aLast, fun i ↦ Classical.choose (hstep_choice i), idxCLast)
  have hdecVert : ∀ (j : ℕ) (hj : j < k),
      decodeVert H₀ owner isNew code j hj = u' ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [decodeVert, code, haLast_own0]
    | succ j ih =>
      intro hj
      let i : Fin (k - 1) := ⟨j, by omega⟩
      have hprev : decodeVert H₀ owner isNew code j (by omega) = u' ⟨j, by omega⟩ := ih (by omega)
      dsimp only [decodeVert]
      split_ifs with hnew
      · have hspec := (Classical.choose_spec (hstep_choice i)).1 hnew
        rcases hspec with ⟨_, _, _, hc_own, _, _⟩
        exact hc_own
      · have hspec := (Classical.choose_spec (hstep_choice i)).2 hnew
        simpa only [hprev, code] using hspec
  refine ⟨isNew, code, ⟨rot ⟨0, by omega⟩, haLast_own0.symm⟩, ?_, ?_⟩
  · -- Prove `(L.flatMap fun p ↦ [p.1, p.2]).Nodup` via block-index + owner separation
    let L := decodePairs (by omega) H₀ owner isNew code
    have hpair_prop : ∀ (i : Fin (k - 1)) (hnew : isNew i = true),
        let uPrev := decodeVert H₀ owner isNew code i.1 (by have := i.2; omega)
        let pr := StepType.toNew hnew (code.2.1 i)
        let a := enumStubOf owner aLast uPrev pr.1
        let c := pr.2
        a ≠ c ∧
        (σ.symm a).1 / q = (σ.symm c).1 / q ∧
        (σ.symm a).1 / q < R / q ∧
        configBlock (q := q) owner σ ⟨(σ.symm a).1 / q, by
          obtain ⟨b, _, _, _, hba, _⟩ := (Classical.choose_spec (hstep_choice i)).1 hnew
          dsimp only [a, uPrev, pr]
          rw [hdecVert i.1 (by have := i.2; omega), hba]; exact b.2⟩ = g' ⟨i.1, by omega⟩ := by
      intro i hnew
      have hi2 := i.2
      have hspec := (Classical.choose_spec (hstep_choice i)).1 hnew
      obtain ⟨b, hb_eq, ha_own, hc_own, hba, hbc⟩ := hspec
      have hprev : decodeVert H₀ owner isNew code i.1 (by omega) = u' ⟨i.1, by omega⟩ :=
        hdecVert i.1 (by omega)
      have hne : enumStubOf owner aLast (decodeVert H₀ owner isNew code i.1 (by omega))
          (StepType.toNew hnew (code.2.1 i)).1 ≠ (StepType.toNew hnew (code.2.1 i)).2 := by
        intro heq
        have hown_eq := congrArg owner heq
        rw [hprev] at hown_eq
        rw [ha_own, hc_own] at hown_eq
        have hfin := congrArg Fin.val (hu'_inj hown_eq)
        dsimp only at hfin; omega
      have hba' : (σ.symm (enumStubOf owner aLast
          (decodeVert H₀ owner isNew code i.1 (by omega))
          (StepType.toNew hnew (code.2.1 i)).1)).1 / q = b.1 := by rw [hprev]; exact hba
      refine ⟨hne, hba'.trans hbc.symm, hba' ▸ b.2, ?_⟩
      have hb_fin : (⟨(σ.symm (enumStubOf owner aLast
          (decodeVert H₀ owner isNew code i.1 (by omega))
          (StepType.toNew hnew (code.2.1 i)).1)).1 / q, hba' ▸ b.2⟩ : Fin (R / q)) = b :=
        Fin.ext hba'
      rw [hb_fin]; exact hb_eq
    -- Prove `Nodup` of `L.flatMap (fun p ↦ [p.1, p.2])` directly via distinct edges `g' i`
    have hstub_edge : ∀ (s1 s2 : Fin R) (b1 b2 : Fin (R / q)),
        (σ.symm s1).1 / q = b1.1 → (σ.symm s2).1 / q = b2.1 →
        configBlock owner σ b1 ≠ configBlock owner σ b2 → s1 ≠ s2 := by
      intro s1 s2 b1 b2 h1 h2 hne heq
      subst heq
      have hb : b1 = b2 := Fin.ext (h1.symm.trans h2)
      exact hne (congrArg (configBlock owner σ) hb)
    have hlast_ne : enumStubOf owner aLast
        (decodeVert H₀ owner isNew code (k - 1) (by omega)) idxCLast ≠ aLast := by
      intro heq
      have hown_eq := congrArg owner heq
      rw [hdecVert (k - 1) (by omega), hidxCLast, hcLast_own, haLast_own0] at hown_eq
      have hfin := congrArg Fin.val (hu'_inj hown_eq)
      dsimp only at hfin; omega
    have hstep_nodup : ∀ (is : List (Fin (k - 1))), is.Nodup →
        ((is.filterMap fun i ↦
          if hnew : isNew i = true then
            let uPrev := decodeVert H₀ owner isNew code i.1 (by have := i.2; omega)
            let pr := StepType.toNew hnew (code.2.1 i)
            some (enumStubOf owner aLast uPrev pr.1, pr.2)
          else none).flatMap (fun p ↦ [p.1, p.2])).Nodup ∧
        ∀ s ∈ (is.filterMap fun i ↦
          if hnew : isNew i = true then
            let uPrev := decodeVert H₀ owner isNew code i.1 (by have := i.2; omega)
            let pr := StepType.toNew hnew (code.2.1 i)
            some (enumStubOf owner aLast uPrev pr.1, pr.2)
          else none).flatMap (fun p ↦ [p.1, p.2]),
          ∃ i ∈ is, ∃ b : Fin (R / q), (σ.symm s).1 / q = b.1 ∧
            configBlock owner σ b = g' ⟨i.1, by omega⟩ := by
      intro is
      induction is with
      | nil => intro _; simp
      | cons a l ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hl_nd⟩
        obtain ⟨hl_flat, hl_mem⟩ := ih hl_nd
        by_cases hnew : isNew a = true
        · simp only [List.filterMap_cons, hnew, ↓reduceDIte, List.flatMap_cons, List.cons_append,
            List.nil_append, List.nodup_cons]
          obtain ⟨hne_ac, hba_eq, hba_lt, hbg_eq⟩ := hpair_prop a hnew
          have hnot_in : ∀ s, (σ.symm s).1 / q = (σ.symm (enumStubOf owner aLast
              (decodeVert H₀ owner isNew code a.1 (by have := a.2; omega))
              (StepType.toNew hnew (code.2.1 a)).1)).1 / q →
              s ∉ (l.filterMap fun i ↦
                if hnew : isNew i = true then
                  let uPrev := decodeVert H₀ owner isNew code i.1 (by have := i.2; omega)
                  let pr := StepType.toNew hnew (code.2.1 i)
                  some (enumStubOf owner aLast uPrev pr.1, pr.2)
                else none).flatMap (fun p ↦ [p.1, p.2]) := by
            intro s hs hmem
            obtain ⟨i, hi_l, b', hb', hbg'⟩ := hl_mem s hmem
            have hne_g : g' ⟨a.1, by omega⟩ ≠ g' ⟨i.1, by omega⟩ := by
              intro hg_eq
              have hfin := congrArg Fin.val (hg'_inj hg_eq)
              dsimp only at hfin
              exact ha_not (Fin.ext hfin ▸ hi_l)
            exact hstub_edge s s ⟨_, hba_lt⟩ b' hs hb' (by rw [hbg_eq, hbg']; exact hne_g) rfl
          refine ⟨⟨?_, ?_, hl_flat⟩, ?_⟩
          · intro hm
            rcases List.mem_cons.mp hm with heq | hrest
            · exact hne_ac heq
            · exact hnot_in _ rfl hrest
          · exact hnot_in _ hba_eq.symm
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨a, List.mem_cons_self .., ⟨_, hba_lt⟩, rfl, hbg_eq⟩
            · rcases List.mem_cons.mp hs' with rfl | hs''
              · exact ⟨a, List.mem_cons_self .., ⟨_, hba_lt⟩, hba_eq.symm, hbg_eq⟩
              · obtain ⟨i, hi, b', hb', hbg'⟩ := hl_mem s hs''
                exact ⟨i, List.mem_cons_of_mem _ hi, b', hb', hbg'⟩
        · simp only [List.filterMap_cons]
          split_ifs
          refine ⟨hl_flat, fun s hs ↦ ?_⟩
          obtain ⟨i, hi, b', hb', hbg'⟩ := hl_mem s hs
          exact ⟨i, List.mem_cons_of_mem _ hi, b', hb', hbg'⟩
    obtain ⟨hfr_nd, hfr_mem⟩ := hstep_nodup (List.finRange (k - 1)) (List.nodup_finRange (k - 1))
    simp only [decodePairs, code, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons]
    have hnot_last : ∀ s, (σ.symm s).1 / q = bLast.1 →
        s ∉ ((List.finRange (k - 1)).filterMap fun i ↦
          if hnew : isNew i = true then
            let uPrev := decodeVert H₀ owner isNew code i.1 (by have := i.2; omega)
            let pr := StepType.toNew hnew (code.2.1 i)
            some (enumStubOf owner aLast uPrev pr.1, pr.2)
          else none).flatMap (fun p ↦ [p.1, p.2]) := by
      intro s hs hmem
      obtain ⟨i, _, b', hb', hbg'⟩ := hfr_mem s hmem
      have hne_g : g' ⟨k - 1, by omega⟩ ≠ g' ⟨i.1, by omega⟩ := by
        intro hg_eq
        have hfin := congrArg Fin.val (hg'_inj hg_eq)
        dsimp only at hfin; have := i.2; omega
      exact hstub_edge s s bLast b' hs hb' (by rw [hbLast, hbg']; exact hne_g) rfl
    refine ⟨?_, ?_, hfr_nd⟩
    · intro hm
      rcases List.mem_cons.mp hm with heq | hrest
      · exact hlast_ne heq
      · refine hnot_last _ ?_ hrest
        rw [hdecVert (k - 1) (by omega), hidxCLast]; exact hbLast_c
    · exact hnot_last aLast hbLast_a
  · -- Prove every pair in `decodePairs` lies in a matching valid `q`-block of `σ`
    intro p hp
    simp only [decodePairs, code, List.mem_cons, List.mem_filterMap, List.mem_finRange,
      true_and] at hp
    rcases hp with rfl | ⟨i, hi⟩
    · rw [hdecVert (k - 1) (by omega), hidxCLast]
      exact ⟨hbLast_c.trans hbLast_a.symm, hbLast_c ▸ bLast.2⟩
    · split_ifs at hi with hnew
      simp only [Option.some.injEq] at hi
      subst hi
      obtain ⟨b, _, _, _, hba, hbc⟩ := (Classical.choose_spec (hstep_choice i)).1 hnew
      change (σ.symm (enumStubOf owner aLast
          (decodeVert H₀ owner isNew code i.1 (by have := i.2; omega))
          (StepType.toNew hnew (code.2.1 i)).1)).1 / q =
        (σ.symm (StepType.toNew hnew (code.2.1 i)).2).1 / q ∧
        (σ.symm (enumStubOf owner aLast
          (decodeVert H₀ owner isNew code i.1 (by have := i.2; omega))
          (StepType.toNew hnew (code.2.1 i)).1)).1 / q < R / q
      rw [hdecVert i.1 (by have := i.2; omega)]
      exact ⟨hba.trans hbc.symm, hba ▸ b.2⟩

/-- Elementary bound `q * (8 * l + 4) ≤ (8 * q * D + 2) ^ (2 * l + 2)` for `2 ≤ q`, `1 ≤ D`. -/
private lemma small_R_bound_le {q D l : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) :
    (q : ℝ) * ((8 * l + 4 : ℕ) : ℝ) ≤ ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2) := by
  have hnat : q * (8 * l + 4) ≤ (8 * q * D + 2) ^ (2 * l + 2) := by
    have h4 : 8 * l + 4 ≤ 4 ^ (l + 1) := by
      induction l with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ]
        omega
    have hbase4 : 4 ≤ 8 * q * D + 2 := by nlinarith
    have hbaseq : q ≤ 8 * q * D + 2 := by nlinarith
    calc q * (8 * l + 4) ≤ q * 4 ^ (l + 1) := Nat.mul_le_mul_left q h4
      _ ≤ (8 * q * D + 2) * (8 * q * D + 2) ^ (l + 1) :=
          Nat.mul_le_mul hbaseq (Nat.pow_le_pow_left hbase4 _)
      _ = (8 * q * D + 2) ^ (l + 2) := by rw [← pow_succ']
      _ ≤ (8 * q * D + 2) ^ (2 * l + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast hnat

/-- **Non-asymptotic expectation bound for residual configuration edge addition**:
for any `q ≥ 2`, `D ≥ 1`, base hypergraph `H₀`, and stub-ownership map `owner : Fin R → Fin n`
satisfying `∀ v, vertexDegree H₀ v + #{h | owner h = v} ≤ D`, under uniform
`σ : Equiv.Perm (Fin R)`:
`E_σ[#{v | ¬ IsTreelikeAt (residualConfigHypergraph H₀ owner σ) v l}] ≤
  (q D + 1)^l * #{u | ¬ IsTreelikeAt H₀ u (2l + 1)} + (q D + 1)^l * (8 q D + 2)^(2l + 2)`. -/
theorem expect_nonTreelike_residualConfig_le {n q R D : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D)
    (H₀ : UniformHypergraph q (Fin n)) (owner : Fin R → Fin n)
    (hdeg_sum : ∀ v : Fin n,
      vertexDegree H₀ v + (Finset.univ.filter (fun h : Fin R ↦ owner h = v)).card ≤ D)
    (l : ℕ) :
    let μ := uniformOfFintype (Equiv.Perm (Fin R))
    ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal *
      ((by classical exact
        (Finset.univ.filter
          (fun v : Fin n ↦ ¬ IsTreelikeAt (residualConfigHypergraph H₀ owner σ) v l)).card
        : ℕ) : ℝ) ≤
      ((q * D + 1 : ℕ) : ℝ) ^ l *
        ((by classical exact
          (Finset.univ.filter (fun u : Fin n ↦ ¬ IsTreelikeAt H₀ u (2 * l + 1))).card
          : ℕ) : ℝ) +
      ((q * D + 1 : ℕ) : ℝ) ^ l * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2) := by
  classical
  intro μ
  have hdeg0 : ∀ v : Fin n, vertexDegree H₀ v ≤ D :=
    fun v ↦ le_trans (Nat.le_add_right _ _) (hdeg_sum v)
  have hr : ∀ v : Fin n, (Finset.univ.filter (fun h : Fin R ↦ owner h = v)).card ≤ D :=
    fun v ↦ le_trans (Nat.le_add_left _ _) (hdeg_sum v)
  have hdeg_tot : ∀ σ : Equiv.Perm (Fin R), ∀ v : Fin n,
      vertexDegree (residualConfigHypergraph H₀ owner σ) v ≤ D := fun σ v ↦
    (vertexDegree_residualConfigHypergraph_le (by omega) H₀ owner σ v).trans (hdeg_sum v)
  let badBase : Finset (Fin n) :=
    Finset.univ.filter (fun u : Fin n ↦ ¬ IsTreelikeAt H₀ u (2 * l + 1))
  by_cases hR_small : R < 8 * l + 4
  · -- Deterministic bound when `R < 8 * l + 4`: added edges touch `≤ q * (8 * l + 4)` vertices
    have hdet : ∀ σ : Equiv.Perm (Fin R),
        ((Finset.univ.filter
          (fun v : Fin n ↦ ¬ IsTreelikeAt (residualConfigHypergraph H₀ owner σ) v l)).card : ℝ) ≤
          ((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ) +
          ((q * D + 1 : ℕ) : ℝ) ^ l * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2) := by
      intro σ
      let H := residualConfigHypergraph H₀ owner σ
      let addedVerts : Finset (Fin n) := (configBlocksHypergraph (q := q) owner σ).edges.biUnion id
      have hadded_card : addedVerts.card ≤ q * (8 * l + 4) := by
        calc addedVerts.card
            ≤ ∑ e ∈ (configBlocksHypergraph (q := q) owner σ).edges, e.card :=
              Finset.card_biUnion_le
          _ = ∑ _e ∈ (configBlocksHypergraph (q := q) owner σ).edges, q :=
              Finset.sum_congr rfl fun e he ↦
                (configBlocksHypergraph (q := q) owner σ).edge_card e he
          _ = (configBlocksHypergraph (q := q) owner σ).edges.card * q := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (R / q) * q := by
              refine Nat.mul_le_mul_right q ?_
              calc (configBlocksHypergraph (q := q) owner σ).edges.card
                  ≤ (Finset.univ.image (configBlock (q := q) owner σ)).card := by
                      rw [configBlocksHypergraph_edges]; exact Finset.card_filter_le _ _
                _ ≤ (Finset.univ : Finset (Fin (R / q))).card := Finset.card_image_le
                _ = R / q := by rw [Finset.card_univ, Fintype.card_fin]
          _ ≤ R := Nat.div_mul_le_self R q
          _ ≤ q * (8 * l + 4) := by nlinarith
      have hsub : Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt H v l) ⊆
          badBase.biUnion (fun u ↦ pBallVerts H u l) ∪
            addedVerts.biUnion (fun u ↦ pBallVerts H u l) := by
        intro v hv
        have hnot : ¬ IsTreelikeAt H v l := (Finset.mem_filter.mp hv).2
        obtain ⟨k, hkle, hk2, u, g, hu_inj, hg_inj, hu_ball, hg_ball, hinc⟩ :=
          exists_short_cycle_in_ball_of_not_treelike (by omega) H v l hnot
        by_cases hall : ∀ i : Fin k, g i ∈ H₀.edges
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u ⟨0, by omega⟩, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_isTreelikeAt_base_of_old_cycle hk2 hkle hu_inj hg_inj hall hinc⟩
          · rw [mem_pBallVerts_iff, hypergraphDist_comm]
            exact (mem_pBallVerts_iff H v _ l).mp (hu_ball ⟨0, by omega⟩)
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hmem_cb : g i₀ ∈ (configBlocksHypergraph (q := q) owner σ).edges := by
            have hmem := (hg_ball i₀).2
            rw [residualConfigHypergraph_edges] at hmem
            rcases Finset.mem_union.mp hmem with h0 | hcb
            · exact absurd h0 hi₀
            · exact hcb
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u i₀, ?_, ?_⟩)
          · exact Finset.mem_biUnion.mpr ⟨g i₀, hmem_cb, (hinc i₀).1⟩
          · rw [mem_pBallVerts_iff, hypergraphDist_comm]
            exact (mem_pBallVerts_iff H v _ l).mp (hu_ball i₀)
      have hcard_nat :
          (Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt H v l)).card ≤
            badBase.card * (q * D + 1) ^ l + addedVerts.card * (q * D + 1) ^ l := by
        calc (Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt H v l)).card
            ≤ (badBase.biUnion (fun u ↦ pBallVerts H u l) ∪
                addedVerts.biUnion (fun u ↦ pBallVerts H u l)).card := Finset.card_le_card hsub
          _ ≤ (badBase.biUnion (fun u ↦ pBallVerts H u l)).card +
                (addedVerts.biUnion (fun u ↦ pBallVerts H u l)).card := Finset.card_union_le _ _
          _ ≤ (∑ u ∈ badBase, (pBallVerts H u l).card) +
                (∑ u ∈ addedVerts, (pBallVerts H u l).card) :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
          _ ≤ (∑ _u ∈ badBase, (q * D + 1) ^ l) + (∑ _u ∈ addedVerts, (q * D + 1) ^ l) :=
              Nat.add_le_add
                (Finset.sum_le_sum fun u _ ↦ card_pBallVerts_le_of_maxDeg H (hdeg_tot σ) u l)
                (Finset.sum_le_sum fun u _ ↦ card_pBallVerts_le_of_maxDeg H (hdeg_tot σ) u l)
          _ = badBase.card * (q * D + 1) ^ l + addedVerts.card * (q * D + 1) ^ l := by
              simp [Finset.sum_const, smul_eq_mul]
      have hcardR :
          ((Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt H v l)).card : ℝ) ≤
            ((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ) +
            ((q * D + 1 : ℕ) : ℝ) ^ l * ((q : ℝ) * ((8 * l + 4 : ℕ) : ℝ)) := by
        have h1 : (Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt H v l)).card ≤
            (q * D + 1) ^ l * badBase.card + (q * D + 1) ^ l * (q * (8 * l + 4)) := by
          have := Nat.mul_le_mul_right ((q * D + 1) ^ l) hadded_card
          nlinarith
        exact_mod_cast h1
      have hsm := small_R_bound_le (l := l) hq hD
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (q * D + 1)) l]
    have hsum1 : ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal = 1 := by
      have h := PMF.tsum_coe μ
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    calc ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal *
          ((Finset.univ.filter
            (fun v : Fin n ↦ ¬ IsTreelikeAt (residualConfigHypergraph H₀ owner σ) v l)).card : ℝ)
        ≤ ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal *
            (((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ) +
              ((q * D + 1 : ℕ) : ℝ) ^ l * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2)) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hdet σ) ENNReal.toReal_nonneg
      _ = (∑ σ : Equiv.Perm (Fin R), (μ σ).toReal) *
            (((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ) +
              ((q * D + 1 : ℕ) : ℝ) ^ l * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2)) := by
          rw [← Finset.sum_mul]
      _ = ((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ) +
            ((q * D + 1 : ℕ) : ℝ) ^ l * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2) := by
          rw [hsum1, one_mul]
  · -- Main case: `8 * l + 4 ≤ R` (so `4 * k ≤ R` for every `k ≤ 2 * l + 1`)
    have hR_ge : 8 * l + 4 ≤ R := Nat.le_of_not_lt hR_small
    -- Pointwise bound on bad vertices via `badBase` + matching `CycleCode`s
    let matchCount (σ : Equiv.Perm (Fin R)) : ℕ :=
      ∑ k ∈ Finset.Icc 2 (2 * l + 1),
        ∑ isNew : Fin (k - 1) → Bool,
          (Finset.univ.filter (fun code : CycleCode R q D k isNew ↦
            if hk : 1 ≤ k then
              pairsMatchPerm q R (decodePairs hk H₀ owner isNew code) σ
            else False)).card
    have hpt_bad : ∀ σ : Equiv.Perm (Fin R),
        (Finset.univ.filter
          (fun v : Fin n ↦ ¬ IsTreelikeAt (residualConfigHypergraph H₀ owner σ) v l)).card ≤
          (q * D + 1) ^ l * badBase.card + (q * D + 1) ^ l * matchCount σ := by
      intro σ
      let H := residualConfigHypergraph H₀ owner σ
      let addedRoots : Finset (Fin n) :=
        (Finset.Icc 2 (2 * l + 1)).biUnion fun k ↦
          Finset.univ.biUnion fun isNew : Fin (k - 1) → Bool ↦
            (Finset.univ.filter (fun code : CycleCode R q D k isNew ↦
              if hk : 1 ≤ k then
                pairsMatchPerm q R (decodePairs hk H₀ owner isNew code) σ
              else False)).image (fun code ↦ owner code.1)
      have hroots_card : addedRoots.card ≤ matchCount σ := by
        calc addedRoots.card
            ≤ ∑ k ∈ Finset.Icc 2 (2 * l + 1),
                (Finset.univ.biUnion fun isNew : Fin (k - 1) → Bool ↦
                  (Finset.univ.filter (fun code : CycleCode R q D k isNew ↦
                    if hk : 1 ≤ k then
                      pairsMatchPerm q R (decodePairs hk H₀ owner isNew code) σ
                    else False)).image (fun code ↦ owner code.1)).card := Finset.card_biUnion_le
          _ ≤ ∑ k ∈ Finset.Icc 2 (2 * l + 1),
                ∑ isNew : Fin (k - 1) → Bool,
                  ((Finset.univ.filter (fun code : CycleCode R q D k isNew ↦
                    if hk : 1 ≤ k then
                      pairsMatchPerm q R (decodePairs hk H₀ owner isNew code) σ
                    else False)).image (fun code ↦ owner code.1)).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
          _ ≤ matchCount σ :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      have hsub : Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt H v l) ⊆
          badBase.biUnion (fun u ↦ pBallVerts H u l) ∪
            addedRoots.biUnion (fun u ↦ pBallVerts H u l) := by
        intro v hv
        have hnot : ¬ IsTreelikeAt H v l := (Finset.mem_filter.mp hv).2
        obtain ⟨k, hkle, hk2, u, g, hu_inj, hg_inj, hu_ball, hg_ball, hinc⟩ :=
          exists_short_cycle_in_ball_of_not_treelike (by omega) H v l hnot
        by_cases hall : ∀ i : Fin k, g i ∈ H₀.edges
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u ⟨0, by omega⟩, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_isTreelikeAt_base_of_old_cycle hk2 hkle hu_inj hg_inj hall hinc⟩
          · rw [mem_pBallVerts_iff, hypergraphDist_comm]
            exact (mem_pBallVerts_iff H v _ l).mp (hu_ball ⟨0, by omega⟩)
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          obtain ⟨isNew, code, ⟨i₁, hi₁⟩, hmatch⟩ :=
            exists_cycleCode_of_added_cycle (by omega) hdeg0 hr hk2 hu_inj hg_inj
              (fun i ↦ (hg_ball i).2) hinc hi₀
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨owner code.1, ?_, ?_⟩)
          · simp only [addedRoots, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and,
              Finset.mem_image, Finset.mem_filter]
            refine ⟨k, ⟨hk2, hkle⟩, isNew, code, ?_, rfl⟩
            simp only [show 1 ≤ k by omega, ↓reduceDIte]
            exact hmatch
          · rw [mem_pBallVerts_iff, hypergraphDist_comm, ← hi₁]
            exact (mem_pBallVerts_iff H v _ l).mp (hu_ball i₁)
      calc (Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt H v l)).card
          ≤ (badBase.biUnion (fun u ↦ pBallVerts H u l) ∪
              addedRoots.biUnion (fun u ↦ pBallVerts H u l)).card := Finset.card_le_card hsub
        _ ≤ (badBase.biUnion (fun u ↦ pBallVerts H u l)).card +
              (addedRoots.biUnion (fun u ↦ pBallVerts H u l)).card := Finset.card_union_le _ _
        _ ≤ (∑ u ∈ badBase, (pBallVerts H u l).card) +
              (∑ u ∈ addedRoots, (pBallVerts H u l).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ _u ∈ badBase, (q * D + 1) ^ l) + (∑ _u ∈ addedRoots, (q * D + 1) ^ l) :=
            Nat.add_le_add
              (Finset.sum_le_sum fun u _ ↦ card_pBallVerts_le_of_maxDeg H (hdeg_tot σ) u l)
              (Finset.sum_le_sum fun u _ ↦ card_pBallVerts_le_of_maxDeg H (hdeg_tot σ) u l)
        _ = (q * D + 1) ^ l * badBase.card + (q * D + 1) ^ l * addedRoots.card := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ (q * D + 1) ^ l * badBase.card + (q * D + 1) ^ l * matchCount σ :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hroots_card) _
    -- Bound `E_σ[matchCount σ]`
    have hexp_match :
        ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal * (matchCount σ : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 (2 * l + 1), ((2 : ℝ) ^ (k - 1) * (4 * (q : ℝ) * (D : ℝ)) ^ k) := by
      have hswap :
          ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal * (matchCount σ : ℝ) =
            ∑ k ∈ Finset.Icc 2 (2 * l + 1),
              ∑ isNew : Fin (k - 1) → Bool,
                ∑ code : CycleCode R q D k isNew,
                  (μ.toOuterMeasure {σ | if hk : 1 ≤ k then
                    pairsMatchPerm q R (decodePairs hk H₀ owner isNew code) σ
                  else False}).toReal := by
        simp_rw [toOuterMeasure_toReal_eq_sum_ite]
        trans ∑ σ : Equiv.Perm (Fin R),
            ∑ k ∈ Finset.Icc 2 (2 * l + 1),
              ∑ isNew : Fin (k - 1) → Bool,
                ∑ code : CycleCode R q D k isNew,
                  (μ σ).toReal * (if σ ∈ {σ | if hk : 1 ≤ k then
                    pairsMatchPerm q R (decodePairs hk H₀ owner isNew code) σ else False}
                    then 1 else 0)
        · refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [matchCount, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun isNew _ ↦ ?_
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun code _ ↦ by
            simp only [Set.mem_ofPred_eq, hk1, ↓reduceDIte]
            split_ifs <;> simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun isNew _ ↦ Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkle : k ≤ 2 * l + 1 := (Finset.mem_Icc.mp hk).2
      have hk1 : 1 ≤ k := by omega
      have hinner : ∀ isNew : Fin (k - 1) → Bool,
          ∑ code : CycleCode R q D k isNew,
            (μ.toOuterMeasure {σ | if hk' : 1 ≤ k then
              pairsMatchPerm q R (decodePairs hk' H₀ owner isNew code) σ else False}).toReal ≤
            (4 * (q : ℝ) * (D : ℝ)) ^ k := by
        intro isNew
        let t := 1 + (Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i = true)).card
        have ht_le : t ≤ k := by
          have : (Finset.univ.filter (fun i : Fin (k - 1) ↦ isNew i = true)).card ≤ k - 1 := by
            calc _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_filter_le _ _
              _ = k - 1 := by rw [Finset.card_univ, Fintype.card_fin]
          omega
        have hcode_prob : ∀ code : CycleCode R q D k isNew,
            (μ.toOuterMeasure {σ | if hk' : 1 ≤ k then
              pairsMatchPerm q R (decodePairs hk' H₀ owner isNew code) σ else False}).toReal ≤
              (4 * (q : ℝ) / (R : ℝ)) ^ t := by
          intro code
          simp only [hk1, ↓reduceDIte]
          have hlen := decodePairs_length hk1 H₀ owner isNew code
          have hR4 : 4 * (decodePairs hk1 H₀ owner isNew code).length ≤ R := by rw [hlen]; omega
          simpa [hlen, t] using prob_pairsMatchPerm_le (by omega)
            (decodePairs hk1 H₀ owner isNew code) hR4
        calc ∑ code : CycleCode R q D k isNew,
              (μ.toOuterMeasure {σ | if hk' : 1 ≤ k then
                pairsMatchPerm q R (decodePairs hk' H₀ owner isNew code) σ else False}).toReal
            ≤ ∑ _code : CycleCode R q D k isNew, (4 * (q : ℝ) / (R : ℝ)) ^ t :=
              Finset.sum_le_sum fun code _ ↦ hcode_prob code
          _ = (Fintype.card (CycleCode R q D k isNew) : ℝ) * (4 * (q : ℝ) / (R : ℝ)) ^ t := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((R : ℝ) ^ t * (D : ℝ) ^ k * (q : ℝ) ^ (k - t)) * (4 * (q : ℝ) / (R : ℝ)) ^ t := by
              rw [card_cycleCode hk1 isNew]; push_cast; rfl
          _ = (4 : ℝ) ^ t * ((q : ℝ) * (D : ℝ)) ^ k := by
              have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [mul_div_assoc, mul_pow, div_pow, mul_pow]
              have hqpow : (q : ℝ) ^ (k - t) * (q : ℝ) ^ t = (q : ℝ) ^ k := by
                rw [← pow_add, Nat.sub_add_cancel ht_le]
              field_simp [hRne]
              rw [← hqpow]
          _ ≤ (4 : ℝ) ^ k * ((q : ℝ) * (D : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht_le) (by positivity)
          _ = (4 * (q : ℝ) * (D : ℝ)) ^ k := by rw [← mul_pow]; ring
      calc ∑ isNew : Fin (k - 1) → Bool,
            ∑ code : CycleCode R q D k isNew,
              (μ.toOuterMeasure {σ | if hk' : 1 ≤ k then
                pairsMatchPerm q R (decodePairs hk' H₀ owner isNew code) σ else False}).toReal
          ≤ ∑ _isNew : Fin (k - 1) → Bool, (4 * (q : ℝ) * (D : ℝ)) ^ k :=
            Finset.sum_le_sum fun isNew _ ↦ hinner isNew
        _ = (Fintype.card (Fin (k - 1) → Bool) : ℝ) * (4 * (q : ℝ) * (D : ℝ)) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (2 : ℝ) ^ (k - 1) * (4 * (q : ℝ) * (D : ℝ)) ^ k := by
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
              Nat.cast_ofNat]
    -- Elementary bound on `∑ k ∈ Icc 2 (2l+1), 2^(k-1) * (4 q D)^k ≤ (8 q D + 2)^(2l+2)`
    have hgeom :
        ∑ k ∈ Finset.Icc 2 (2 * l + 1), ((2 : ℝ) ^ (k - 1) * (4 * (q : ℝ) * (D : ℝ)) ^ k) ≤
          ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2) := by
      let A : ℝ := 8 * (q : ℝ) * (D : ℝ)
      have hA2 : 2 ≤ A := by
        have : 2 ≤ 8 * q * D := by nlinarith
        simp only [A]
        exact_mod_cast this
      have hsum_geo : ∑ k ∈ Finset.range (2 * l + 2), A ^ k ≤ A ^ (2 * l + 2) := by
        have h1 : (A - 1) * ∑ k ∈ Finset.range (2 * l + 2), A ^ k = A ^ (2 * l + 2) - 1 := by
          rw [mul_comm, geom_sum_mul]
        have hA1 : 1 ≤ A - 1 := by linarith
        nlinarith [Finset.sum_nonneg (s := Finset.range (2 * l + 2))
          (f := fun k ↦ A ^ k) (fun _ _ ↦ by positivity)]
      calc ∑ k ∈ Finset.Icc 2 (2 * l + 1), ((2 : ℝ) ^ (k - 1) * (4 * (q : ℝ) * (D : ℝ)) ^ k)
          ≤ ∑ k ∈ Finset.Icc 2 (2 * l + 1), A ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            calc (2 : ℝ) ^ (k - 1) * (4 * (q : ℝ) * (D : ℝ)) ^ k
                ≤ (2 : ℝ) ^ k * (4 * (q : ℝ) * (D : ℝ)) ^ k :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                    (by positivity)
              _ = A ^ k := by simp only [A, ← mul_pow]; ring
        _ ≤ ∑ k ∈ Finset.range (2 * l + 2), A ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
              (fun _ _ _ ↦ by positivity)
        _ ≤ A ^ (2 * l + 2) := hsum_geo
        _ ≤ ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            push_cast; simp only [A]; linarith
    have hsum1 : ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal = 1 := by
      have h := PMF.tsum_coe μ
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    calc ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal *
          ((Finset.univ.filter
            (fun v : Fin n ↦ ¬ IsTreelikeAt (residualConfigHypergraph H₀ owner σ) v l)).card : ℝ)
        ≤ ∑ σ : Equiv.Perm (Fin R), (μ σ).toReal *
            (((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ) +
              ((q * D + 1 : ℕ) : ℝ) ^ l * (matchCount σ : ℝ)) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact_mod_cast hpt_bad σ
      _ = (∑ σ : Equiv.Perm (Fin R), (μ σ).toReal) *
            (((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ)) +
          ((q * D + 1 : ℕ) : ℝ) ^ l *
            (∑ σ : Equiv.Perm (Fin R), (μ σ).toReal * (matchCount σ : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun σ _ ↦ by ring
      _ ≤ ((q * D + 1 : ℕ) : ℝ) ^ l * (badBase.card : ℝ) +
            ((q * D + 1 : ℕ) : ℝ) ^ l * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l + 2) := by
          rw [hsum1, one_mul]
          refine add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hexp_match.trans hgeom) (by positivity))

/-! ### Lemma 4.5 and Lemma 4.6 (`main.tex:452-487`) -/

/-- **Lemma 4.5** (`main.tex:452-460`): fix uniformity `q ≥ 2` and target maximum degree `D ≥ 1`.
There exists `ε > 0` such that for any depth sequence `l(n) ≤ ε log n`, any sequence of base
hypergraphs `H₀ n` and residual stub maps `owner n : Fin (R n) → Fin n` satisfying:
1. eventually `∀ v, vertexDegree (H₀ n) v + #{h | owner n h = v} ≤ D`, and
2. `(q * D + 1)^(l n) * #{u | ¬ IsTreelikeAt (H₀ n) u (2 * l n + 1)} / n → 0`,
and every `δ > 0`, adding random residual configuration-model edges produces an
`(l(n), δ)`-locally treelike hypergraph with probability converging to `1` as `n → ∞`. -/
theorem lemma_4_5_edge_addition_preserves_treelike (q D : ℕ) (hq : 2 ≤ q) (hD : 1 ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (l : ℕ → ℕ), (∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ ε * Real.log (n : ℝ)) →
      ∀ (R : ℕ → ℕ) (H₀ : ∀ n, UniformHypergraph q (Fin n)) (owner : ∀ n, Fin (R n) → Fin n),
        (∀ᶠ n : ℕ in atTop, ∀ v : Fin n,
          vertexDegree (H₀ n) v + (Finset.univ.filter (fun h : Fin (R n) ↦ owner n h =
            v)).card ≤ D) →
        Tendsto
          (fun n : ℕ ↦
            ((q * D + 1 : ℕ) : ℝ) ^ (l n) *
              ((by classical exact
                (Finset.univ.filter (fun u : Fin n ↦ ¬ IsTreelikeAt (H₀ n) u (2 * l n + 1))).card
                : ℕ) : ℝ) / (n : ℝ))
          atTop (𝓝 0) →
      ∀ (δ : ℝ), 0 < δ →
        Tendsto
          (fun n : ℕ ↦
            ((uniformOfFintype (Equiv.Perm (Fin (R n)))).toOuterMeasure
              {σ | IsLocallyTreelike (residualConfigHypergraph (H₀ n) (owner n) σ) (l n) δ}).toReal)
          atTop (𝓝 1) := by
  let B : ℝ := ((q * D + 1 : ℕ) : ℝ) * ((8 * q * D + 2 : ℕ) : ℝ) ^ 2
  have hB1 : 1 < B := by
    have h1 : (2 : ℝ) ≤ ((q * D + 1 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 2 ≤ q * D + 1)
    have h2 : (2 : ℝ) ≤ ((8 * q * D + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : 2 ≤ 8 * q * D + 2)
    have hsq : (4 : ℝ) ≤ ((8 * q * D + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
    simp only [B]; nlinarith
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  refine ⟨1 / (2 * Real.log B), by positivity, fun l hl R H₀ owner hdeg hbase δ hδ ↦ ?_⟩
  let K : ℝ := ((8 * q * D + 2 : ℕ) : ℝ) ^ 2 / δ
  let baseTerm : ℕ → ℝ := fun n ↦
    ((q * D + 1 : ℕ) : ℝ) ^ (l n) *
      ((by classical exact
        (Finset.univ.filter (fun u : Fin n ↦ ¬ IsTreelikeAt (H₀ n) u (2 * l n + 1))).card
        : ℕ) : ℝ) / (n : ℝ)
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (baseTerm n / δ + K * (n : ℝ) ^ (-((1 : ℝ) / 2))))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ baseTerm n / δ) atTop (𝓝 0) := by
      simpa [baseTerm] using hbase.div_const δ
    have h2 : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul K
    simpa using tendsto_const_nhds.sub (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hl, hdeg, Filter.eventually_ge_atTop 2] with n hln hdn hn
    let μ := uniformOfFintype (Equiv.Perm (Fin (R n)))
    let good : Set (Equiv.Perm (Fin (R n))) :=
      {σ | IsLocallyTreelike (residualConfigHypergraph (H₀ n) (owner n) σ) (l n) δ}
    have hcompl := toOuterMeasure_toReal_add_compl μ good
    have hmarkov := prob_not_locallyTreelike_le_div μ
      (residualConfigHypergraph (H₀ n) (owner n)) (l n) hδ (by omega)
    have hexp := expect_nonTreelike_residualConfig_le hq hD (H₀ n) (owner n) hdn (l n)
    have hB_pow : ((q * D + 1 : ℕ) : ℝ) ^ (l n) * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l n + 2) =
        ((8 * q * D + 2 : ℕ) : ℝ) ^ 2 * B ^ (l n) := by
      simp only [B, pow_add, mul_pow, ← pow_mul, mul_comm 2 (l n)]; ring
    have hB_sqrt : B ^ (l n) ≤ Real.sqrt (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hB_pos : 0 < B := by linarith
      have h1 : B ^ (l n) = Real.exp ((l n : ℝ) * Real.log B) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos, mul_comm]
      have h2 : Real.sqrt (n : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [h1, h2]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hln hlogB.le
      have hsimp : 1 / (2 * Real.log B) * Real.log (n : ℝ) * Real.log B =
          (1 / 2 : ℝ) * Real.log (n : ℝ) := by field_simp [hlogB.ne']
      linarith
    have hsqrt_div : Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      congr 1; norm_num
    have hbad_le : (μ.toOuterMeasure goodᶜ).toReal ≤
        baseTerm n / δ + K * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      refine hmarkov.trans ?_
      calc (∑ σ, (μ σ).toReal * _) / (δ * (n : ℝ))
          ≤ (((q * D + 1 : ℕ) : ℝ) ^ (l n) *
              ((by classical exact
                (Finset.univ.filter (fun u : Fin n ↦ ¬ IsTreelikeAt (H₀ n) u (2 * l n + 1))).card
                : ℕ) : ℝ) +
              ((q * D + 1 : ℕ) : ℝ) ^ (l n) * ((8 * q * D + 2 : ℕ) : ℝ) ^ (2 * l n + 2)) /
              (δ * (n : ℝ)) := div_le_div_of_nonneg_right hexp (by positivity)
        _ = baseTerm n / δ +
              (((8 * q * D + 2 : ℕ) : ℝ) ^ 2 * B ^ (l n)) / (δ * (n : ℝ)) := by
            rw [hB_pow, add_div]; simp only [baseTerm]; congr 1; ring
        _ ≤ baseTerm n / δ +
              (((8 * q * D + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (n : ℝ)) / (δ * (n : ℝ)) := by
            refine add_le_add le_rfl (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB_sqrt (by positivity)) (by positivity))
        _ = baseTerm n / δ + K * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
            rw [← hsqrt_div]; simp only [K]; ring
    linarith
  · filter_upwards with n
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)

/-- **Lemma 4.6** (`main.tex:462-487`): fix uniformity `q ≥ 2` and regularity `D ≥ 1`. There exists
`ε > 0` such that for any depth sequence `l(n) ≤ ε log n` and every `δ > 0`, the random `D`-regular
`q`-uniform configuration-model hypergraph `configModelHypergraph σ` (`σ ∼ configModelPMF n D`) is
`(l(n), δ)`-locally treelike with probability converging to `1` as `n → ∞`. -/
theorem lemma_4_6_regular_locally_treelike (q D : ℕ) (hq : 2 ≤ q) (hD : 1 ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (l : ℕ → ℕ), (∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ ε * Real.log (n : ℝ)) →
      ∀ (δ : ℝ), 0 < δ →
        Tendsto
          (fun n : ℕ ↦
            ((configModelPMF n D).toOuterMeasure
              {σ | IsLocallyTreelike (configModelHypergraph (q := q) σ) (l n) δ}).toReal)
          atTop (𝓝 1) := by
  obtain ⟨ε, hε, hmain⟩ := lemma_4_5_edge_addition_preserves_treelike q D hq hD
  refine ⟨ε, hε, fun l hl δ hδ ↦ ?_⟩
  have hdeg : ∀ᶠ n : ℕ in atTop, ∀ v : Fin n,
      vertexDegree (emptyHypergraph n q) v +
        (Finset.univ.filter (fun h : Fin (n * D) ↦ halfEdgeVertex h = v)).card ≤ D := by
    filter_upwards with n v
    rw [vertexDegree_emptyHypergraph, zero_add, card_halfEdges_of_vertex (by omega) v]
  have hbase : Tendsto
      (fun n : ℕ ↦
        ((q * D + 1 : ℕ) : ℝ) ^ (l n) *
          ((by classical exact
            (Finset.univ.filter
              (fun u : Fin n ↦ ¬ IsTreelikeAt (emptyHypergraph n q) u (2 * l n + 1))).card
            : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have hzero : (fun n : ℕ ↦
        ((q * D + 1 : ℕ) : ℝ) ^ (l n) *
          ((by classical exact
            (Finset.univ.filter
              (fun u : Fin n ↦ ¬ IsTreelikeAt (emptyHypergraph n q) u (2 * l n + 1))).card
            : ℕ) : ℝ) / (n : ℝ)) = fun _ ↦ 0 := by
      funext n
      classical
      have hf :
          Finset.univ.filter
            (fun u : Fin n ↦ ¬ IsTreelikeAt (emptyHypergraph n q) u (2 * l n + 1)) = ∅ := by
        ext u
        simp [isTreelikeAt_emptyHypergraph]
      simp [hf]
    rw [hzero]
    exact tendsto_const_nhds
  have hres := hmain l hl (fun n ↦ n * D) (fun n ↦ emptyHypergraph n q)
    (fun n ↦ halfEdgeVertex) hdeg hbase δ hδ
  simpa only [configModelPMF_eq, configModelHypergraph_eq_residualConfigHypergraph] using hres

end

end Papers.arxiv_2404_06087
