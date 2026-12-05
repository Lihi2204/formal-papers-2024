module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.CellProbe.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2404_17502.Strings

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Probe Lower Bounds for LCE and Internal Pattern Matching

Formalizes Section 3.1 (`Lower Bound for an IPM data structure`, lines 457–474) of Gabriel Bathie,
Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal Pattern Matching in Small Space
and Applications* (`arXiv:2404.17502`, CPM 2024) unconditionally in `Cslib.CellProbe`:

* **Unconditional Bille et al. (2014, Lemma 4) LCE lower bound (`bille_lce_cellProbe_lb`)**:
  any non-uniform cell-probe data structure on `Cslib.CellProbe.ProbeTree` for `LCE` over
  length-`n` binary strings using `s` bits of auxiliary space and at most `q` input-cell probes
  per query satisfies `n / (max s 1 + 1) ≤ 6 * q` (whenever `3 * (max s 1 + 1) ≤ n`), i.e.,
  `q = Ω(n / s)`.
* **Binary-search reduction (`lceTreeOfIPM`, `lceTreeOfIPM_spec`)**: reduces any `LCE` query on
  a length-`n` string to at most `Nat.log 2 n + 1` `IPM` queries using `Cslib.CellProbe.ProbeTree`
  monadic composition.
* **Lemma 3.8 (`\label{lemma:ipm-lb}`, `ipm_cellProbe_lower_bound`)**: any non-uniform cell-probe
  data structure for `IPM` using `s` bits of space on top of the input string of length `n` and
  at most `q` cell probes per query satisfies `n / (max s 1 + 1) ≤ 6 * q * (Nat.log 2 n + 1)`
  (whenever `3 * (max s 1 + 1) ≤ n`), i.e., `q = Ω(n / (s log n))`.
-/

public section

namespace Papers.arxiv_2404_17502

open Cslib Cslib.CellProbe

section CellProbeModel

/-- Convert a binary string `S : Fin n → Bool` to its list representation of length `n`. -/
@[expose] def boolListOfFun {n : ℕ} (S : Fin n → Bool) : List Bool :=
  List.ofFn S

theorem boolListOfFun_length {n : ℕ} (S : Fin n → Bool) :
    (boolListOfFun S).length = n := by
  simp [boolListOfFun]

theorem boolListOfFun_getElem? {n : ℕ} (S : Fin n → Bool) (i : ℕ) :
    (boolListOfFun S)[i]? = if h : i < n then some (S ⟨i, h⟩) else none := by
  by_cases h : i < n
  · rw [dite_eq_left h, boolListOfFun, List.getElem?_ofFn, dite_eq_left h]
  · rw [dite_eq_right h, List.getElem?_eq_none (by rw [boolListOfFun_length]; omega)]

/-- Encode a binary input string `S : Fin n → Bool` into `n` read-only cells of `w ≥ 1` bits
(one symbol per cell, `0` for `false` and `1` for `true`). -/
@[expose] def inputMemOfBool {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool) : Mem n w :=
  fun i => if S i then ⟨1, Nat.one_lt_two_pow (by omega)⟩ else ⟨0, Nat.two_pow_pos w⟩

theorem decide_inputMemOfBool_val_eq_one {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool) (i : Fin n) :
    decide ((inputMemOfBool hw S i).1 = 1) = S i := by
  by_cases h : S i = true <;> simp [inputMemOfBool, h]

/-- Non-uniform cell-probe data structure for **LCE** on length-`n` binary strings using `s` bits
of auxiliary space on top of the `n` input cells of `w` bits, with worst-case query cost `q`. -/
structure LCECellProbeDS (n w s q : ℕ) where
  /-- Arbitrary non-uniform preprocessing producing `s` auxiliary bits from the input string. -/
  preprocess : (Fin n → Bool) → BitString s
  /-- Adaptive cell-probe decision tree answering `LCE(i, j)` given the `s`-bit auxiliary state. -/
  query : BitString s → ℕ → ℕ → ProbeTree n w ℕ
  /-- Worst-case probe bound: every query makes at most `q` input-cell probes. -/
  probes_le : ∀ (hw : 1 ≤ w) (S : Fin n → Bool) (i j : ℕ), i < n → j < n →
    (query (preprocess S) i j).probes (inputMemOfBool hw S) ≤ q
  /-- Correctness: every query returns the exact `lce` length on `boolListOfFun S`. -/
  correct : ∀ (hw : 1 ≤ w) (S : Fin n → Bool) (i j : ℕ), i < n → j < n →
    (query (preprocess S) i j).eval (inputMemOfBool hw S) = lce (boolListOfFun S) i j

/-- Non-uniform cell-probe data structure for **IPM** on length-`n` binary strings using `s` bits
of auxiliary space on top of the `n` read-only input cells of `w` bits, with worst-case query
cost `q`. For any fragments `P = S[p .. p')` and `T = S[t .. t')` with `0 < |P|` and
`|T| < 2 * |P|`, returns an `Option ArithProg` representing the exact set of starting positions of
occurrences of `P` in `T` (or `none` if none exist). -/
structure IPMCellProbeDS (n w s q : ℕ) where
  /-- Arbitrary non-uniform preprocessing producing `s` auxiliary bits from the input string. -/
  preprocess : (Fin n → Bool) → BitString s
  /-- Adaptive cell-probe decision tree answering `IPM(p, p', t, t')` given auxiliary state. -/
  query : BitString s → ℕ → ℕ → ℕ → ℕ → ProbeTree n w (Option ArithProg)
  /-- Static read-only input: executing a query does not corrupt the input cells. -/
  read_only : ∀ (hw : 1 ≤ w) (S : Fin n → Bool) (p p' t t' : ℕ),
    p < p' → p' ≤ n → t ≤ t' → t' ≤ n → t' - t < 2 * (p' - p) →
    (query (preprocess S) p p' t t').nextMem (inputMemOfBool hw S) = inputMemOfBool hw S
  /-- Worst-case probe bound: every valid IPM query makes at most `q` input-cell probes. -/
  probes_le : ∀ (hw : 1 ≤ w) (S : Fin n → Bool) (p p' t t' : ℕ),
    p < p' → p' ≤ n → t ≤ t' → t' ≤ n → t' - t < 2 * (p' - p) →
    (query (preprocess S) p p' t t').probes (inputMemOfBool hw S) ≤ q
  /-- Correctness: the returned optional arithmetic progression represents all occurrences of
  `S[p .. p')` in `S[t .. t')`. -/
  correct : ∀ (hw : 1 ≤ w) (S : Fin n → Bool) (p p' t t' : ℕ),
    p < p' → p' ≤ n → t ≤ t' → t' ≤ n → t' - t < 2 * (p' - p) →
    match (query (preprocess S) p p' t t').eval (inputMemOfBool hw S) with
    | none => ∀ x, ¬ OccursAt (slice (boolListOfFun S) p p') (slice (boolListOfFun S) t t') x
    | some ap =>
      ∀ x, ap.mem x ↔ OccursAt (slice (boolListOfFun S) p p') (slice (boolListOfFun S) t t') x

end CellProbeModel

section BilleLowerBound

/-! ### Elementary combinatorial bound `∑_{j ≤ k} choose(k * q, j) ≤ (3 * q)^k` -/

private lemma add_one_pow_le_three_mul_pow {q : ℕ} (hq : 1 ≤ q) :
    (q + 1) ^ q ≤ 3 * q ^ q := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have h1 : (1 + 1 / (q : ℝ)) ≤ Real.exp (1 / (q : ℝ)) := by
    have := Real.add_one_le_exp (1 / (q : ℝ))
    linarith
  have h2 : (1 + 1 / (q : ℝ)) ^ q ≤ (Real.exp (1 / (q : ℝ))) ^ q :=
    pow_le_pow_left₀ (by positivity) h1 q
  have h3 : (Real.exp (1 / (q : ℝ))) ^ q = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h5 : ((q : ℝ) + 1) / (q : ℝ) = 1 + 1 / (q : ℝ) := by field_simp
  have h6 : (((q : ℝ) + 1) / (q : ℝ)) ^ q ≤ 3 := by
    rw [h5]
    exact h2.trans (h3 ▸ le_of_lt h4)
  rw [div_pow] at h6
  have hqpow : (0 : ℝ) < (q : ℝ) ^ q := by positivity
  have h7 : ((q : ℝ) + 1) ^ q ≤ 3 * (q : ℝ) ^ q := (div_le_iff₀ hqpow).mp h6
  exact_mod_cast h7

private lemma sum_choose_le_three_mul_pow (k : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j ≤ (3 * q) ^ k := by
  have hq_pos : 0 < q := by omega
  have hpow_pos : 0 < q ^ (k * q) := Nat.pow_pos hq_pos
  have hsum_step :
      (∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j) * q ^ (k * q - k) ≤
        (q + 1) ^ (k * q) := by
    have hsub : Finset.range (k + 1) ⊆ Finset.range (k * q + 1) := by
      apply Finset.range_mono
      have : k ≤ k * q := Nat.le_mul_of_pos_right k hq_pos
      omega
    calc (∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j) * q ^ (k * q - k)
        = ∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j * q ^ (k * q - k) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            1 ^ j * q ^ (k * q - j) * Nat.choose (k * q) j := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          rw [one_pow, one_mul, Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq_pos (by omega))
      _ ≤ ∑ j ∈ Finset.range (k * q + 1),
            1 ^ j * q ^ (k * q - j) * Nat.choose (k * q) j := by
          rw [← Finset.sum_sdiff hsub]; exact Nat.le_add_left _ _
      _ = (1 + q) ^ (k * q) := (add_pow 1 q (k * q)).symm
      _ = (q + 1) ^ (k * q) := by rw [add_comm]
  have hbase : (q + 1) ^ (k * q) ≤ 3 ^ k * q ^ (k * q) := by
    calc (q + 1) ^ (k * q) = ((q + 1) ^ q) ^ k := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (3 * q ^ q) ^ k := Nat.pow_le_pow_left (add_one_pow_le_three_mul_pow hq) k
      _ = 3 ^ k * (q ^ q) ^ k := Nat.mul_pow 3 (q ^ q) k
      _ = 3 ^ k * q ^ (k * q) := by rw [← pow_mul, Nat.mul_comm q k]
  have hmul : (∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j) * q ^ (k * q) ≤
      (3 * q) ^ k * q ^ (k * q) := by
    have hkeq : k * q - k + k = k * q := by
      have : k ≤ k * q := Nat.le_mul_of_pos_right k hq_pos
      omega
    calc (∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j) * q ^ (k * q)
        = (∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j) * q ^ (k * q - k) * q ^ k := by
          rw [Nat.mul_assoc, ← pow_add, hkeq]
      _ ≤ (q + 1) ^ (k * q) * q ^ k := Nat.mul_le_mul_right _ hsum_step
      _ ≤ (3 ^ k * q ^ (k * q)) * q ^ k := Nat.mul_le_mul_right _ hbase
      _ = (3 * q) ^ k * q ^ (k * q) := by rw [Nat.mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul hpow_pos

private lemma card_powerset_le_card {m k : ℕ} :
    ((Finset.range m).powerset.filter fun A => A.card ≤ k).card =
      ∑ j ∈ Finset.range (k + 1), Nat.choose m j := by
  have hbi : (Finset.range m).powerset.filter (fun A => A.card ≤ k) =
      (Finset.range (k + 1)).biUnion (fun j => (Finset.range m).powersetCard j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩; exact ⟨A.card, by omega, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, hcard⟩; exact ⟨hsub, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_range]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A ha hb
    rw [Finset.mem_powersetCard] at ha hb
    exact hab (ha.2.symm.trans hb.2)

/-! ### Fresh-probe trace encoder and deterministic replay decoder -/

/-- State threaded across sequential simulation of `k` probe trees on a binary string `S`. -/
private structure TraceState (n : ℕ) where
  seen : Finset (Fin n)
  cnt : ℕ
  ones : Finset ℕ

/-- Run a single `ProbeTree` on input `S` (with write-overlay `ov`) recording the indices of
fresh input-cell reads that observe `S i = true`. -/
private def traceTree {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool) :
    ProbeTree n w ℕ → (Fin n → Option (Fin (2 ^ w))) → TraceState n → ℕ × TraceState n
  | .pure a, _, st => (a, st)
  | .liftBind (.write i v) cont, ov, st =>
    traceTree hw S (cont PUnit.unit) (Function.update ov i (some v)) st
  | .liftBind (.read i) cont, ov, st =>
    match ov i with
    | some v => traceTree hw S (cont v) ov st
    | none =>
      let v := inputMemOfBool hw S i
      if i ∈ st.seen then
        traceTree hw S (cont v) ov st
      else
        let ones' := if S i then insert st.cnt st.ones else st.ones
        traceTree hw S (cont v) ov ⟨insert i st.seen, st.cnt + 1, ones'⟩

/-- Deterministic decoder replaying a `ProbeTree` given ONLY `ones : Finset ℕ` and previously
learned input cells `(seen, known)`. -/
private def replayTree {n w : ℕ} (hw : 1 ≤ w) (ones : Finset ℕ) :
    ProbeTree n w ℕ → (Fin n → Option (Fin (2 ^ w))) →
      Finset (Fin n) → (Fin n → Bool) → ℕ → ℕ × Finset (Fin n) × (Fin n → Bool) × ℕ
  | .pure a, _, seen, known, cnt => (a, seen, known, cnt)
  | .liftBind (.write i v) cont, ov, seen, known, cnt =>
    replayTree hw ones (cont PUnit.unit) (Function.update ov i (some v)) seen known cnt
  | .liftBind (.read i) cont, ov, seen, known, cnt =>
    match ov i with
    | some v => replayTree hw ones (cont v) ov seen known cnt
    | none =>
      if i ∈ seen then
        let v : Fin (2 ^ w) :=
          if known i then ⟨1, Nat.one_lt_two_pow (by omega)⟩ else ⟨0, Nat.two_pow_pos w⟩
        replayTree hw ones (cont v) ov seen known cnt
      else
        let bit := decide (cnt ∈ ones)
        let v : Fin (2 ^ w) :=
          if bit then ⟨1, Nat.one_lt_two_pow (by omega)⟩ else ⟨0, Nat.two_pow_pos w⟩
        replayTree hw ones (cont v) ov (insert i seen) (Function.update known i bit) (cnt + 1)

private def overlayMemOf {n w : ℕ} (base : Mem n w) (ov : Fin n → Option (Fin (2 ^ w))) :
    Mem n w :=
  fun i => (ov i).getD (base i)

private lemma overlayMemOf_update {n w : ℕ} (base : Mem n w)
    (ov : Fin n → Option (Fin (2 ^ w))) (i : Fin n) (v : Fin (2 ^ w)) :
    overlayMemOf base (Function.update ov i (some v)) =
      Function.update (overlayMemOf base ov) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [overlayMemOf]
  · simp [overlayMemOf, hj]

private lemma traceTree_spec {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool)
    (t : ProbeTree n w ℕ) (ov : Fin n → Option (Fin (2 ^ w))) (st : TraceState n)
    (hones_sub : ∀ c ∈ st.ones, c < st.cnt)
    (hones_card : st.ones.card ≤ (st.seen.filter fun i => S i = true).card) :
    let res := traceTree hw S t ov st
    res.1 = t.eval (overlayMemOf (inputMemOfBool hw S) ov) ∧
    st.seen ⊆ res.2.seen ∧
    st.cnt ≤ res.2.cnt ∧
    res.2.cnt ≤ st.cnt + t.probes (overlayMemOf (inputMemOfBool hw S) ov) ∧
    st.ones ⊆ res.2.ones ∧
    (∀ c ∈ res.2.ones, c < res.2.cnt) ∧
    (∀ c, c < st.cnt → (c ∈ res.2.ones ↔ c ∈ st.ones)) ∧
    res.2.ones.card ≤ (res.2.seen.filter fun i => S i = true).card := by
  induction t generalizing ov st with
  | pure a =>
    refine ⟨rfl, Finset.Subset.refl _, le_rfl, by simp [traceTree], Finset.Subset.refl _,
      hones_sub, fun _ _ => Iff.rfl, hones_card⟩
  | liftBind op cont ih =>
    cases op with
    | write i v =>
      have hupd := overlayMemOf_update (inputMemOfBool hw S) ov i v
      have h := ih PUnit.unit (Function.update ov i (some v)) st hones_sub hones_card
      rw [hupd] at h
      refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2⟩
      change (traceTree hw S (cont PUnit.unit) (Function.update ov i (some v)) st).2.cnt ≤
        st.cnt + (1 + ProbeTree.probes (cont PUnit.unit)
          (Function.update (overlayMemOf (inputMemOfBool hw S) ov) i v))
      have := h.2.2.2.1; omega
    | read i =>
      cases hov : ov i with
      | some v =>
        have hread : overlayMemOf (inputMemOfBool hw S) ov i = v := by
          simp [overlayMemOf, hov]
        have h := ih v ov st hones_sub hones_card
        simp only [traceTree, hov]
        refine ⟨by simpa only [ProbeTree.eval, ProbeTree.run, hread] using h.1,
          h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        simp only [ProbeTree.probes, hread]
        have := h.2.2.2.1; omega
      | none =>
        have hread : overlayMemOf (inputMemOfBool hw S) ov i = inputMemOfBool hw S i := by
          simp [overlayMemOf, hov]
        simp only [traceTree, hov]
        by_cases hseen : i ∈ st.seen
        · rw [ite_eq_left hseen]
          have h := ih (inputMemOfBool hw S i) ov st hones_sub hones_card
          refine ⟨by simpa only [ProbeTree.eval, ProbeTree.run, hread] using h.1,
            h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
          simp only [ProbeTree.probes, hread]
          have := h.2.2.2.1; omega
        · rw [ite_eq_right hseen]
          let ones' := if S i then insert st.cnt st.ones else st.ones
          let st' : TraceState n := ⟨insert i st.seen, st.cnt + 1, ones'⟩
          have hsub' : ∀ c ∈ ones', c < st.cnt + 1 := by
            intro c hc
            dsimp only [ones'] at hc
            split_ifs at hc
            · rcases Finset.mem_insert.mp hc with rfl | hc'
              · omega
              · have := hones_sub c hc'; omega
            · have := hones_sub c hc; omega
          have hcard' : ones'.card ≤ ((insert i st.seen).filter fun j => S j = true).card := by
            dsimp only [ones']
            by_cases hSi : S i = true
            · rw [ite_eq_left hSi, Finset.filter_insert, ite_eq_left hSi]
              have hnot_cnt : st.cnt ∉ st.ones := fun h => lt_irrefl _ (hones_sub st.cnt h)
              have hnot_i : i ∉ st.seen.filter (fun j => S j = true) := fun h =>
                hseen (Finset.mem_filter.mp h).1
              rw [Finset.card_insert_of_notMem hnot_cnt, Finset.card_insert_of_notMem hnot_i]
              omega
            · rw [ite_eq_right hSi, Finset.filter_insert, ite_eq_right hSi]
              exact hones_card
          have h := ih (inputMemOfBool hw S i) ov st' hsub' hcard'
          dsimp only [st', ones'] at h
          have hones_sub_step : st.ones ⊆ ones' := by
            dsimp only [ones']; split_ifs
            · exact Finset.subset_insert _ _
            · exact Finset.Subset.refl _
          have hlt_iff : ∀ c, c < st.cnt → (c ∈ ones' ↔ c ∈ st.ones) := by
            intro c hc
            dsimp only [ones']; split_ifs
            · simp only [Finset.mem_insert]
              constructor
              · rintro (rfl | hmem)
                · omega
                · exact hmem
              · exact Or.inr
            · exact Iff.rfl
          refine ⟨by simpa only [ProbeTree.eval, ProbeTree.run, hread] using h.1,
            (Finset.subset_insert i st.seen).trans h.2.1,
            by have := h.2.2.1; omega,
            by simpa only [ProbeTree.probes, hread] using (show _ ≤ st.cnt + (1 + _) by
              have := h.2.2.2.1; omega),
            hones_sub_step.trans h.2.2.2.2.1,
            h.2.2.2.2.2.1,
            fun c hc => (h.2.2.2.2.2.2.1 c (by omega)).trans (hlt_iff c hc),
            h.2.2.2.2.2.2.2⟩

private lemma replayTree_eq_traceTree {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool)
    (ones : Finset ℕ) (t : ProbeTree n w ℕ) (ov : Fin n → Option (Fin (2 ^ w)))
    (st : TraceState n) (known : Fin n → Bool)
    (hknown : ∀ i ∈ st.seen, known i = S i)
    (hones_sub : ∀ c ∈ st.ones, c < st.cnt)
    (hones_card : st.ones.card ≤ (st.seen.filter fun i => S i = true).card)
    (hmatch : ∀ c, st.cnt ≤ c → c < (traceTree hw S t ov st).2.cnt →
      (c ∈ ones ↔ c ∈ (traceTree hw S t ov st).2.ones)) :
    let tr := traceTree hw S t ov st
    let rp := replayTree hw ones t ov st.seen known st.cnt
    rp.1 = tr.1 ∧ rp.2.1 = tr.2.seen ∧ rp.2.2.2 = tr.2.cnt ∧
    (∀ i ∈ rp.2.1, rp.2.2.1 i = S i) := by
  induction t generalizing ov st known with
  | pure a => exact ⟨rfl, rfl, rfl, hknown⟩
  | liftBind op cont ih =>
    cases op with
    | write i v =>
      exact ih PUnit.unit (Function.update ov i (some v)) st known hknown hones_sub hones_card
        hmatch
    | read i =>
      cases hov : ov i with
      | some v =>
        simp only [traceTree, replayTree, hov] at hmatch ⊢
        exact ih v ov st known hknown hones_sub hones_card hmatch
      | none =>
        simp only [traceTree, replayTree, hov] at hmatch ⊢
        by_cases hseen : i ∈ st.seen
        · simp only [ite_eq_left hseen] at hmatch ⊢
          have hk : known i = S i := hknown i hseen
          have hv : (if known i then (⟨1, Nat.one_lt_two_pow (by omega)⟩ : Fin (2 ^ w))
              else ⟨0, Nat.two_pow_pos w⟩) = inputMemOfBool hw S i := by
            simp [inputMemOfBool, hk]
          rw [hv]
          exact ih (inputMemOfBool hw S i) ov st known hknown hones_sub hones_card hmatch
        · simp only [ite_eq_right hseen] at hmatch ⊢
          let ones' := if S i then insert st.cnt st.ones else st.ones
          let st' : TraceState n := ⟨insert i st.seen, st.cnt + 1, ones'⟩
          have hsub' : ∀ c ∈ ones', c < st.cnt + 1 := by
            intro c hc
            dsimp only [ones'] at hc
            split_ifs at hc
            · rcases Finset.mem_insert.mp hc with rfl | hc'
              · omega
              · have := hones_sub c hc'; omega
            · have := hones_sub c hc; omega
          have hcard' : ones'.card ≤ ((insert i st.seen).filter fun j => S j = true).card := by
            dsimp only [ones']
            by_cases hSi : S i = true
            · rw [ite_eq_left hSi, Finset.filter_insert, ite_eq_left hSi]
              have hnot_cnt : st.cnt ∉ st.ones := fun h => lt_irrefl _ (hones_sub st.cnt h)
              have hnot_i : i ∉ st.seen.filter (fun j => S j = true) := fun h =>
                hseen (Finset.mem_filter.mp h).1
              rw [Finset.card_insert_of_notMem hnot_cnt, Finset.card_insert_of_notMem hnot_i]
              omega
            · rw [ite_eq_right hSi, Finset.filter_insert, ite_eq_right hSi]
              exact hones_card
          have htr := traceTree_spec hw S (cont (inputMemOfBool hw S i)) ov st' hsub' hcard'
          have hcnt_lt : st.cnt < (traceTree hw S (cont (inputMemOfBool hw S i)) ov st').2.cnt := by
            have h1 := htr.2.2.1
            change st.cnt + 1 ≤ (traceTree hw S (cont (inputMemOfBool hw S i)) ov st').2.cnt at h1
            omega
          have hbit_eq : decide (st.cnt ∈ ones) = S i := by
            have h1 := hmatch st.cnt le_rfl hcnt_lt
            have h2 := htr.2.2.2.2.2.2.1 st.cnt (by dsimp only [st']; omega)
            have h3 : st.cnt ∈ ones' ↔ S i = true := by
              dsimp only [ones']
              by_cases hSi : S i = true
              · simp [hSi]
              · rw [ite_eq_right hSi]
                exact ⟨fun h => absurd (hones_sub st.cnt h) (lt_irrefl _), fun h => absurd h hSi⟩
            have h4 : st.cnt ∈ ones ↔ S i = true := h1.trans (h2.trans h3)
            cases hSi : S i
            · simp [h4, hSi]
            · simp [h4, hSi]
          have hv : (if decide (st.cnt ∈ ones) then
                (⟨1, Nat.one_lt_two_pow (by omega)⟩ : Fin (2 ^ w))
              else ⟨0, Nat.two_pow_pos w⟩) = inputMemOfBool hw S i := by
            rw [hbit_eq]; rfl
          rw [hv, hbit_eq]
          have hknown' : ∀ j ∈ insert i st.seen, Function.update known i (S i) j = S j := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · simp
            · by_cases hji : j = i
              · subst hji; simp
              · simp [hji, hknown j hj']
          exact ih (inputMemOfBool hw S i) ov st' (Function.update known i (S i)) hknown'
            hsub' hcard' (fun c hc1 hc2 => hmatch c (by dsimp only [st'] at hc1; omega) hc2)

/-- Hard string family `U` for Bille et al. (2014, Lemma 4):
given block length `L` and offsets `r : Fin k → Fin L`, block `0` is all zeros,
block `j + 1` (`j < k`) has a single `true` at offset `r j`, and all other positions are `false`. -/
private def hardString {n k L : ℕ} (r : Fin k → Fin L) :
    Fin n → Bool :=
  fun i => decide (∃ j : Fin k, i.1 = (j.1 + 1) * L + (r j).1)

private lemma hardString_lce {n k L : ℕ} (hL : 0 < L) (hfit : (k + 1) * L ≤ n)
    (r : Fin k → Fin L) (j : Fin k) :
    lce (boolListOfFun (hardString (n := n) r)) 0 ((j.1 + 1) * L) = (r j).1 := by
  have hlen : (boolListOfFun (hardString (n := n) r)).length = n := boolListOfFun_length _
  have hj_lt : (j.1 + 1) * L + (r j).1 < n := by
    have : (j.1 + 1) * L + L ≤ (k + 1) * L := by
      have h1 : j.1 + 2 ≤ k + 1 := by omega
      calc (j.1 + 1) * L + L = (j.1 + 2) * L := by ring
        _ ≤ (k + 1) * L := Nat.mul_le_mul_right L h1
    omega
  have hL_le_n : L ≤ n := by
    have : L ≤ (k + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos k)
    omega
  have hzero : ∀ t (ht : t < L), hardString (n := n) r ⟨t, lt_of_lt_of_le ht hL_le_n⟩ = false := by
    intro t ht
    simp only [hardString, decide_eq_false_iff_not]
    rintro ⟨j', hj'⟩
    have : L ≤ (j'.1 + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos _)
    omega
  have hblock : ∀ t (ht : t < (r j).1),
      hardString (n := n) r ⟨(j.1 + 1) * L + t, by omega⟩ = false := by
    intro t ht
    simp only [hardString, decide_eq_false_iff_not]
    rintro ⟨j', hj'⟩
    have hdiv : j'.1 + 1 = j.1 + 1 := by
      have h1 : ((j'.1 + 1) * L + (r j').1) / L = j'.1 + 1 := by
        rw [Nat.mul_comm (j'.1 + 1) L, Nat.mul_add_div hL, Nat.div_eq_of_lt (r j').2, Nat.add_zero]
      have h2 : ((j.1 + 1) * L + t) / L = j.1 + 1 := by
        rw [Nat.mul_comm (j.1 + 1) L, Nat.mul_add_div hL,
          Nat.div_eq_of_lt (by omega : t < L), Nat.add_zero]
      rw [← h1, ← h2, hj']
    have hj_eq : j' = j := Fin.ext (by omega)
    subst hj_eq
    omega
  have hone : hardString (n := n) r ⟨(j.1 + 1) * L + (r j).1, hj_lt⟩ = true := by
    simp only [hardString, decide_eq_true_eq]
    exact ⟨j, rfl⟩
  have hle : (r j).1 ≤ lce (boolListOfFun (hardString (n := n) r)) 0 ((j.1 + 1) * L) := by
    rw [le_lce_iff (by rw [hlen]; omega) (by rw [hlen]; omega)]
    refine ⟨by rw [hlen]; omega, by rw [hlen]; omega, ?_⟩
    apply slice_eq_of_getElem? (by omega)
    intro t ht
    rw [boolListOfFun_getElem?, boolListOfFun_getElem?,
      dite_eq_left (by omega), dite_eq_left (by omega)]
    simp only [Nat.zero_add]
    rw [hzero t (by omega), hblock t (by omega)]
  have hlt : lce (boolListOfFun (hardString (n := n) r)) 0 ((j.1 + 1) * L) < (r j).1 + 1 := by
    by_contra hge
    have hmatch := (le_lce_iff (by rw [hlen]; omega) (by rw [hlen]; omega)).mp (by omega :
      (r j).1 + 1 ≤ lce (boolListOfFun (hardString (n := n) r)) 0 ((j.1 + 1) * L))
    have hget := congrArg (fun l => l[(r j).1]?) hmatch.2.2
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
    rw [boolListOfFun_getElem?, boolListOfFun_getElem?,
      dite_eq_left (by omega), dite_eq_left (by omega)] at hget
    simp only [Nat.zero_add] at hget
    rw [hzero (r j).1 (r j).2, hone] at hget
    exact Bool.noConfusion (Option.some.inj hget)
  omega

private lemma hardString_card_ones_le {n k L : ℕ} (hfit : (k + 1) * L ≤ n) (r : Fin k → Fin L) :
    ((Finset.univ : Finset (Fin n)).filter fun i => hardString (n := n) r i = true).card ≤ k := by
  let f : Fin k → Fin n := fun j => ⟨(j.1 + 1) * L + (r j).1, by
    have h1 : (j.1 + 1) * L + L ≤ (k + 1) * L := by
      have : j.1 + 2 ≤ k + 1 := by omega
      calc (j.1 + 1) * L + L = (j.1 + 2) * L := by ring
        _ ≤ (k + 1) * L := Nat.mul_le_mul_right L this
    omega⟩
  have hsub : ((Finset.univ : Finset (Fin n)).filter fun i => hardString (n := n) r i = true) ⊆
      Finset.univ.image f := by
    intro i hi
    have h := of_decide_eq_true (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext hj.symm⟩
  calc ((Finset.univ : Finset (Fin n)).filter fun i => hardString (n := n) r i = true).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := Fintype.card_fin k

/-- Sequential trace of a list of trees `ts`. -/
private def traceList {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool) :
    List (ProbeTree n w ℕ) → TraceState n → List ℕ × TraceState n
  | [], st => ([], st)
  | t :: ts, st =>
    let (a, st₁) := traceTree hw S t (fun _ => none) st
    let (as, st₂) := traceList hw S ts st₁
    (a :: as, st₂)

/-- Sequential deterministic replay of a list of trees `ts` given only `ones`. -/
private def replayList {n w : ℕ} (hw : 1 ≤ w) (ones : Finset ℕ) :
    List (ProbeTree n w ℕ) → Finset (Fin n) → (Fin n → Bool) → ℕ → List ℕ
  | [], _, _, _ => []
  | t :: ts, seen, known, cnt =>
    let (a, seen₁, known₁, cnt₁) := replayTree hw ones t (fun _ => none) seen known cnt
    a :: replayList hw ones ts seen₁ known₁ cnt₁

private lemma traceList_spec {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool)
    (ts : List (ProbeTree n w ℕ)) (q : ℕ)
    (hq : ∀ t ∈ ts, t.probes (inputMemOfBool hw S) ≤ q) (st : TraceState n)
    (hones_sub : ∀ c ∈ st.ones, c < st.cnt)
    (hones_card : st.ones.card ≤ (st.seen.filter fun i => S i = true).card) :
    let res := traceList hw S ts st
    res.1 = ts.map (fun t => t.eval (inputMemOfBool hw S)) ∧
    st.cnt ≤ res.2.cnt ∧
    res.2.cnt ≤ st.cnt + ts.length * q ∧
    (∀ c ∈ res.2.ones, c < res.2.cnt) ∧
    (∀ c, c < st.cnt → (c ∈ res.2.ones ↔ c ∈ st.ones)) ∧
    res.2.ones.card ≤ (res.2.seen.filter fun i => S i = true).card := by
  induction ts generalizing st with
  | nil =>
    exact ⟨rfl, le_rfl, by simp [traceList], hones_sub, fun _ _ => Iff.rfl, hones_card⟩
  | cons t ts ih =>
    dsimp only [traceList]
    have hmem_ov : overlayMemOf (inputMemOfBool hw S) (fun _ => none) = inputMemOfBool hw S := by
      funext i; rfl
    have h1 := traceTree_spec hw S t (fun _ => none) st hones_sub hones_card
    rw [hmem_ov] at h1
    have hq_t : t.probes (inputMemOfBool hw S) ≤ q := hq t List.mem_cons_self
    have h2 := ih (fun t' ht' => hq t' (List.mem_cons_of_mem t ht'))
      (traceTree hw S t (fun _ => none) st).2 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.2
    refine ⟨by rw [h1.1, h2.1]; rfl,
      h1.2.2.1.trans h2.2.1,
      by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
      h2.2.2.2.1,
      fun c hc => (h2.2.2.2.2.1 c (by have := h1.2.2.1; omega)).trans (h1.2.2.2.2.2.2.1 c hc),
      h2.2.2.2.2.2⟩

private lemma replayList_eq_traceList {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool)
    (ones : Finset ℕ) (ts : List (ProbeTree n w ℕ)) (st : TraceState n) (known : Fin n → Bool)
    (hknown : ∀ i ∈ st.seen, known i = S i)
    (hones_sub : ∀ c ∈ st.ones, c < st.cnt)
    (hones_card : st.ones.card ≤ (st.seen.filter fun i => S i = true).card)
    (hmatch : ∀ c, st.cnt ≤ c → c < (traceList hw S ts st).2.cnt →
      (c ∈ ones ↔ c ∈ (traceList hw S ts st).2.ones)) :
    replayList hw ones ts st.seen known st.cnt = (traceList hw S ts st).1 := by
  induction ts generalizing st known with
  | nil => rfl
  | cons t ts ih =>
    dsimp only [traceList, replayList] at hmatch ⊢
    have h1 := traceTree_spec hw S t (fun _ => none) st hones_sub hones_card
    have h2 := traceList_spec hw S ts
      (ts.foldl (fun m t' => max m (t'.probes (inputMemOfBool hw S))) 0)
      (by
        intro t' ht'
        have hle : ∀ (l : List (ProbeTree n w ℕ)) (acc : ℕ),
            ∀ x ∈ l, x.probes (inputMemOfBool hw S) ≤
              l.foldl (fun m y => max m (y.probes (inputMemOfBool hw S))) acc := by
          intro l
          induction l with
          | nil => intro _ _ h; exact absurd h List.not_mem_nil
          | cons y ys ihy =>
            intro acc x hx
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hx with rfl | hx'
            · have hmono : ∀ (l' : List (ProbeTree n w ℕ)) (a : ℕ),
                  a ≤ l'.foldl (fun m z => max m (z.probes (inputMemOfBool hw S))) a := by
                intro l'
                induction l' with
                | nil => intro a; exact le_rfl
                | cons z zs ihz =>
                  intro a; simp only [List.foldl_cons]
                  exact (le_max_left _ _).trans (ihz _)
              exact (le_max_right _ _).trans (hmono ys _)
            · exact ihy _ x hx'
        exact hle ts 0 t' ht')
      (traceTree hw S t (fun _ => none) st).2 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.2
    have hmatch1 : ∀ c, st.cnt ≤ c → c < (traceTree hw S t (fun _ => none) st).2.cnt →
        (c ∈ ones ↔ c ∈ (traceTree hw S t (fun _ => none) st).2.ones) := by
      intro c hc1 hc2
      have htot := hmatch c hc1 (lt_of_lt_of_le hc2 h2.2.1)
      have hpres := h2.2.2.2.2.1 c hc2
      exact htot.trans hpres
    have hrp := replayTree_eq_traceTree hw S ones t (fun _ => none) st known hknown
      hones_sub hones_card hmatch1
    rw [hrp.1, hrp.2.1, hrp.2.2.1]
    congr 1
    exact ih (traceTree hw S t (fun _ => none) st).2 _
      (fun i hi => hrp.2.2.2 i (by rwa [hrp.2.1])) h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.2
      (fun c hc1 hc2 => hmatch c (h1.2.2.1.trans hc1) hc2)

/-- **Bille et al. (2014, Lemma 4) unconditional cell-probe lower bound for LCE**:
any non-uniform cell-probe data structure for `LCE` on length-`n` binary strings using `s` bits of
extra space on top of the input and at most `q` input-cell probes per query satisfies
`n / (max s 1 + 1) ≤ 6 * q` whenever `3 * (max s 1 + 1) ≤ n` (i.e., `q = Ω(n / s)`). -/
theorem bille_lce_cellProbe_lb {n w s q : ℕ} (hw : 1 ≤ w)
    (ds : LCECellProbeDS n w s q) (hn : 3 * (max s 1 + 1) ≤ n) :
    n / (max s 1 + 1) ≤ 6 * q := by
  let k := max s 1
  have hk_pos : 1 ≤ k := le_max_right s 1
  have hs_le_k : s ≤ k := le_max_left s 1
  let L := n / (k + 1)
  have hL_ge : 3 ≤ L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hfit : (k + 1) * L ≤ n := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (k + 1)
  -- Encoding map on Fin k → Fin L into BitString s × {A ⊆ range (k * q) | A.card ≤ k}
  let EncCod := BitString s × {A : Finset ℕ // A ∈ (Finset.range (k * q)).powerset.filter
    fun A => A.card ≤ k}
  let treesOf : BitString s → List (ProbeTree n w ℕ) := fun aux =>
    (List.finRange k).map fun j => ds.query aux 0 ((j.1 + 1) * L)
  have htrees_len : ∀ aux, (treesOf aux).length = k := by
    intro aux; simp [treesOf]
  have henc_prop : ∀ r : Fin k → Fin L,
      let S := hardString (n := n) r
      let aux := ds.preprocess S
      let tr := traceList hw S (treesOf aux) ⟨∅, 0, ∅⟩
      tr.2.ones ∈ (Finset.range (k * q)).powerset.filter (fun A => A.card ≤ k) ∧
      replayList hw tr.2.ones (treesOf aux) ∅ (fun _ => false) 0 =
        (List.finRange k).map (fun j => (r j).1) := by
    intro r
    let S := hardString (n := n) r
    let aux := ds.preprocess S
    have hq_all : ∀ t ∈ treesOf aux, t.probes (inputMemOfBool hw S) ≤ q := by
      intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      have hj_lt : (j.1 + 1) * L < n := by
        have h1 : (j.1 + 1) * L + L ≤ (k + 1) * L := by
          have : j.1 + 2 ≤ k + 1 := by omega
          calc (j.1 + 1) * L + L = (j.1 + 2) * L := by ring
            _ ≤ (k + 1) * L := Nat.mul_le_mul_right L this
        omega
      exact ds.probes_le hw S 0 ((j.1 + 1) * L) (by omega) hj_lt
    have htr := traceList_spec hw S (treesOf aux) q hq_all ⟨∅, 0, ∅⟩
      (fun _ h => absurd h (Finset.notMem_empty _)) (by simp)
    have hcnt_le : (traceList hw S (treesOf aux) ⟨∅, 0, ∅⟩).2.cnt ≤ k * q := by
      simpa [htrees_len] using htr.2.2.1
    have hcard_le : (traceList hw S (treesOf aux) ⟨∅, 0, ∅⟩).2.ones.card ≤ k := by
      calc (traceList hw S (treesOf aux) ⟨∅, 0, ∅⟩).2.ones.card
          ≤ ((traceList hw S (treesOf aux) ⟨∅, 0, ∅⟩).2.seen.filter fun i => S i = true).card :=
            htr.2.2.2.2.2
        _ ≤ ((Finset.univ : Finset (Fin n)).filter fun i => S i = true).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ ≤ k := hardString_card_ones_le hfit r
    constructor
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun c hc => Finset.mem_range.mpr (lt_of_lt_of_le (htr.2.2.2.1 c hc) hcnt_le),
        hcard_le⟩
    · have hrp := replayList_eq_traceList hw S
        (traceList hw S (treesOf aux) ⟨∅, 0, ∅⟩).2.ones
        (treesOf aux) ⟨∅, 0, ∅⟩ (fun _ => false)
        (fun _ h => absurd h (Finset.notMem_empty _))
        (fun _ h => absurd h (Finset.notMem_empty _)) (by simp)
        (fun _ _ _ => Iff.rfl)
      rw [hrp, htr.1, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_apply]
      have hj_lt : (j.1 + 1) * L < n := by
        have h1 : (j.1 + 1) * L + L ≤ (k + 1) * L := by
          have : j.1 + 2 ≤ k + 1 := by omega
          calc (j.1 + 1) * L + L = (j.1 + 2) * L := by ring
            _ ≤ (k + 1) * L := Nat.mul_le_mul_right L this
        omega
      rw [ds.correct hw S 0 ((j.1 + 1) * L) (by omega) hj_lt]
      exact hardString_lce (by omega) hfit r j
  let enc : (Fin k → Fin L) → EncCod := fun r =>
    let S := hardString (n := n) r
    let aux := ds.preprocess S
    let tr := traceList hw S (treesOf aux) ⟨∅, 0, ∅⟩
    (aux, ⟨tr.2.ones, (henc_prop r).1⟩)
  have henc_inj : Function.Injective enc := by
    intro r₁ r₂ heq
    have haux : ds.preprocess (hardString (n := n) r₁) = ds.preprocess (hardString (n := n) r₂) :=
      congrArg Prod.fst heq
    have hones : (traceList hw (hardString (n := n) r₁)
          (treesOf (ds.preprocess (hardString (n := n) r₁))) ⟨∅, 0, ∅⟩).2.ones =
        (traceList hw (hardString (n := n) r₂)
          (treesOf (ds.preprocess (hardString (n := n) r₂))) ⟨∅, 0, ∅⟩).2.ones :=
      congrArg (fun p => p.2.1) heq
    have hlist : (List.finRange k).map (fun j => (r₁ j).1) =
        (List.finRange k).map (fun j => (r₂ j).1) := by
      have h1 := (henc_prop r₁).2
      have h2 := (henc_prop r₂).2
      rw [← h1, ← h2, hones, haux]
    funext j
    have hget := congrArg (fun l => l[j.1]?) hlist
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      List.getElem_map, List.getElem_map, List.getElem_finRange] at hget
    simp only [Fin.cast_mk, Fin.eta] at hget
    exact Fin.ext (Option.some.inj hget)
  have hcard_le : Fintype.card (Fin k → Fin L) ≤ Fintype.card EncCod :=
    Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_coe, card_powerset_le_card] at hcard_le
  have hcard_bs : Fintype.card (BitString s) = 2 ^ s := by
    change Fintype.card (Fin s → Bool) = 2 ^ s
    simp
  rw [hcard_bs] at hcard_le
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · exfalso
    have hsum1 : ∑ j ∈ Finset.range (k + 1), Nat.choose (k * 0) j = 1 := by
      rw [Nat.mul_zero, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
    rw [hsum1, Nat.mul_one] at hcard_le
    have h2_le_L : 2 ^ k < L ^ k := Nat.pow_lt_pow_left (by omega : 2 < L) (by omega)
    have h2s_le : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hs_le_k
    omega
  · have hsum := sum_choose_le_three_mul_pow k hq_pos
    have h2s_le : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hs_le_k
    have hpow_le : L ^ k ≤ (6 * q) ^ k := by
      calc L ^ k ≤ 2 ^ s * ∑ j ∈ Finset.range (k + 1), Nat.choose (k * q) j := hcard_le
        _ ≤ 2 ^ k * (3 * q) ^ k := Nat.mul_le_mul h2s_le hsum
        _ = (2 * (3 * q)) ^ k := (Nat.mul_pow 2 (3 * q) k).symm
        _ = (6 * q) ^ k := by ring
    change L ≤ 6 * q
    by_contra hgt
    have : (6 * q) ^ k < L ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega

end BilleLowerBound

section IPMReduction

/-! ### Binary search reduction from LCE to IPM (`main.tex` lines 464–472) -/

/-- Test whether an `IPM` answer represents a nonempty set of occurrences. -/
@[expose] def ipmNonempty : Option ArithProg → Bool
  | none => false
  | some ap => decide (0 < ap.count)

/-- Binary-search `ProbeTree` computing `LCE(i, j)` in `fuel` iterations using an `IPM` oracle
to test substring equality `S[i .. i + m) = S[j .. j + m)` (`main.tex` lines 469–470). -/
@[expose] def lceSearchTree {n w s q : ℕ} (ds : IPMCellProbeDS n w s q)
    (aux : BitString s) (i j : ℕ) : ℕ → ℕ → ℕ → ProbeTree n w ℕ
  | 0, lo, _ => pure lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      ds.query aux i (i + mid) j (j + mid) >>= fun res =>
        if ipmNonempty res then
          lceSearchTree ds aux i j fuel mid hi
        else
          lceSearchTree ds aux i j fuel lo (mid - 1)
    else
      pure lo

/-- Build an `LCE` query tree from an `IPM` data structure using `Nat.log 2 n + 1` steps. -/
@[expose] def lceTreeOfIPM {n w s q : ℕ} (ds : IPMCellProbeDS n w s q)
    (aux : BitString s) (i j : ℕ) : ProbeTree n w ℕ :=
  lceSearchTree ds aux i j (Nat.log 2 n + 1) 0 (min (n - i) (n - j))

private lemma ipm_eq_test_iff {n w s q : ℕ} (hw : 1 ≤ w) (ds : IPMCellProbeDS n w s q)
    (S : Fin n → Bool) {i j m : ℕ} (hm : 0 < m) (hi : i + m ≤ n) (hj : j + m ≤ n) :
    ipmNonempty ((ds.query (ds.preprocess S) i (i + m) j (j + m)).eval (inputMemOfBool hw S)) =
      true ↔ m ≤ lce (boolListOfFun S) i j := by
  have hlen : (boolListOfFun S).length = n := boolListOfFun_length S
  have hcorr := ds.correct hw S i (i + m) j (j + m) (by omega) hi (by omega) hj (by omega)
  have hslice_iff :
      (∃ x, OccursAt (slice (boolListOfFun S) i (i + m))
        (slice (boolListOfFun S) j (j + m)) x) ↔
      slice (boolListOfFun S) i (i + m) = slice (boolListOfFun S) j (j + m) := by
    constructor
    · rintro ⟨x, hx1, hx2⟩
      rw [slice_length _ (by rw [hlen]; omega), slice_length _ (by rw [hlen]; omega)] at hx1
      have hx0 : x = 0 := by omega
      subst hx0
      rw [slice_length _ (by rw [hlen]; omega), slice_slice _ (by omega)] at hx2
      have hjm : j + (0 + (i + m - i)) = j + m := by omega
      rw [Nat.add_zero, hjm] at hx2
      exact hx2.symm
    · intro heq
      refine ⟨0, by rw [slice_length _ (by rw [hlen]; omega),
        slice_length _ (by rw [hlen]; omega)]; omega, ?_⟩
      rw [slice_length _ (by rw [hlen]; omega), slice_slice _ (by omega)]
      have hjm : j + (0 + (i + m - i)) = j + m := by omega
      rw [Nat.add_zero, hjm]
      exact heq.symm
  have hlce_iff : m ≤ lce (boolListOfFun S) i j ↔
      slice (boolListOfFun S) i (i + m) = slice (boolListOfFun S) j (j + m) := by
    rw [le_lce_iff (by rw [hlen]; omega) (by rw [hlen]; omega)]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by rw [hlen]; omega, by rw [hlen]; omega, h⟩⟩
  rw [hlce_iff, ← hslice_iff]
  cases hres : (ds.query (ds.preprocess S) i (i + m) j (j + m)).eval (inputMemOfBool hw S) with
  | none =>
    rw [hres] at hcorr
    simp only [ipmNonempty, Bool.false_eq_true, false_iff, not_exists]
    exact hcorr
  | some ap =>
    rw [hres] at hcorr
    simp only [ipmNonempty, decide_eq_true_eq]
    constructor
    · intro hpos
      refine ⟨ap.start, (hcorr ap.start).mp ?_⟩
      exact ⟨0, hpos, by simp⟩
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk, _⟩ := (hcorr x).mpr hx
      omega

private lemma lceSearchTree_spec {n w s q : ℕ} (hw : 1 ≤ w) (ds : IPMCellProbeDS n w s q)
    (S : Fin n → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∀ (fuel lo hi' : ℕ),
      lo ≤ lce (boolListOfFun S) i j →
      lce (boolListOfFun S) i j ≤ hi' →
      hi' ≤ min (n - i) (n - j) →
      hi' - lo < 2 ^ fuel →
      (lceSearchTree ds (ds.preprocess S) i j fuel lo hi').eval (inputMemOfBool hw S) =
        lce (boolListOfFun S) i j ∧
      (lceSearchTree ds (ds.preprocess S) i j fuel lo hi').probes (inputMemOfBool hw S) ≤
        fuel * q
  | 0, lo, hi', hlo, hhi, _, hspan => by
    simp only [pow_zero] at hspan
    refine ⟨by simp only [lceSearchTree, ProbeTree.eval_pure]; omega, by simp [lceSearchTree]⟩
  | fuel + 1, lo, hi', hlo, hhi, hbound, hspan => by
    dsimp only [lceSearchTree]
    by_cases hlt : lo < hi'
    · rw [ite_eq_left hlt]
      let mid := (lo + hi' + 1) / 2
      have hmid_pos : 0 < mid := by omega
      have hmid_le : mid ≤ hi' := by omega
      have hmi : i + mid ≤ n := by omega
      have hmj : j + mid ≤ n := by omega
      have hro := ds.read_only hw S i (i + mid) j (j + mid) (by omega) hmi (by omega) hmj (by omega)
      have hpr := ds.probes_le hw S i (i + mid) j (j + mid) (by omega) hmi (by omega) hmj (by omega)
      have htest := ipm_eq_test_iff hw ds S hmid_pos hmi hmj
      rw [ProbeTree.eval_bind, hro, ProbeTree.probes_bind]
      change _ ∧ (ds.query (ds.preprocess S) i (i + mid) j (j + mid)).probes (inputMemOfBool hw S) +
        (if ipmNonempty ((ds.query (ds.preprocess S) i (i + mid) j (j + mid)).eval
            (inputMemOfBool hw S)) then
          lceSearchTree ds (ds.preprocess S) i j fuel mid hi'
        else
          lceSearchTree ds (ds.preprocess S) i j fuel lo (mid - 1)).probes
          ((ds.query (ds.preprocess S) i (i + mid) j (j + mid)).nextMem (inputMemOfBool hw S)) ≤ _
      rw [hro]
      by_cases hne : ipmNonempty ((ds.query (ds.preprocess S) i (i + mid) j (j + mid)).eval
          (inputMemOfBool hw S)) = true
      · rw [ite_eq_left hne]
        have hmle : mid ≤ lce (boolListOfFun S) i j := htest.mp hne
        have hrec := lceSearchTree_spec hw ds S hi hj fuel mid hi' hmle hhi hbound (by
          rw [pow_succ] at hspan; omega)
        refine ⟨hrec.1, ?_⟩
        dsimp only [mid] at hpr hrec ⊢
        rw [Nat.add_mul, Nat.one_mul]; omega
      · rw [ite_eq_right hne]
        have hmlt : lce (boolListOfFun S) i j < mid := by
          by_contra hge
          exact hne (htest.mpr (by omega))
        have hrec := lceSearchTree_spec hw ds S hi hj fuel lo (mid - 1) hlo (by omega) (by omega)
          (by rw [pow_succ] at hspan; omega)
        refine ⟨hrec.1, ?_⟩
        dsimp only [mid] at hpr hrec ⊢
        rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [ite_eq_right hlt]
      refine ⟨by simp only [ProbeTree.eval_pure]; omega, by simp [ProbeTree.probes_pure]⟩

/-- Construct an `LCECellProbeDS` with probe bound `(Nat.log 2 n + 1) * q` from any
`IPMCellProbeDS` with probe bound `q` (`main.tex` lines 468–471). -/
@[expose] def lceDSOfIPM {n w s q : ℕ} (ds : IPMCellProbeDS n w s q) :
    LCECellProbeDS n w s ((Nat.log 2 n + 1) * q) where
  preprocess := ds.preprocess
  query := lceTreeOfIPM ds
  probes_le := by
    intro hw S i j hi hj
    have hlen : (boolListOfFun S).length = n := boolListOfFun_length S
    have hlce_le : lce (boolListOfFun S) i j ≤ min (n - i) (n - j) := by
      have h := (le_lce_iff (S := boolListOfFun S) (i := i) (j := j)
        (by rw [hlen]; omega) (by rw [hlen]; omega)).mp le_rfl
      have h1 := h.1
      have h2 := h.2.1
      rw [hlen] at h1 h2; omega
    have hspan : min (n - i) (n - j) - 0 < 2 ^ (Nat.log 2 n + 1) := by
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      omega
    exact (lceSearchTree_spec hw ds S hi hj (Nat.log 2 n + 1) 0 (min (n - i) (n - j))
      (Nat.zero_le _) hlce_le le_rfl hspan).2
  correct := by
    intro hw S i j hi hj
    have hlen : (boolListOfFun S).length = n := boolListOfFun_length S
    have hlce_le : lce (boolListOfFun S) i j ≤ min (n - i) (n - j) := by
      have h := (le_lce_iff (S := boolListOfFun S) (i := i) (j := j)
        (by rw [hlen]; omega) (by rw [hlen]; omega)).mp le_rfl
      have h1 := h.1
      have h2 := h.2.1
      rw [hlen] at h1 h2; omega
    have hspan : min (n - i) (n - j) - 0 < 2 ^ (Nat.log 2 n + 1) := by
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      omega
    exact (lceSearchTree_spec hw ds S hi hj (Nat.log 2 n + 1) 0 (min (n - i) (n - j))
      (Nat.zero_le _) hlce_le le_rfl hspan).1

/-- **Lemma 3.8 (`\label{lemma:ipm-lb}`, non-uniform cell-probe lower bound for IPM)**:
any non-uniform cell-probe data structure for `IPM` on length-`n` binary strings using `s` bits
of auxiliary space on top of the input and at most `q` input-cell probes per query satisfies
`n / (max s 1 + 1) ≤ 6 * q * (Nat.log 2 n + 1)` whenever `3 * (max s 1 + 1) ≤ n`, i.e.,
`q = Ω(n / (s log n))`. -/
theorem ipm_cellProbe_lower_bound {n w s q : ℕ} (hw : 1 ≤ w)
    (ds : IPMCellProbeDS n w s q) (hn : 3 * (max s 1 + 1) ≤ n) :
    n / (max s 1 + 1) ≤ 6 * q * (Nat.log 2 n + 1) := by
  have h := bille_lce_cellProbe_lb hw (lceDSOfIPM ds) hn
  calc n / (max s 1 + 1) ≤ 6 * ((Nat.log 2 n + 1) * q) := h
    _ = 6 * q * (Nat.log 2 n + 1) := by ring

end IPMReduction

end Papers.arxiv_2404_17502
