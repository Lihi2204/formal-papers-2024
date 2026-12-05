module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.Defs
public import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gonzalez Clustering and Approximate Binary-Search Bracketing (Section 4.2)

This module formalizes the clustering foundation of Section 4.2 of `arXiv:2407.19304` together
with the reusable approximate binary-search bracketing primitive built on
`CslibFrontier.Algorithms.Lean.Query.BinarySearch`:

* `lowerBound_boundary`: unconditional boundary characterization of
  `Cslib.Algorithms.Lean.lowerBound` for arbitrary Boolean predicates (without requiring
  monotonicity inside an approximate decision transition band).
* `approxBracket` and `approxBracket_spec`: `O(log N)` binary-search bracketing of the optimal
  threshold using `Cslib.Query.lowerBoundQ`.
* `gonzalezList`, `gonzalezCenters`, `gonzalezRadius`, `gonzalezRank`, `gonzalezIndex`, and
  `gonzalezCandidateSet` built directly on `Cslib.Algorithms.Lean.KCenter.gonzalez`.
* `lemma_clustered` (**Lemma 13 (`lem:clustered`)**, `main.tex:777-813`): for any `t`-spanner `P`,
  `0 < ε ≤ 1`, and query square `S` of side `2r`, there exists `T ⊆ V` with `|T| ≤ 82 (t / ε)²`
  covering every `v ∈ V ∩ S` within graph distance `ε r`.
-/

public section

namespace Papers.arxiv_2407_19304

/-! ### Boundary characterization and approximate bracketing via `Cslib.Query.lowerBoundQ` -/

/-- Unconditional boundary characterization of `Cslib.Algorithms.Lean.lowerBound`: for ANY Boolean
predicate `t : ℕ → Bool` (even non-monotone inside an approximate transition band), the output
`k = lowerBound t lo hi` satisfies `lo ≤ k ≤ max lo hi`, `t (k - 1) = true` whenever `lo < k`, and
`t k = false` whenever `k < hi`. -/
theorem lowerBound_boundary (t : ℕ → Bool) (lo hi : ℕ) :
    let k := Cslib.Algorithms.Lean.lowerBound t lo hi
    lo ≤ k ∧ k ≤ max lo hi ∧ (lo < k → t (k - 1) = true) ∧ (k < hi → t k = false) := by
  fun_induction Cslib.Algorithms.Lean.lowerBound t lo hi with
  | case1 lo hi hlt htm ihR =>
    rcases ihR with ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, by omega, fun hlk ↦ ?_, h4⟩
    by_cases hgt : (lo + hi) / 2 + 1 < Cslib.Algorithms.Lean.lowerBound t ((lo + hi) / 2 + 1) hi
    · exact h3 hgt
    · have heq : Cslib.Algorithms.Lean.lowerBound t ((lo + hi) / 2 + 1) hi - 1 = (lo + hi) / 2 := by
        omega
      rw [heq]; exact htm
  | case2 lo hi hlt htm ihL =>
    rcases ihL with ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by omega, h3, fun hkh ↦ ?_⟩
    by_cases hlt' : Cslib.Algorithms.Lean.lowerBound t lo ((lo + hi) / 2) < (lo + hi) / 2
    · exact h4 hlt'
    · have heq : Cslib.Algorithms.Lean.lowerBound t lo ((lo + hi) / 2) = (lo + hi) / 2 := by omega
      rw [heq]
      exact Bool.eq_false_iff.mpr htm
  | case3 lo hi hle =>
    exact ⟨le_rfl, le_max_left _ _, fun h ↦ by omega, fun h ↦ by omega⟩

/-- Two Boolean predicates agreeing on `[lo, hi)` yield the same `lowerBound`. -/
theorem lowerBound_congr (t₁ t₂ : ℕ → Bool) (lo hi : ℕ)
    (heq : ∀ m, lo ≤ m → m < hi → t₁ m = t₂ m) :
    Cslib.Algorithms.Lean.lowerBound t₁ lo hi = Cslib.Algorithms.Lean.lowerBound t₂ lo hi := by
  fun_induction Cslib.Algorithms.Lean.lowerBound t₁ lo hi with
  | case1 lo hi hlt ht1 ihR =>
    have ht2 : t₂ ((lo + hi) / 2) = true := by
      rw [← heq _ (by omega) (by omega)]; exact ht1
    conv_rhs => unfold Cslib.Algorithms.Lean.lowerBound
    simp only [hlt, ↓reduceDIte, ht2]
    exact ihR fun m h1' h2' ↦ heq m (by omega) h2'
  | case2 lo hi hlt ht1 ihL =>
    have ht2 : ¬ t₂ ((lo + hi) / 2) = true := by
      rw [← heq _ (by omega) (by omega)]; exact ht1
    conv_rhs => unfold Cslib.Algorithms.Lean.lowerBound
    simp only [hlt, ↓reduceDIte, ht2]
    exact ihL fun m h1' h2' ↦ heq m h1' (by omega)
  | case3 lo hi hle =>
    rw [Cslib.Algorithms.Lean.lowerBound_of_le t₂ (by omega)]

/-- Approximate binary-search bracketing on a monotone array `f : ℕ → ℝ` of length `N` using
`Cslib.Query.lowerBoundQ` (`≤ Nat.log 2 N + 1` calls to `dec`): returns `(lo, hi)` where
`lo : ℝ` (clamped below at `0`) satisfies `lo < opt` (when `0 < opt`), `hi : WithTop ℝ` satisfies
`opt ≤ (1 + α) * b` whenever `hi = some b` (with `0 < b` and `dec b = true`), and no element
`f k` (`k < N`) lies strictly between `lo` and `hi`. -/
noncomputable def approxBracket (dec : ℝ → Bool) (f : ℕ → ℝ) (N : ℕ) : ℝ × WithTop ℝ :=
  let j := (Cslib.Query.lowerBoundQ 0 N).eval
    (Cslib.Query.ProbeQuery.oracleOf fun m ↦ !(dec (f m)))
  let lo : ℝ := if 0 < j then max 0 (f (j - 1)) else 0
  let hi : WithTop ℝ := if j < N then (f j : WithTop ℝ) else ⊤
  (lo, hi)

/-- Exact number of calls to `dec` made by `approxBracket`. -/
noncomputable def approxBracketCalls (dec : ℝ → Bool) (f : ℕ → ℝ) (N : ℕ) : ℕ :=
  (Cslib.Query.lowerBoundQ 0 N).countQueries
    (Cslib.Query.ProbeQuery.oracleOf fun m ↦ !(dec (f m)))

theorem approxBracketCalls_le (dec : ℝ → Bool) (f : ℕ → ℝ) (N : ℕ) :
    approxBracketCalls dec f N ≤ Nat.log 2 N + 1 := by
  have h := Cslib.Query.countQueries_lowerBoundQ_le
    (Cslib.Query.ProbeQuery.oracleOf fun m ↦ !(dec (f m))) 0 N
  simpa [approxBracketCalls] using h

theorem approxBracket_spec (dec : ℝ → Bool) (f : ℕ → ℝ) (N : ℕ)
    (hf_mono : ∀ a b, a ≤ b → b < N → f a ≤ f b)
    {opt α : ℝ} (hopt : 0 < opt)
    (hdec_neg : ∀ r : ℝ, r ≤ 0 → dec r = false)
    (hdec_yes : ∀ r : ℝ, 0 < r → opt ≤ r → dec r = true)
    (hdec_no : ∀ r : ℝ, 0 < r → dec r = true → opt ≤ (1 + α) * r) :
    let br := approxBracket dec f N
    approxBracketCalls dec f N ≤ Nat.log 2 N + 1 ∧
    0 ≤ br.1 ∧ br.1 < opt ∧
    (∀ b : ℝ, br.2 = (b : WithTop ℝ) → 0 < b ∧ dec b = true ∧ opt ≤ (1 + α) * b) ∧
    (∀ k < N, f k ≤ br.1 ∨ br.2 ≤ (f k : WithTop ℝ)) := by
  have hcalls := approxBracketCalls_le dec f N
  have heval : (Cslib.Query.lowerBoundQ 0 N).eval
        (Cslib.Query.ProbeQuery.oracleOf fun m ↦ !(dec (f m))) =
      Cslib.Algorithms.Lean.lowerBound (fun m ↦ !(dec (f m))) 0 N := by
    rw [Cslib.Query.eval_lowerBoundQ]; rfl
  have ⟨h0j, hjN, hprev, hcurr⟩ := lowerBound_boundary (fun m ↦ !(dec (f m))) 0 N
  set j := Cslib.Algorithms.Lean.lowerBound (fun m ↦ !(dec (f m))) 0 N
  simp only [approxBracket, heval]
  refine ⟨hcalls, ?_, ?_, ?_, ?_⟩
  · split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · split_ifs with hj0
    · refine max_lt hopt ?_
      have hdf : dec (f (j - 1)) = false := by
        have ht := hprev hj0
        simpa [Bool.not_eq_true'] using ht
      by_contra hge
      push Not at hge
      have hpos : 0 < f (j - 1) := lt_of_lt_of_le hopt hge
      have := hdec_yes (f (j - 1)) hpos hge
      rw [hdf] at this; exact Bool.false_ne_true this
    · exact hopt
  · intro b hb
    split_ifs at hb with hjlt
    · have hbeq : f j = b := WithTop.coe_injective hb
      subst hbeq
      have hdt : dec (f j) = true := by
        have hf := hcurr hjlt
        simpa [Bool.not_eq_false'] using hf
      have hpos : 0 < f j := by
        by_contra hle
        push Not at hle
        rw [hdec_neg (f j) hle] at hdt
        exact Bool.false_ne_true hdt
      exact ⟨hpos, hdt, hdec_no (f j) hpos hdt⟩
    · exact absurd hb WithTop.top_ne_coe
  · intro k hk
    by_cases hkj : k < j
    · left
      have hj0 : 0 < j := by omega
      simp only [hj0, ↓reduceIte]
      have hjN' : j - 1 < N := by omega
      exact le_trans (hf_mono k (j - 1) (by omega) hjN') (le_max_right _ _)
    · right
      have hjlt : j < N := by omega
      simp only [hjlt, ↓reduceIte, WithTop.coe_le_coe]
      exact hf_mono j k (by omega) hk

/-! ### Reusable Gonzalez `k`-center clustering API (`CslibFrontier`) -/

section GonzalezAPI

/-- Full list of vertices of `V` for Gonzalez's farthest-first traversal. -/
noncomputable def vertList (V : Type*) [Fintype V] : List V :=
  (Finset.univ : Finset V).toList

/-- First `k` Gonzalez centers of `P` under shortest-path distance `P.vertexDist`. -/
noncomputable def gonzalezList {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (k : ℕ) : List V :=
  Cslib.Algorithms.Lean.KCenter.gonzalez P.vertexDist (vertList V) k

/-- Finite set `C_k` of the first `k` Gonzalez centers of `P`. -/
noncomputable def gonzalezCenters {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (k : ℕ) : Finset V :=
  (gonzalezList P k).toFinset

theorem gonzalezCenters_eq_toFinset {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (k : ℕ) :
    gonzalezCenters P k = (gonzalezList P k).toFinset := by rfl

/-- Clustering radius `r_k = max_{v ∈ V} min_{c ∈ C_k} d_P(v, c)`. -/
noncomputable def gonzalezRadius {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (k : ℕ) : WithTop ℝ :=
  Cslib.Algorithms.Lean.KCenter.radius P.vertexDist (gonzalezCenters P k)

private theorem mem_vertList {V : Type*} [Fintype V] (v : V) : v ∈ vertList V :=
  Finset.mem_toList.mpr (Finset.mem_univ v)

private theorem vertList_ne_nil {V : Type*} [Fintype V] [Nonempty V] : vertList V ≠ [] := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact List.ne_nil_of_mem (mem_vertList v)

private theorem vertList_toFinset_card {V : Type*} [Fintype V] [DecidableEq V] :
    (vertList V).toFinset.card = Fintype.card V := by
  have : (vertList V).toFinset = Finset.univ := by
    ext v; simp [vertList]
  rw [this, Finset.card_univ]

private theorem vertexDist_pos_of_ne {V : Type*} [Finite V]
    (P : GeometricGraph V) (hconn : P.graph.Connected) {u v : V} (hne : u ≠ v) :
    0 < P.vertexDist u v :=
  lt_of_lt_of_le (dist_pos.mpr fun h ↦ hne (P.pos_injective h)) (P.dist_le_vertexDist (hconn u v))

theorem gonzalezList_prefix_succ {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (k : ℕ) :
    (gonzalezList P k) <+: (gonzalezList P (k + 1)) := by
  unfold gonzalezList
  rw [Cslib.Algorithms.Lean.KCenter.gonzalez_succ, Cslib.Algorithms.Lean.KCenter.farthestStep]
  cases (vertList V).argmax (Cslib.Algorithms.Lean.KCenter.centerDist P.vertexDist
      (Cslib.Algorithms.Lean.KCenter.gonzalez P.vertexDist (vertList V) k).toFinset) with
  | none => exact List.prefix_rfl
  | some x => exact List.prefix_append _ [x]

theorem gonzalezList_prefix_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) {j k : ℕ} (h : j ≤ k) :
    gonzalezList P j <+: gonzalezList P k := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (gonzalezList_prefix_succ P _)

theorem gonzalezList_length {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (k : ℕ) :
    (gonzalezList P k).length = k :=
  Cslib.Algorithms.Lean.KCenter.length_gonzalez vertList_ne_nil k

theorem gonzalezList_nodup {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (hconn : P.graph.Connected)
    {k : ℕ} (hk : k ≤ Fintype.card V) : (gonzalezList P k).Nodup :=
  Cslib.Algorithms.Lean.KCenter.nodup_gonzalez (d := P.vertexDist) (P := vertList V)
    P.vertexDist_self (fun _ _ hne ↦ vertexDist_pos_of_ne P hconn hne)
    ((vertList_toFinset_card (V := V)).symm ▸ hk)

theorem gonzalezCenters_mono {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) {j k : ℕ} (h : j ≤ k) :
    gonzalezCenters P j ⊆ gonzalezCenters P k := by
  intro v hv
  rw [gonzalezCenters, List.mem_toFinset] at hv ⊢
  exact (gonzalezList_prefix_of_le P h).subset hv

theorem gonzalezRadius_anti {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) {j k : ℕ} (h : j ≤ k) :
    gonzalezRadius P k ≤ gonzalezRadius P j :=
  Cslib.Algorithms.Lean.KCenter.radius_anti (gonzalezCenters_mono P h)

theorem gonzalezCenters_card {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (hconn : P.graph.Connected)
    {k : ℕ} (hk : k ≤ Fintype.card V) : (gonzalezCenters P k).card = k :=
  Cslib.Algorithms.Lean.KCenter.card_toFinset_gonzalez (d := P.vertexDist) (P := vertList V)
    P.vertexDist_self (fun _ _ hne ↦ vertexDist_pos_of_ne P hconn hne)
    ((vertList_toFinset_card (V := V)).symm ▸ hk)

theorem gonzalezCenters_full {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (hconn : P.graph.Connected) :
    gonzalezCenters P (Fintype.card V) = Finset.univ :=
  Finset.eq_univ_of_card _ (gonzalezCenters_card P hconn le_rfl)

theorem gonzalezRadius_full_le_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (hconn : P.graph.Connected) :
    gonzalezRadius P (Fintype.card V) ≤ (0 : WithTop ℝ) := by
  rw [← WithTop.coe_zero, gonzalezRadius, gonzalezCenters_full P hconn,
    Cslib.Algorithms.Lean.KCenter.radius_le_coe_iff]
  intro v
  exact ⟨v, Finset.mem_univ v, by simp⟩

theorem gonzalezRadius_ne_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (hconn : P.graph.Connected)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    gonzalezRadius P k ≠ ⊤ := by
  unfold gonzalezRadius
  have hne : (gonzalezCenters P k).Nonempty :=
    Finset.card_pos.mp (by rw [gonzalezCenters_card P hconn hkn]; omega)
  exact (Cslib.Algorithms.Lean.KCenter.radius_lt_top hne).ne

theorem gonzalezCenters_card_succ_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (k : ℕ) :
    (gonzalezCenters P (k + 1) \ gonzalezCenters P k).card ≤ 1 := by
  unfold gonzalezCenters gonzalezList
  rw [Cslib.Algorithms.Lean.KCenter.gonzalez_succ, Cslib.Algorithms.Lean.KCenter.farthestStep]
  cases (vertList V).argmax (Cslib.Algorithms.Lean.KCenter.centerDist P.vertexDist
      (Cslib.Algorithms.Lean.KCenter.gonzalez P.vertexDist (vertList V) k).toFinset) with
  | none => simp
  | some x =>
    have hsub :
        (Cslib.Algorithms.Lean.KCenter.gonzalez P.vertexDist (vertList V) k ++ [x]).toFinset \
        (Cslib.Algorithms.Lean.KCenter.gonzalez P.vertexDist (vertList V) k).toFinset ⊆ {x} := by
      intro v hv
      simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_singleton] at hv
      rcases hv with ⟨h1 | rfl, h2⟩
      · exact absurd h1 h2
      · exact Finset.mem_singleton_self v
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- 1-based Gonzalez rank of a vertex `v` in `gonzalezList P |V|`. -/
noncomputable def gonzalezRank {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (v : V) : ℕ :=
  (gonzalezList P (Fintype.card V)).idxOf v + 1

theorem gonzalezRank_eq_idxOf_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (v : V) :
    gonzalezRank P v = (gonzalezList P (Fintype.card V)).idxOf v + 1 := by rfl

theorem mem_gonzalezCenters_iff_rank_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (hconn : P.graph.Connected)
    {k : ℕ} (hk : k ≤ Fintype.card V) (v : V) :
    v ∈ gonzalezCenters P k ↔ gonzalezRank P v ≤ k := by
  have : Nonempty V := hconn.nonempty
  set L := gonzalezList P (Fintype.card V)
  have hnodup : L.Nodup := gonzalezList_nodup P hconn le_rfl
  have hlen : L.length = Fintype.card V := gonzalezList_length P (Fintype.card V)
  have hpref : gonzalezList P k <+: L := gonzalezList_prefix_of_le P hk
  have hlenk : (gonzalezList P k).length = k := gonzalezList_length P k
  have htake : gonzalezList P k = L.take k := by
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.take_left' hlenk]
  have hv_mem : v ∈ L := by
    have := gonzalezCenters_full P hconn
    have hv' : v ∈ gonzalezCenters P (Fintype.card V) := by rw [this]; exact Finset.mem_univ v
    exact List.mem_toFinset.mp hv'
  simp only [gonzalezCenters, gonzalezRank, List.mem_toFinset, htake]
  change v ∈ L.take k ↔ L.idxOf v + 1 ≤ k
  constructor
  · intro h
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp h
    rw [List.length_take, Nat.min_eq_left (by omega)] at hj
    rw [List.getElem_take] at hget
    have hidx : L.idxOf v = j := by
      have hidx_lt : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hv_mem
      have hget_idx : L[L.idxOf v]'hidx_lt = v := List.getElem_idxOf hidx_lt
      exact (List.Nodup.getElem_inj_iff hnodup).mp (hget_idx.trans hget.symm)
    omega
  · intro hle
    have hidx_lt : L.idxOf v < k := by omega
    have hidx_len : L.idxOf v < L.length := by omega
    rw [List.mem_iff_getElem]
    refine ⟨L.idxOf v, by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_idxOf]

/-- Key separation property of Gonzalez's algorithm: if `r_i ≥ ρ`, then every two distinct
centers in `C_i` are at shortest-path distance at least `ρ` (`main.tex:799-805`). -/
theorem gonzalezCenters_pairwise_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) {i : ℕ} {ρ : ℝ} (hρ : (ρ : WithTop ℝ) ≤ gonzalezRadius P i)
    {a b : V} (ha : a ∈ gonzalezCenters P i) (hb : b ∈ gonzalezCenters P i) (hne : a ≠ b) :
    ρ ≤ P.vertexDist a b := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt_rad : ((ρ - δ : ℝ) : WithTop ℝ) < gonzalezRadius P i :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by linarith)) hρ
  have hex : ∃ v : V, ((ρ - δ : ℝ) : WithTop ℝ) <
      Cslib.Algorithms.Lean.KCenter.centerDist P.vertexDist (gonzalezCenters P i) v := by
    by_contra hno
    push Not at hno
    have hle : gonzalezRadius P i ≤ ((ρ - δ : ℝ) : WithTop ℝ) := by
      unfold gonzalezRadius
      exact Cslib.Algorithms.Lean.KCenter.radius_le_iff.mpr hno
    exact not_lt_of_ge hle hlt_rad
  obtain ⟨v, hv⟩ := hex
  have hff := Cslib.Algorithms.Lean.KCenter.isFarthestFirst_gonzalez P.vertexDist (vertList V) i
  have hpw := hff.pairwise_lt P.vertexDist_comm (mem_vertList v) hv
  have hpwL : (gonzalezList P i).Pairwise fun x y ↦ ρ - δ < P.vertexDist x y :=
    (List.pairwise_append.mp hpw).1
  have haL : a ∈ gonzalezList P i := List.mem_toFinset.mp ha
  have hbL : b ∈ gonzalezList P i := List.mem_toFinset.mp hb
  have hlt : ρ - δ < P.vertexDist a b := by
    clear hρ hlt_rad hv hff hpw ha hb v
    generalize gonzalezList P i = L at hpwL haL hbL
    induction hpwL with
    | nil => exact absurd haL List.not_mem_nil
    | @cons x xs hrel _ ih =>
      rcases List.mem_cons.mp haL with rfl | ha'
      · rcases List.mem_cons.mp hbL with rfl | hb'
        · exact absurd rfl hne
        · exact hrel b hb'
      · rcases List.mem_cons.mp hbL with rfl | hb'
        · rw [P.vertexDist_comm]; exact hrel a ha'
        · exact ih ha' hb'
  linarith

/-- Planar grid packing inside a square `S.scale 2` of side `4r`: any subset of vertices in
`S.scale 2` with pairwise Euclidean distance `≥ (ε / t) * r` has size at most `81 * (t / ε)²`. -/
theorem card_packed_in_scaled_square {V : Type*} {t eps : ℝ}
    (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps ≤ 1)
    (P : GeometricGraph V) (S : Square2D) (hr : 0 < S.halfSide)
    (A : Finset V) (hA_in : ∀ v ∈ A, P.pos v ∈ (S.scale 2).toSet)
    (hA_sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (eps / t) * S.halfSide ≤ dist (P.pos a) (P.pos b)) :
    (A.card : ℝ) ≤ 81 * (t / eps) ^ 2 := by
  classical
  set r := S.halfSide
  set w := (eps / (2 * t)) * r
  have ht_pos : 0 < t := by linarith
  have hw_pos : 0 < w := by positivity
  set M := Nat.floor (8 * t / eps) + 1
  have hcoord : ∀ v ∈ A, ∀ i : Fin 2,
      let z := P.pos v i - (S.center i - 2 * r)
      0 ≤ z / w ∧ Nat.floor (z / w) < M := by
    intro v hv i z
    have hin := (Square2D.mem_toSet_iff (S.scale 2)).mp (hA_in v hv)
    simp only [Square2D.scale_center, Square2D.scale_halfSide] at hin
    have habs : |P.pos v i - S.center i| ≤ 2 * r := by
      fin_cases i
      · exact hin.1
      · exact hin.2
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    have hnn : 0 ≤ z / w := div_nonneg (by simp only [z]; linarith) hw_pos.le
    have hdiv : z / w ≤ 8 * t / eps := by
      have h4r : z ≤ 4 * r := by simp only [z]; linarith
      have h1' : z / w ≤ (4 * r) / w := div_le_div_of_nonneg_right h4r hw_pos.le
      have h2' : (4 * r) / w = 8 * t / eps := by
        simp only [w]; field_simp [hr.ne', h0.ne', ht_pos.ne']; ring
      linarith
    exact ⟨hnn, Nat.lt_succ_of_le (Nat.floor_mono hdiv)⟩
  let cell : V → Fin M × Fin M := fun v ↦
    let gx := min (Nat.floor ((P.pos v 0 - (S.center 0 - 2 * r)) / w)) (M - 1)
    let gy := min (Nat.floor ((P.pos v 1 - (S.center 1 - 2 * r)) / w)) (M - 1)
    (⟨gx, by omega⟩, ⟨gy, by omega⟩)
  have hinj : Set.InjOn cell (A : Set V) := by
    intro a ha b hb heq
    by_contra hne
    have hsep := hA_sep a ha b hb hne
    have ha0 := hcoord a ha 0
    have ha1 := hcoord a ha 1
    have hb0 := hcoord b hb 0
    have hb1 := hcoord b hb 1
    have h0eq : Nat.floor ((P.pos a 0 - (S.center 0 - 2 * r)) / w) =
        Nat.floor ((P.pos b 0 - (S.center 0 - 2 * r)) / w) := by
      have hc := congrArg (fun p : Fin M × Fin M ↦ p.1.1) heq
      dsimp only [cell] at hc
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hc
      exact hc
    have h1eq : Nat.floor ((P.pos a 1 - (S.center 1 - 2 * r)) / w) =
        Nat.floor ((P.pos b 1 - (S.center 1 - 2 * r)) / w) := by
      have hc := congrArg (fun p : Fin M × Fin M ↦ p.2.1) heq
      dsimp only [cell] at hc
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hc
      exact hc
    have habs_lt : ∀ (za zb : ℝ), 0 ≤ za / w → 0 ≤ zb / w →
        Nat.floor (za / w) = Nat.floor (zb / w) → |za - zb| < w := by
      intro za zb hza hzb hfl
      have h1a := Nat.floor_le hza
      have h2a := Nat.lt_floor_add_one (za / w)
      have h1b := Nat.floor_le hzb
      have h2b := Nat.lt_floor_add_one (zb / w)
      rw [hfl] at h1a h2a
      have hd : |za / w - zb / w| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hw_pos, div_lt_one hw_pos] at hd
      exact hd
    have hd0 : |P.pos a 0 - P.pos b 0| < w := by
      have h := habs_lt _ _ ha0.1 hb0.1 h0eq
      simpa only [sub_sub_sub_cancel_right] using h
    have hd1 : |P.pos a 1 - P.pos b 1| < w := by
      have h := habs_lt _ _ ha1.1 hb1.1 h1eq
      simpa only [sub_sub_sub_cancel_right] using h
    have hdist_lt : dist (P.pos a) (P.pos b) < 2 * w := by
      have hle := dist_le_sqrt_two_mul_max (P.pos a) (P.pos b)
      have hmax : max |P.pos a 0 - P.pos b 0| |P.pos a 1 - P.pos b 1| < w := max_lt hd0 hd1
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      calc dist (P.pos a) (P.pos b)
          ≤ Real.sqrt 2 * max |P.pos a 0 - P.pos b 0| |P.pos a 1 - P.pos b 1| := hle
        _ < Real.sqrt 2 * w := mul_lt_mul_of_pos_left hmax hsq_pos
        _ ≤ 2 * w := mul_le_mul_of_nonneg_right hsq2 hw_pos.le
    have h2w : 2 * w = (eps / t) * r := by
      simp only [w]; field_simp [ht_pos.ne']
    linarith
  have hcard_nat : A.card ≤ M * M := by
    calc A.card = (A.image cell).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin M × Fin M) := Finset.card_le_univ _
      _ = M * M := by simp
  have hM_le : (M : ℝ) ≤ 9 * (t / eps) := by
    have h1' : (Nat.floor (8 * t / eps) : ℝ) ≤ 8 * t / eps := Nat.floor_le (by positivity)
    have h2' : (1 : ℝ) ≤ t / eps := by rw [le_div_iff₀ h0]; linarith
    have h3' : 8 * t / eps = 8 * (t / eps) := by ring
    simp only [M]; push_cast; linarith
  have hcard_R : (A.card : ℝ) ≤ (M : ℝ) * (M : ℝ) := by exact_mod_cast hcard_nat
  have hsq : (M : ℝ) * (M : ℝ) ≤ (9 * (t / eps)) * (9 * (t / eps)) :=
    mul_le_mul hM_le hM_le (Nat.cast_nonneg _) (by positivity)
  linarith [show (9 * (t / eps)) * (9 * (t / eps)) = 81 * (t / eps) ^ 2 by ring]

/-- Canonical Gonzalez candidate index `k* ∈ [1, |V|]` for threshold `ρ = ε r`: the first `k ≥ 1`
with `gonzalezRadius P k < ρ`. -/
noncomputable def gonzalezIndex {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (ρ : ℝ) : ℕ := by
  classical
  exact Cslib.Algorithms.Lean.lowerBound
    (fun k ↦ decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P k)) 1 (Fintype.card V + 1)

theorem gonzalezIndex_eq_lowerBound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (ρ : ℝ) (p : ℕ → Bool)
    (hp : ∀ m, 1 ≤ m → m < Fintype.card V + 1 →
      (p m = true ↔ (ρ : WithTop ℝ) ≤ gonzalezRadius P m)) :
    gonzalezIndex P ρ = Cslib.Algorithms.Lean.lowerBound p 1 (Fintype.card V + 1) := by
  classical
  unfold gonzalezIndex
  exact lowerBound_congr _ _ 1 (Fintype.card V + 1) fun m hm1 hmn ↦
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hp m hm1 hmn).symm)

theorem gonzalezIndex_spec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (hconn : P.graph.Connected)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let k := gonzalezIndex P ρ
    1 ≤ k ∧ k ≤ Fintype.card V ∧
    gonzalezRadius P k < (ρ : WithTop ℝ) ∧
    (1 < k → (ρ : WithTop ℝ) ≤ gonzalezRadius P (k - 1)) := by
  classical
  have hnpos : 1 ≤ Fintype.card V := Fintype.card_pos
  set pred : ℕ → Bool := fun k ↦ decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P k)
  have hmono : ∀ m m', 1 ≤ m → m ≤ m' → m' < Fintype.card V + 1 →
      pred m' = true → pred m = true := by
    intro m m' _ hmm' _ hm'
    simp only [pred, decide_eq_true_eq] at hm' ⊢
    exact le_trans hm' (gonzalezRadius_anti P hmm')
  have hs := Cslib.Algorithms.Lean.lowerBound_spec pred hmono
  have hidx_eq : gonzalezIndex P ρ = Cslib.Algorithms.Lean.lowerBound pred 1 (Fintype.card V + 1) :=
    rfl
  have hfalse_n : pred (Fintype.card V) = false := by
    simp only [pred, decide_eq_false_iff_not, not_le]
    exact lt_of_le_of_lt (gonzalezRadius_full_le_zero P hconn) (WithTop.coe_lt_coe.mpr hρ)
  have hk_le_n : gonzalezIndex P ρ ≤ Fintype.card V := by
    by_contra hgt
    have hlt : Fintype.card V < Cslib.Algorithms.Lean.lowerBound pred 1 (Fintype.card V + 1) := by
      omega
    have ht := hs.2.2.1 (Fintype.card V) hnpos hlt
    rw [hfalse_n] at ht; exact Bool.false_ne_true ht
  have hk_lt_rad : gonzalezRadius P (gonzalezIndex P ρ) < (ρ : WithTop ℝ) := by
    have hf := hs.2.2.2 (gonzalezIndex P ρ) (hidx_eq ▸ le_rfl) (by omega)
    simp only [pred, decide_eq_false_iff_not, not_le] at hf
    exact hf
  refine ⟨hidx_eq.symm ▸ hs.1, hk_le_n, hk_lt_rad, fun hk1 ↦ ?_⟩
  have ht := hs.2.2.1 (gonzalezIndex P ρ - 1) (by omega) (by omega)
  simpa only [pred, decide_eq_true_eq] using ht

/-- Canonical candidate vertex set `T(S) = C_1` if `k* = 1`, else `C_{k*} ∩ S.scale 2`. -/
noncomputable def gonzalezCandidateSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (eps : ℝ) (S : Square2D) : Finset V := by
  classical
  let k := gonzalezIndex P (eps * S.halfSide)
  exact if k ≤ 1 then gonzalezCenters P 1
    else (gonzalezCenters P k).filter fun v ↦ P.pos v ∈ (S.scale 2).toSet

theorem gonzalezCandidateSet_of_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (eps : ℝ) (S : Square2D)
    (h : gonzalezIndex P (eps * S.halfSide) ≤ 1) :
    gonzalezCandidateSet P eps S = gonzalezCenters P 1 := by
  unfold gonzalezCandidateSet
  simp only [h, ↓reduceIte]

theorem mem_gonzalezCandidateSet_of_one_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) (eps : ℝ) (S : Square2D)
    (h : 1 < gonzalezIndex P (eps * S.halfSide)) (v : V) :
    v ∈ gonzalezCandidateSet P eps S ↔
      v ∈ gonzalezCenters P (gonzalezIndex P (eps * S.halfSide)) ∧
        P.pos v ∈ (S.scale 2).toSet := by
  unfold gonzalezCandidateSet
  have hnot : ¬ gonzalezIndex P (eps * S.halfSide) ≤ 1 := by omega
  simp only [hnot, ↓reduceIte, Finset.mem_filter]

theorem gonzalezCandidateSet_spec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) {t : ℝ} (hspan : P.IsSpanner t) (ht : 1 ≤ t)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1)
    (S : Square2D) (hr : 0 < S.halfSide) :
    let T := gonzalezCandidateSet P eps S
    (T.card : ℝ) ≤ 82 * (t / eps) ^ 2 ∧
    ∀ v : V, P.pos v ∈ S.toSet → ∃ z ∈ T, P.vertexDist v z ≤ eps * S.halfSide := by
  classical
  have hconn : P.graph.Connected := hspan.connected
  set ρ := eps * S.halfSide
  have hρ : 0 < ρ := by positivity
  have ⟨hk1, hkn, hkrad, hkprev⟩ := gonzalezIndex_spec P hconn hρ
  set k := gonzalezIndex P ρ
  have hte_ge1 : (1 : ℝ) ≤ t / eps := by rw [le_div_iff₀ h0]; linarith
  have hte2_ge1 : (1 : ℝ) ≤ (t / eps) ^ 2 := by nlinarith
  by_cases hle1 : k ≤ 1
  · have hTeq : gonzalezCandidateSet P eps S = gonzalezCenters P 1 := by
      unfold gonzalezCandidateSet
      change (if k ≤ 1 then _ else _) = _
      simp [hle1]
    rw [hTeq]
    have hk_eq1 : k = 1 := by omega
    rw [hk_eq1] at hkrad
    constructor
    · have hc : (gonzalezCenters P 1).card = 1 := gonzalezCenters_card P hconn Fintype.card_pos
      rw [hc]; push_cast; linarith
    · intro v _
      unfold gonzalezRadius at hkrad
      exact Cslib.Algorithms.Lean.KCenter.radius_le_coe_iff.mp hkrad.le v
  · have hTeq : gonzalezCandidateSet P eps S =
        (gonzalezCenters P k).filter fun v ↦ P.pos v ∈ (S.scale 2).toSet := by
      unfold gonzalezCandidateSet
      change (if k ≤ 1 then _ else _) = _
      simp only [hle1, ↓reduceIte]
      rfl
    rw [hTeq]
    have hprev := hkprev (by omega)
    set i := k - 1
    have hki : k = i + 1 := by omega
    constructor
    · let A := (gonzalezCenters P i).filter fun v ↦ P.pos v ∈ (S.scale 2).toSet
      have hA_card : (A.card : ℝ) ≤ 81 * (t / eps) ^ 2 := by
        refine card_packed_in_scaled_square ht h0 h1 P S hr A
          (fun v hv ↦ (Finset.mem_filter.mp hv).2) (fun a ha b hb hne ↦ ?_)
        have hsep_g := gonzalezCenters_pairwise_ge P hprev
          (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne
        have hsp := GeometricGraph.IsSpanner.vertexDist_le P hspan a b
        have ht_pos : 0 < t := by linarith
        have hmul : eps * S.halfSide ≤ t * dist (P.pos a) (P.pos b) := le_trans hsep_g hsp
        have hdiv := (div_le_iff₀ ht_pos).mpr (by linarith : eps * S.halfSide ≤
          dist (P.pos a) (P.pos b) * t)
        simpa [div_mul_eq_mul_div] using hdiv
      have hdiff_le : ((gonzalezCenters P k).filter (fun v ↦ P.pos v ∈ (S.scale 2).toSet)).card ≤
          A.card + 1 := by
        have hsub : (gonzalezCenters P k).filter (fun v ↦ P.pos v ∈ (S.scale 2).toSet) ⊆
            A ∪ (gonzalezCenters P (i + 1) \ gonzalezCenters P i) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvk, hvS⟩
          rw [hki] at hvk
          by_cases hvi : v ∈ gonzalezCenters P i
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvi, hvS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvk, hvi⟩)
        calc ((gonzalezCenters P k).filter (fun v ↦ P.pos v ∈ (S.scale 2).toSet)).card
            ≤ (A ∪ (gonzalezCenters P (i + 1) \ gonzalezCenters P i)).card :=
              Finset.card_le_card hsub
          _ ≤ A.card + (gonzalezCenters P (i + 1) \ gonzalezCenters P i).card :=
              Finset.card_union_le _ _
          _ ≤ A.card + 1 := Nat.add_le_add_left (gonzalezCenters_card_succ_le P i) _
      have hdiff_R : (((gonzalezCenters P k).filter
          (fun v ↦ P.pos v ∈ (S.scale 2).toSet)).card : ℝ) ≤ (A.card : ℝ) + 1 := by
        exact_mod_cast hdiff_le
      linarith
    · intro v hvS
      unfold gonzalezRadius at hkrad
      obtain ⟨z, hzC, hdz⟩ := Cslib.Algorithms.Lean.KCenter.radius_le_coe_iff.mp hkrad.le v
      refine ⟨z, Finset.mem_filter.mpr ⟨hzC, ?_⟩, hdz⟩
      have hdist_vz : dist (P.pos v) (P.pos z) ≤ S.halfSide := by
        have h1' := P.dist_le_vertexDist (hconn v z)
        have h2' : eps * S.halfSide ≤ S.halfSide := by nlinarith
        linarith
      have hv_in := (Square2D.mem_toSet_iff S).mp hvS
      rw [Square2D.mem_toSet_iff]
      simp only [Square2D.scale_center, Square2D.scale_halfSide]
      constructor
      · have h0' := abs_sub_le_dist_point2 (P.pos z) (P.pos v) 0
        rw [dist_comm] at h0'
        have htri : |P.pos z 0 - S.center 0| ≤
            |P.pos z 0 - P.pos v 0| + |P.pos v 0 - S.center 0| := abs_sub_le _ _ _
        linarith
      · have h1' := abs_sub_le_dist_point2 (P.pos z) (P.pos v) 1
        rw [dist_comm] at h1'
        have htri : |P.pos z 1 - S.center 1| ≤
            |P.pos z 1 - P.pos v 1| + |P.pos v 1 - S.center 1| := abs_sub_le _ _ _
        linarith

/-- **Lemma 13 (`lem:clustered`, `main.tex:777-813`)**:
For any `t`-spanner `P = (V, E)` (`1 ≤ t`, `Finite V`, `Nonempty V`), `0 < ε ≤ 1`, and query
square `S` of side length `2r` (`r > 0`), there exists a vertex subset `T ⊆ V` of cardinality
`≤ 82 * (t / ε)²` such that every vertex `v ∈ V ∩ S` lies within graph distance `ε r` of some
`z ∈ T`. -/
theorem lemma_clustered {V : Type*} [Finite V] [Nonempty V] (P : GeometricGraph V)
    {t : ℝ} (hspan : P.IsSpanner t) (ht : 1 ≤ t)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1)
    (S : Square2D) (hr : 0 < S.halfSide) :
    ∃ T : Finset V,
      (T.card : ℝ) ≤ 82 * (t / eps) ^ 2 ∧
      ∀ v : V, P.pos v ∈ S.toSet → ∃ z ∈ T, P.vertexDist v z ≤ eps * S.halfSide := by
  classical
  let _ := Fintype.ofFinite V
  exact ⟨gonzalezCandidateSet P eps S, gonzalezCandidateSet_spec P hspan ht h0 h1 S hr⟩

end GonzalezAPI

end Papers.arxiv_2407_19304
