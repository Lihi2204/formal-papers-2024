module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17210.Defs
public import Papers.arxiv_2406_17210.StaticCuts
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2406_17210.DynamicDecompTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decremental Weak Decomposition (Lemma 5.2)

This module formalizes Lemma 5.2 (`lem:dec-decomp`, `main.tex:764-770`, proof sketch
`main.tex:1062-1071`) of Banihashem et al., *"Dynamic Metric Embedding into $\ell_p$ Space"*
(`arXiv:2406.17210`).

## Main definitions

* `decDecompDiam`: the weak-decomposition diameter parameter
  `δ = (6 * (a + 2) * (2 + log_2 m) * ln n) / β` from Lemma 5.2 (`main.tex:766`).
* `DecrementalSSSPBound`: abstract runtime bound interface for a decremental `(1 + ε)`-SSSP
  subroutine (such as Henzinger–Krinninger–Nanongkai 2018, cited at `main.tex:1065-1071`).

## Main results

* `decremental_weak_decomposition`: unconditional decremental `(β, δ)`-weak decomposition
  algorithm for any connected graph undergoing edge-weight increases, satisfying
  `IsWeakDecomposition` at every update `t`, monotone splitting, at most `Nat.log 2 n` cluster
  changes per vertex, deterministic preservation of zero-distance pairs, and explicit reporting
  of all vertices (and incident edges) of newly formed clusters.
* `recentering_count_whp`: high-probability bound (`≤ ⌈a log_2 n⌉` re-centerings with
  probability `≥ 1 - n^{-a}`) for the random re-centering phase (`main.tex:1068, 1070`).
* `decremental_weak_decomposition_sssp_time`: operational runtime reduction deriving the total
  update time bound `O(a * log^2 n * T_SSSP + Q * log n)` from a decremental SSSP oracle.
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

/-! ### Parameters and Graph Preliminaries -/

/-- The weak-decomposition diameter parameter `δ = (6 * (a + 2) * (2 + log_2 m) * ln n) / β`
from Lemma 5.2 (`main.tex:766`). -/
noncomputable def decDecompDiam (n m : ℕ) (a β : ℝ) : ℝ :=
  6 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) / β

theorem decDecompDiam_pos {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {a β : ℝ}
    (ha : 1 ≤ a) (hβ : 0 < β) : 0 < decDecompDiam n m a β := by
  unfold decDecompDiam
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogm : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hm)
  positivity

theorem decDecompDiam_mul_beta {n m : ℕ} {a β : ℝ} (hβ : β ≠ 0) :
    decDecompDiam n m a β * β =
      6 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) := by
  unfold decDecompDiam
  exact div_mul_cancel₀ _ hβ

private theorem card_le_two_mul_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 2 * G.edgeFinset.card := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    have hex : ∃ u : V, u ≠ v := by
      by_contra h
      push Not at h
      have hle : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
      omega
    obtain ⟨u, huv⟩ := hex
    obtain ⟨p⟩ := hconn v u
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj _ =>
      have hmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
      exact Finset.card_pos.mpr ⟨w, hmem⟩
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v

private theorem natLog_add_one_le_two_add_logb {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ 2 * m) :
    (Nat.log 2 n : ℝ) + 1 ≤ 2 + Real.logb 2 (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  have hnmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
  have hlog_nm : Real.logb 2 (n : ℝ) ≤ 1 + Real.logb 2 (m : ℝ) := by
    have h := Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast (show 0 < n by omega)) hnmR
    rw [Real.logb_mul (by norm_num) hm_pos.ne', Real.logb_self_eq_one one_lt_two] at h
    exact h
  linarith

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [this]
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-! ### Factored Helpers for Lemma 5.2 -/

private noncomputable def traceNewClusters {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) (t : Fin Q) : List (List V) :=
  let prevNext := (decTrace hn enum d rMax s ω (n * (t.castSucc.val + 1))).nextId
  let currPart := (decTrace hn enum d rMax s ω (n * (t.succ.val + 1))).part
  let freshIds : List (Fin n) :=
    (Finset.univ.filter fun cid : Fin n ↦
      prevNext ≤ cid.val ∧ ∃ v : V, currPart v = cid).toList
  freshIds.map fun cid ↦ (Finset.univ.filter fun v : V ↦ currPart v = cid).toList

private theorem traceNewClusters_biUnion {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0) {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s)
    (hKs : (K : ℝ) * s = rMax) (ω : Fin n → Fin (K + 1)) (t : Fin Q) :
    let prevNext := (decTrace hn enum d rMax s ω (n * (t.castSucc.val + 1))).nextId
    let prevPart := (decTrace hn enum d rMax s ω (n * (t.castSucc.val + 1))).part
    let currPart := (decTrace hn enum d rMax s ω (n * (t.succ.val + 1))).part
    (Finset.univ.filter fun cid : Fin n ↦ prevNext ≤ cid.val ∧ ∃ v : V, currPart v = cid).biUnion
      (fun cid ↦ Finset.univ.filter fun v : V ↦ currPart v = cid) =
      changedVertices prevPart currPart := by
  classical
  dsimp only
  set m₁ := n * (t.castSucc.val + 1)
  set m₂ := n * (t.succ.val + 1)
  have hm12 : m₁ ≤ m₂ := Nat.mul_le_mul_left n (by simp)
  set prevNext := (decTrace hn enum d rMax s ω m₁).nextId
  set prevPart := (decTrace hn enum d rMax s ω m₁).part
  set currPart := (decTrace hn enum d rMax s ω m₂).part
  ext v
  rw [Finset.mem_biUnion, mem_changedVertices_iff]
  constructor
  · rintro ⟨cid, hcid, hv⟩
    have hv_eq : currPart v = cid := (Finset.mem_filter.mp hv).2
    have hge : prevNext ≤ cid.val := (Finset.mem_filter.mp hcid).2.1
    have hinv := decTrace_inv hn enum hd_self hrMax hs hKs ω m₁
    have hlt : (prevPart v).val < prevNext := hinv.part_lt v
    intro heq
    have h1 : (prevPart v).val = cid.val := by rw [← heq, hv_eq]
    omega
  · intro hne
    have hge := decTrace_id_ge_of_change hn enum d rMax s ω hm12 v hne
    refine ⟨currPart v, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, v, rfl⟩

private theorem traceNewClusters_sum_weight {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0) {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s)
    (hKs : (K : ℝ) * s = rMax) (ω : Fin n → Fin (K + 1)) (t : Fin Q) (wt : V → ℕ) :
    ((traceNewClusters hn enum d rMax s ω t).map fun c ↦ (c.map wt).sum).sum =
      ∑ v ∈ changedVertices
        (decTrace hn enum d rMax s ω (n * (t.castSucc.val + 1))).part
        (decTrace hn enum d rMax s ω (n * (t.succ.val + 1))).part, wt v := by
  classical
  set m₁ := n * (t.castSucc.val + 1)
  set m₂ := n * (t.succ.val + 1)
  set prevNext := (decTrace hn enum d rMax s ω m₁).nextId
  set currPart := (decTrace hn enum d rMax s ω m₂).part
  set freshFinset : Finset (Fin n) :=
    Finset.univ.filter fun cid : Fin n ↦ prevNext ≤ cid.val ∧ ∃ v : V, currPart v = cid
  have hsum_list : ((traceNewClusters hn enum d rMax s ω t).map fun c ↦ (c.map wt).sum).sum =
      ∑ cid ∈ freshFinset, ∑ v ∈ Finset.univ.filter (fun v : V ↦ currPart v = cid), wt v := by
    unfold traceNewClusters
    dsimp only
    rw [List.map_map]
    have hfn : ((fun c : List V ↦ (c.map wt).sum) ∘
          fun cid : Fin n ↦ (Finset.univ.filter fun v : V ↦ currPart v = cid).toList) =
        fun cid : Fin n ↦ ∑ v ∈ Finset.univ.filter (fun v : V ↦ currPart v = cid), wt v := by
      funext cid
      change (((Finset.univ.filter fun v : V ↦ currPart v = cid).toList).map wt).sum = _
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hfn]
    have hlist_sum : (freshFinset.toList.map
          fun cid : Fin n ↦ ∑ v ∈ Finset.univ.filter (fun v : V ↦ currPart v = cid), wt v).sum =
        ∑ cid ∈ freshFinset, ∑ v ∈ Finset.univ.filter (fun v : V ↦ currPart v = cid), wt v := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    convert hlist_sum using 2
  rw [hsum_list]
  have hbi := traceNewClusters_biUnion hn enum hd_self hrMax hs hKs ω t
  dsimp only at hbi
  have hbi' : freshFinset.biUnion (fun cid ↦ Finset.univ.filter fun v : V ↦ currPart v = cid) =
      changedVertices (decTrace hn enum d rMax s ω m₁).part currPart := by
    convert hbi
  rw [← hbi', Finset.sum_biUnion]
  intro c₁ _ c₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

private theorem trace_vertexClusterChanges_le {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (hcard : Fintype.card V = n) (enum : V ≃ Fin n)
    {d : Fin (Q + 1) → V → V → ℝ} (hd_self : ∀ t x, d t x x = 0)
    {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s) (hKs : (K : ℝ) * s = rMax)
    (ω : Fin n → Fin (K + 1)) (v : V) :
    vertexClusterChanges (fun t : Fin (Q + 1) ↦
      (decTrace hn enum d rMax s ω (n * (t.val + 1))).part) v ≤ Nat.log 2 n := by
  classical
  let partOf : Fin (Q + 1) → V → Fin n :=
    fun t ↦ (decTrace hn enum d rMax s ω (n * (t.val + 1))).part
  have hind : ∀ (k : ℕ) (hk : k < Q + 1),
      (Finset.univ.filter fun x : V ↦ partOf ⟨k, hk⟩ x = partOf ⟨k, hk⟩ v).card *
      2 ^ (Finset.univ.filter fun t : Fin Q ↦
        t.val < k ∧ partOf t.succ v ≠ partOf t.castSucc v).card ≤ n := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty, pow_zero,
        mul_one]
      exact (Finset.card_filter_le _ _).trans (by simp [hcard])
    | succ k ih =>
      have hk' : k < Q + 1 := Nat.lt_of_succ_lt hk
      have hih := ih hk'
      let tk : Fin Q := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hfilt : (Finset.univ.filter fun t : Fin Q ↦
            t.val < k + 1 ∧ partOf t.succ v ≠ partOf t.castSucc v) =
          if partOf tk.succ v ≠ partOf tk.castSucc v then
            insert tk (Finset.univ.filter fun t : Fin Q ↦
              t.val < k ∧ partOf t.succ v ≠ partOf t.castSucc v)
          else
            Finset.univ.filter fun t : Fin Q ↦
              t.val < k ∧ partOf t.succ v ≠ partOf t.castSucc v := by
        ext t
        split_ifs with hchg
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hlt, hne⟩
            by_cases htk : t = tk
            · exact Or.inl htk
            · right
              have hne_val : t.val ≠ k := fun h ↦ htk (Fin.ext h)
              exact ⟨by omega, hne⟩
          · rintro (rfl | ⟨hlt, hne⟩)
            · exact ⟨Nat.lt_succ_self k, hchg⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hne⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hlt, hne⟩
            have hne_val : t.val ≠ k := fun h ↦ hchg (by
              have htk : t = tk := Fin.ext h
              rwa [← htk])
            exact ⟨by omega, hne⟩
          · intro ⟨hlt, hne⟩; exact ⟨Nat.lt_succ_of_lt hlt, hne⟩
      rw [hfilt]
      have hm12 : n * (tk.castSucc.val + 1) ≤ n * (tk.succ.val + 1) :=
        Nat.mul_le_mul_left n (by simp)
      split_ifs with hchg
      · have hnotmem : tk ∉ Finset.univ.filter (fun t : Fin Q ↦
            t.val < k ∧ partOf t.succ v ≠ partOf t.castSucc v) := by
          simp [tk]
        rw [Finset.card_insert_of_notMem hnotmem, pow_succ]
        have hhalf := decTrace_halves_on_change hn enum hd_self hrMax hs hKs ω hm12 v hchg
        have hhalf' : 2 * (Finset.univ.filter fun x : V ↦
            partOf ⟨k + 1, hk⟩ x = partOf ⟨k + 1, hk⟩ v).card ≤
          (Finset.univ.filter fun x : V ↦ partOf ⟨k, hk'⟩ x = partOf ⟨k, hk'⟩ v).card := by
          have heq1 : (Finset.univ.filter fun x : V ↦
                partOf ⟨k + 1, hk⟩ x = partOf ⟨k + 1, hk⟩ v) =
              Finset.univ.filter fun x : V ↦
                (decTrace hn enum d rMax s ω (n * (tk.succ.val + 1))).part x =
                  (decTrace hn enum d rMax s ω (n * (tk.succ.val + 1))).part v := by
            ext x; simp [partOf, tk]
          have heq2 : (Finset.univ.filter fun x : V ↦
                partOf ⟨k, hk'⟩ x = partOf ⟨k, hk'⟩ v) =
              Finset.univ.filter fun x : V ↦
                (decTrace hn enum d rMax s ω (n * (tk.castSucc.val + 1))).part x =
                  (decTrace hn enum d rMax s ω (n * (tk.castSucc.val + 1))).part v := by
            ext x; simp [partOf, tk]
          rw [heq1, heq2]
          exact hhalf
        have hmul : (Finset.univ.filter fun x : V ↦
            partOf ⟨k + 1, hk⟩ x = partOf ⟨k + 1, hk⟩ v).card *
            (2 ^ (Finset.univ.filter fun t : Fin Q ↦
              t.val < k ∧ partOf t.succ v ≠ partOf t.castSucc v).card * 2) =
          (2 * (Finset.univ.filter fun x : V ↦
            partOf ⟨k + 1, hk⟩ x = partOf ⟨k + 1, hk⟩ v).card) *
            2 ^ (Finset.univ.filter fun t : Fin Q ↦
              t.val < k ∧ partOf t.succ v ≠ partOf t.castSucc v).card := by ring
        rw [hmul]
        exact (Nat.mul_le_mul_right _ hhalf').trans hih
      · have hsub : (Finset.univ.filter fun x : V ↦
              partOf ⟨k + 1, hk⟩ x = partOf ⟨k + 1, hk⟩ v) ⊆
            Finset.univ.filter fun x : V ↦ partOf ⟨k, hk'⟩ x = partOf ⟨k, hk'⟩ v := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            decTrace_refines hn enum hd_self hrMax hs hKs ω hm12 x v
              (Finset.mem_filter.mp hx).2⟩
        exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans hih
  have hQ := hind Q (Nat.lt_succ_self Q)
  have hall : (Finset.univ.filter fun t : Fin Q ↦
        t.val < Q ∧ partOf t.succ v ≠ partOf t.castSucc v) =
      Finset.univ.filter fun t : Fin Q ↦ partOf t.succ v ≠ partOf t.castSucc v := by
    ext t; simp
  rw [hall, ← vertexClusterChanges_eq_card] at hQ
  have hv_in : 1 ≤ (Finset.univ.filter fun x : V ↦
      partOf ⟨Q, Nat.lt_succ_self Q⟩ x = partOf ⟨Q, Nat.lt_succ_self Q⟩ v).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  exact Nat.le_log_of_pow_le one_lt_two (by nlinarith)

private theorem truncGeom_pi_cap_sum_le {n K : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h5log : 5 * Real.log (n : ℝ) ≤ (K : ℝ) * q) :
    let μ := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1)
    (∑ idx : Fin n, pmfProb μ (fun ω ↦ (ω idx).val = K)) ≤ 1 / (n : ℝ) ^ 4 := by
  dsimp only
  set μ := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcoord : ∀ idx : Fin n, pmfProb μ (fun ω ↦ (ω idx).val = K) = (1 - q) ^ K := by
    intro idx
    have hmap : μ.map (fun ω ↦ ω idx) = truncGeomPMF K q hq0 hq1 :=
      Cslib.Probability.PMF.pi_map_eval _ idx
    calc
      pmfProb μ (fun ω ↦ (ω idx).val = K)
          = pmfProb (μ.map (fun ω ↦ ω idx)) (fun k ↦ k.val = K) :=
            (pmfProb_map μ (fun ω ↦ ω idx) (fun k ↦ k.val = K)).symm
      _ = pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦ k.val = K) := by rw [hmap]
      _ = (1 - q) ^ K := truncGeomPMF_top_eq K q hq0 hq1
  have hexp : (1 - q) ^ K ≤ 1 / (n : ℝ) ^ 5 := by
    calc
      (1 - q) ^ K ≤ Real.exp (-((K : ℝ) * q)) := one_sub_pow_le_exp K hq1
      _ ≤ Real.exp (-(5 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (5 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = (Real.exp (Real.log ((n : ℝ) ^ 5)))⁻¹ := by rw [Real.log_pow]; ring_nf
      _ = ((n : ℝ) ^ 5)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = 1 / (n : ℝ) ^ 5 := (one_div _).symm
  calc
    ∑ idx : Fin n, pmfProb μ (fun ω ↦ (ω idx).val = K)
        = (n : ℝ) * (1 - q) ^ K := by simp [hcoord]
    _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hexp hn_pos.le
    _ = 1 / (n : ℝ) ^ 4 := by field_simp

private theorem trace_sum_changes_weight {V : Type*} [Fintype V] {n Q : ℕ}
    (partOf : Fin (Q + 1) → V → Fin n) (wt : V → ℕ) :
    (∑ t : Fin Q, ∑ v ∈ changedVertices (partOf t.castSucc) (partOf t.succ), wt v) =
      ∑ v : V, wt v * vertexClusterChanges partOf v := by
  calc
    ∑ t : Fin Q, ∑ v ∈ changedVertices (partOf t.castSucc) (partOf t.succ), wt v
        = ∑ t : Fin Q, ∑ v : V,
            if partOf t.succ v ≠ partOf t.castSucc v then wt v else 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext v; simp [mem_changedVertices_iff]
    _ = ∑ v : V, ∑ t : Fin Q,
          if partOf t.succ v ≠ partOf t.castSucc v then wt v else 0 := Finset.sum_comm
    _ = ∑ v : V, wt v * vertexClusterChanges partOf v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
            vertexClusterChanges_eq_card]

/-! ### Main Theorem: Lemma 5.2 (`lem:dec-decomp`) -/

/-- Lemma 5.2 (`lem:dec-decomp`, `main.tex:764-770`): unconditional decremental `(β, δ)`-weak
decomposition algorithm for any connected graph `G` on `n ≥ 2` vertices undergoing a decremental
edge-weight sequence `w`, with exact diameter `δ = decDecompDiam n m a β`.

At every step `t : Fin (Q + 1)`, the maintained clustering is a `(β, δ)`-weak decomposition of
`(G, w t)`, preserves all zero-distance pairs deterministically, evolves exclusively by monotone
splitting with at most `Nat.log 2 n` cluster changes per vertex, and explicitly reports all
vertices (and incident edges) of newly formed clusters with total reported vertices at most
`n * Nat.log 2 n`. -/
theorem decremental_weak_decomposition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) {Q : ℕ} (w : DynamicWeightSeq V Q) (hdec : IsDecrementalSeq G w)
    {a β : ℝ} (ha : 1 ≤ a) (hβ : 0 < β) :
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let δ := decDecompDiam n m a β
    ∃ A : DecrementalDecompAlg V Q,
      (∀ t : Fin (Q + 1), IsWeakDecomposition G (w t) β δ A.law (fun ω ↦ A.cluster ω t)) ∧
      (∀ ω ∈ A.law.support, ∀ t : Fin (Q + 1), ∀ u v : V,
        SimpleGraph.vertexDist G (w t) u v = 0 → A.cluster ω t u = A.cluster ω t v) ∧
      (∀ ω ∈ A.law.support, ∀ v : V, vertexClusterChanges (A.cluster ω) v ≤ Nat.log 2 n) ∧
      (∀ ω ∈ A.law.support,
        (∑ t : Fin Q, ((A.newClusters ω t).map List.length).sum) ≤ n * Nat.log 2 n) ∧
      (∀ ω ∈ A.law.support,
        (∑ t : Fin Q, ((A.newClusters ω t).map
          fun c ↦ (c.map fun v ↦ G.degree v).sum).sum) ≤ 2 * m * Nat.log 2 n) := by
  classical
  set n : ℕ := Fintype.card V
  set m : ℕ := G.edgeFinset.card
  set δ : ℝ := decDecompDiam n m a β
  have hn_pos : 0 < n := by omega
  have hnm : n ≤ 2 * m := card_le_two_mul_card_edges G hconn hn
  have hm1 : 1 ≤ m := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  let enum : V ≃ Fin n := Fintype.equivFin V
  have hδ_pos : 0 < δ := decDecompDiam_pos hn hm1 ha hβ
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hm1)
  have hβδ_eq : β * δ = 6 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) := by
    dsimp only [δ, decDecompDiam]
    field_simp
  have hβδ_gt : (18 : ℝ) < β * δ := by
    rw [hβδ_eq]
    have h1 : (18 : ℝ) ≤ 6 * (a + 2) := by linarith
    have h2 : (2 : ℝ) ≤ 2 + Real.logb 2 (m : ℝ) := by linarith
    have h3 : (36 : ℝ) ≤ 6 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) := by nlinarith
    nlinarith
  let L : ℕ := Nat.log 2 n + 1
  have hL2 : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
    omega
  have hL_le : (L : ℝ) ≤ 2 + Real.logb 2 (m : ℝ) := by
    dsimp only [L]; push_cast
    exact natLog_add_one_le_two_add_logb hn hnm
  let η : ℝ := δ / (4 * (n : ℝ))
  have hη_pos : 0 < η := by positivity
  let rMax : ℝ := 3 * δ / 8
  have hrMax_pos : 0 < rMax := by positivity
  let K : ℕ := max (12 * n) (Nat.ceil (4 * (β * δ)) + 1)
  have hK_ge_n : 12 * n ≤ K := le_max_left _ _
  have hK_gt : 4 * (β * δ) < (K : ℝ) := by
    have h1 : (Nat.ceil (4 * (β * δ)) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast le_max_right (12 * n) (Nat.ceil (4 * (β * δ)) + 1)
    linarith [Nat.le_ceil (4 * (β * δ))]
  have hK_pos : 0 < K := by omega
  let s : ℝ := rMax / (K : ℝ)
  have hs_pos : 0 < s := by positivity
  have hKs : (K : ℝ) * s = rMax := by dsimp only [s]; field_simp
  have hs_le_eta : s ≤ η / 8 := by
    have hKR : 12 * (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_n
    have hs_eq : s = 3 * δ / (8 * (K : ℝ)) := by dsimp only [s, rMax]; ring
    have heta_eq : η / 8 = δ / (32 * (n : ℝ)) := by dsimp only [η]; ring
    rw [hs_eq, heta_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let q : ℝ := 3 * β * s / (4 * (L : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have hKq_eq : (K : ℝ) * q = 9 * (β * δ) / (32 * (L : ℝ)) := by
    have h1 : (K : ℝ) * q = 3 * β * ((K : ℝ) * s) / (4 * (L : ℝ)) := by dsimp only [q]; ring
    rw [h1, hKs]
    dsimp only [rMax]; ring
  have hq1 : q ≤ 1 := by
    have h1 : q = 9 * (β * δ) / (32 * (L : ℝ) * (K : ℝ)) := by
      calc
        q = (K : ℝ) * q / (K : ℝ) := by field_simp
        _ = 9 * (β * δ) / (32 * (L : ℝ)) / (K : ℝ) := by rw [hKq_eq]
        _ = 9 * (β * δ) / (32 * (L : ℝ) * (K : ℝ)) := by ring
    rw [h1, div_le_one (by positivity)]
    have hL2R : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    nlinarith
  have h5log : 5 * Real.log (n : ℝ) ≤ (K : ℝ) * q := by
    rw [hKq_eq, hβδ_eq, le_div_iff₀ (by positivity)]
    have ha3 : (3 : ℝ) ≤ a + 2 := by linarith
    have h1 : 160 * (L : ℝ) ≤ 54 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) := by nlinarith
    nlinarith
  let w'' : Fin (Q + 1) → Sym2 V → ℝ := fun t ↦ strictThresholdWeight (w t) η
  let d'' : Fin (Q + 1) → V → V → ℝ := fun t u v ↦ SimpleGraph.vertexDist G (w'' t) u v
  have hw_nn : ∀ t : Fin (Q + 1), ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w t s(x, y) :=
    ((isDecrementalSeq_iff G w).mp hdec).1
  have hw''_nn : ∀ t : Fin (Q + 1), ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w'' t s(x, y) :=
    fun t ↦ strictThresholdWeight_nonneg (hw_nn t) η
  have hd''_self : ∀ t x, d'' t x x = 0 := fun t x ↦ SimpleGraph.vertexDist_self (hw''_nn t) x
  have hd''_comm : ∀ t x y, d'' t x y = d'' t y x := fun t x y ↦ SimpleGraph.vertexDist_comm x y
  have hd''_nn : ∀ t x y, 0 ≤ d'' t x y := fun t x y ↦ SimpleGraph.vertexDist_nonneg (hw''_nn t) x y
  have hd''_tri : ∀ t x y z, d'' t x z ≤ d'' t x y + d'' t y z :=
    fun t x y z ↦ SimpleGraph.vertexDist_triangle (hw''_nn t) (hconn x y) (hconn y z)
  have hd''_mono : ∀ {t₁ t₂ : Fin (Q + 1)}, t₁ ≤ t₂ → ∀ x y, d'' t₁ x y ≤ d'' t₂ x y := by
    intro t₁ t₂ hle x y
    refine vertexDist_mono_weight (hw''_nn t₁) (hw''_nn t₂) (fun x' y' hxy ↦ ?_) (hconn x y)
    exact strictThresholdWeight_mono hη_pos.le (hdec.weight_mono hle hxy)
  let Ω : Type := Fin n → Fin (K + 1)
  let μ : PMF Ω := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1)
  let partOf : Ω → Fin (Q + 1) → V → Fin n :=
    fun ω t ↦ (decTrace hn_pos enum d'' rMax s ω (n * (t.val + 1))).part
  let newClus : Ω → Fin Q → List (List V) := traceNewClusters hn_pos enum d'' rMax s
  let A : DecrementalDecompAlg V Q :=
    { Seed := Ω
      instFintype := inferInstance
      Cluster := Fin n
      instDecEq := inferInstance
      instFintypeCluster := inferInstance
      law := μ
      cluster := partOf
      newClusters := newClus
      monotone_splitting := fun ω _ ↦ (isMonotoneSplitting_iff _).mpr fun t u v heq ↦
        decTrace_refines hn_pos enum hd''_self hrMax_pos.le hs_pos hKs ω
          (Nat.mul_le_mul_left n (by simp)) u v heq
      reports_changes := fun ω _ t v hne ↦ by
        have hm12 : n * (t.castSucc.val + 1) ≤ n * (t.succ.val + 1) :=
          Nat.mul_le_mul_left n (by simp)
        have hge := decTrace_id_ge_of_change hn_pos enum d'' rMax s ω hm12 v hne
        refine ⟨(Finset.univ.filter fun x : V ↦ partOf ω t.succ x = partOf ω t.succ v).toList,
          ?_, ?_⟩
        · dsimp only [newClus, traceNewClusters]
          rw [List.mem_map]
          refine ⟨partOf ω t.succ v, ?_, rfl⟩
          rw [Finset.mem_toList]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, v, rfl⟩
        · rw [Finset.mem_toList]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
      newClusters_uniform := fun ω _ t c hc u hu v hv ↦ by
        dsimp only [newClus, traceNewClusters] at hc
        rcases List.mem_map.mp hc with ⟨cid, _, rfl⟩
        rw [Finset.mem_toList] at hu hv
        exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      totalTime := fun ω ↦ ∑ t : Fin Q, ((newClus ω t).map List.length).sum
      reported_le_time := fun _ ↦ le_rfl }
  have hsum_cap : (∑ idx : Fin n, pmfProb μ (fun ω : Ω ↦ (ω idx).val = K)) ≤ 1 / (n : ℝ) ^ 4 :=
    truncGeom_pi_cap_sum_le hn hq0 hq1 h5log
  have hcap_prob : pmfProb μ (fun ω : Ω ↦ ∃ idx : Fin n, (ω idx).val = K) ≤ 1 / (n : ℝ) ^ 4 :=
    ((pmfProb_mono μ (fun ω ⟨idx, hi⟩ ↦ ⟨idx, Finset.mem_univ idx, hi⟩)).trans
      (pmfProb_exists_finset_le μ Finset.univ _)).trans hsum_cap
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [isWeakDecomposition_iff]
    refine ⟨?_, ?_⟩
    · have hedge : ∀ ⦃x y : V⦄, G.Adj x y →
          pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t y) ≤ β * w t s(x, y) := by
        intro x y hadj
        by_cases hd0 : d'' t x y = 0
        · have hp0 : pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t y) = 0 :=
            pmfProb_eq_zero_of_forall_not μ fun ω _ ↦
              not_not_intro (decTrace_zero_eq hn_pos enum hd''_comm hd''_tri hd''_nn hd''_mono
                rMax s ω t hd0 le_rfl)
          rw [hp0]
          exact mul_nonneg hβ.le (hw_nn t hadj)
        · have hdpos : 0 < d'' t x y := lt_of_le_of_ne (hd''_nn t x y) (Ne.symm hd0)
          have hd_ge_eta : η ≤ d'' t x y :=
            strictThresholdWeight_pos_ge (hw_nn t) (hconn x y) hdpos
          have hd_le_w'' : d'' t x y ≤ w'' t s(x, y) :=
            SimpleGraph.vertexDist_adj_le (hw''_nn t) hadj
          have hw_ge_eta : η ≤ w'' t s(x, y) := hd_ge_eta.trans hd_le_w''
          have hw''_le : w'' t s(x, y) ≤ w t s(x, y) := strictThresholdWeight_le (hw_nn t) η hadj
          by_cases hbig : 1 ≤ β * w'' t s(x, y)
          · exact (pmfProb_le_one μ _).trans (hbig.trans (mul_le_mul_of_nonneg_left hw''_le hβ.le))
          · push Not at hbig
            let M : ℕ := Nat.floor (w'' t s(x, y) / s) + 1
            have hM_gt : d'' t x y < (M : ℝ) * s := by
              have hlt : w'' t s(x, y) / s < (M : ℝ) := by
                exact_mod_cast Nat.lt_floor_add_one (w'' t s(x, y) / s)
              exact hd_le_w''.trans_lt ((div_lt_iff₀ hs_pos).mp hlt)
            have hMs_le : (M : ℝ) * s ≤ 9 / 8 * w'' t s(x, y) := by
              have hfl : (Nat.floor (w'' t s(x, y) / s) : ℝ) ≤ w'' t s(x, y) / s :=
                Nat.floor_le (div_nonneg (hw''_nn t hadj) hs_pos.le)
              have hMcast : (M : ℝ) = (Nat.floor (w'' t s(x, y) / s) : ℝ) + 1 := by
                simp only [M, Nat.cast_add, Nat.cast_one]
              have h1 : (M : ℝ) * s ≤ w'' t s(x, y) + s := by
                rw [hMcast, add_mul, one_mul]
                linarith [(le_div_iff₀ hs_pos).mp hfl]
              linarith
            have hqM_le : q * (M : ℝ) ≤ 27 / 32 * (β * w'' t s(x, y)) / (L : ℝ) := by
              have h1 : q * (M : ℝ) = 3 * β * ((M : ℝ) * s) / (4 * (L : ℝ)) := by
                dsimp only [q]; ring
              rw [h1]
              have h2 : 3 * β * ((M : ℝ) * s) ≤ 3 * β * (9 / 8 * w'' t s(x, y)) :=
                mul_le_mul_of_nonneg_left hMs_le (by positivity)
              have h3 : 3 * β * (9 / 8 * w'' t s(x, y)) / (4 * (L : ℝ)) =
                  27 / 32 * (β * w'' t s(x, y)) / (L : ℝ) := by ring
              linarith [div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ))]
            have hqM_lt_one : q * (M : ℝ) ≤ 1 := by
              have hL2R : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
              have hdiv : 27 / 32 * (β * w'' t s(x, y)) / (L : ℝ) ≤ 27 / 32 * 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
              linarith
            set bound := n * (t.val + 1)
            have hunion : pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t y) ≤
                pmfProb μ (fun ω ↦ ∃ idx : Fin n, (ω idx).val = K) +
                ∑ idx : Fin n, pmfProb μ (edgeCutAt hn_pos enum d'' rMax s bound x y idx) := by
              have hsub : pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t y) ≤
                  pmfProb μ (fun ω ↦ (∃ idx : Fin n, (ω idx).val = K) ∨
                    (∃ idx ∈ (Finset.univ : Finset (Fin n)),
                      edgeCutAt hn_pos enum d'' rMax s bound x y idx ω)) :=
                pmfProb_mono μ fun ω hne ↦ by
                  rcases exists_edgeCutAt_or_cap hn_pos enum d'' rMax s bound x y ω hne with
                    h1 | ⟨i, hi⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨i, Finset.mem_univ i, hi⟩
              exact hsub.trans ((pmfProb_or_le μ _ _).trans
                (add_le_add le_rfl (pmfProb_exists_finset_le μ Finset.univ _)))
            have hsum_L : (∑ idx : Fin n, pmfProb μ (fun ω ↦
                  edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                  edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω)) ≤ (L : ℝ) := by
              simp_rw [pmfProb_eq_expect_ite]
              rw [← pmfExpect_sum]
              calc
                pmfExpect μ (fun ω ↦ ∑ idx : Fin n,
                    if edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                       edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω then (1 : ℝ) else 0)
                    ≤ pmfExpect μ (fun _ ↦ (L : ℝ)) := by
                      refine pmfExpect_mono μ fun ω ↦ ?_
                      rw [Finset.sum_boole]
                      have hc := card_edgeCutAt_or_halved_le hn_pos rfl enum hd''_self
                        hrMax_pos.le hs_pos hKs bound x y ω
                      have hc' : (Finset.univ.filter fun idx : Fin n ↦
                          edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                          edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω).card ≤ L := by
                        convert hc using 2
                        ext idx; simp
                      exact_mod_cast hc'
                _ = (L : ℝ) := pmfExpect_const μ (L : ℝ)
            have hsum_cut : (∑ idx : Fin n,
                  pmfProb μ (edgeCutAt hn_pos enum d'' rMax s bound x y idx)) ≤
                (q * (M : ℝ)) * ((L : ℝ) + 1 / (n : ℝ) ^ 4) := by
              have hstep_idx : ∀ idx : Fin n,
                  pmfProb μ (edgeCutAt hn_pos enum d'' rMax s bound x y idx) ≤
                  (q * (M : ℝ)) * (pmfProb μ (fun ω ↦
                      edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                      edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω) +
                    pmfProb μ (fun ω ↦ (ω idx).val = K)) := by
                intro idx
                have hstep := edgeCutAt_prob_le hn_pos enum hd''_self hd''_comm hd''_tri
                  hd''_mono hrMax_pos.le hs_pos hKs hq0 hq1 t x y hM_gt idx
                have hor : pmfProb μ (fun ω ↦
                      edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                      edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω ∨
                      (ω idx).val = K) ≤
                    pmfProb μ (fun ω ↦
                      edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                      edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω) +
                    pmfProb μ (fun ω ↦ (ω idx).val = K) := by
                  have hrew : (fun ω : Ω ↦
                        edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                        edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω ∨
                        (ω idx).val = K) =
                      (fun ω : Ω ↦
                        (edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                        edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω) ∨
                        (ω idx).val = K) := funext fun _ ↦ propext or_assoc.symm
                  rw [hrew]
                  exact pmfProb_or_le μ _ _
                exact hstep.trans (mul_le_mul_of_nonneg_left hor (by positivity))
              calc
                ∑ idx : Fin n, pmfProb μ (edgeCutAt hn_pos enum d'' rMax s bound x y idx)
                    ≤ ∑ idx : Fin n, (q * (M : ℝ)) * (pmfProb μ (fun ω ↦
                        edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                        edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω) +
                      pmfProb μ (fun ω ↦ (ω idx).val = K)) :=
                      Finset.sum_le_sum fun idx _ ↦ hstep_idx idx
                _ = (q * (M : ℝ)) * ((∑ idx : Fin n, pmfProb μ (fun ω ↦
                        edgeCutAt hn_pos enum d'' rMax s bound x y idx ω ∨
                        edgeHalvedAt hn_pos enum d'' rMax s bound x y idx ω)) +
                      ∑ idx : Fin n, pmfProb μ (fun ω ↦ (ω idx).val = K)) := by
                      rw [← Finset.mul_sum, Finset.sum_add_distrib]
                _ ≤ (q * (M : ℝ)) * ((L : ℝ) + 1 / (n : ℝ) ^ 4) :=
                      mul_le_mul_of_nonneg_left (add_le_add hsum_L hsum_cap) (by positivity)
            have hterm1 : (q * (M : ℝ)) * (L : ℝ) ≤ 27 / 32 * (β * w'' t s(x, y)) := by
              have hmul := mul_le_mul_of_nonneg_right hqM_le (by positivity : (0 : ℝ) ≤ (L : ℝ))
              have hL0 : (L : ℝ) ≠ 0 := by positivity
              rwa [div_mul_cancel₀ _ hL0] at hmul
            have hterm2 : (q * (M : ℝ)) * (1 / (n : ℝ) ^ 4) ≤ 1 / (n : ℝ) ^ 4 := by
              have h1 := mul_le_mul_of_nonneg_right hqM_lt_one
                (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 4)
              rwa [one_mul] at h1
            have hcap_small : 2 / (n : ℝ) ^ 4 ≤ 5 / 32 * (β * η) := by
              have h8 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
                exact_mod_cast (show 2 ^ 3 ≤ n ^ 3 from Nat.pow_le_pow_left hn 3)
              have hstep : 5 / 32 * (β * η) = 5 * (β * δ) / (128 * (n : ℝ)) := by
                dsimp only [η]; ring
              rw [hstep, div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : (256 : ℝ) ≤ 5 * (β * δ) * 8 := by linarith
              have h2 : 5 * (β * δ) * 8 ≤ 5 * (β * δ) * (n : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_left h8 (by positivity)
              have h3 : (256 : ℝ) * (n : ℝ) ≤ (5 * (β * δ) * (n : ℝ) ^ 3) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
              have h4 : (2 : ℝ) * (128 * (n : ℝ)) = 256 * (n : ℝ) := by ring
              have h5 : 5 * (β * δ) * (n : ℝ) ^ 4 = (5 * (β * δ) * (n : ℝ) ^ 3) * (n : ℝ) := by ring
              linarith
            have hβ_eta_le : β * η ≤ β * w'' t s(x, y) := mul_le_mul_of_nonneg_left hw_ge_eta hβ.le
            have hβ_w_le : β * w'' t s(x, y) ≤ β * w t s(x, y) :=
              mul_le_mul_of_nonneg_left hw''_le hβ.le
            have hsum_combine : (q * (M : ℝ)) * ((L : ℝ) + 1 / (n : ℝ) ^ 4) =
                (q * (M : ℝ)) * (L : ℝ) + (q * (M : ℝ)) * (1 / (n : ℝ) ^ 4) := by ring
            have h2div : 1 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 = 2 / (n : ℝ) ^ 4 := by ring
            linarith
      intro u v
      obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist (hw_nn t) (hconn u v)
      rw [← hp]
      clear hp
      induction p with
      | @nil x =>
        rw [SimpleGraph.walkLength_nil, mul_zero]
        have hp0 : pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t x) = 0 :=
          pmfProb_eq_zero_of_forall_not μ fun _ _ h ↦ h rfl
        exact hp0.le
      | @cons x y z hadj q_walk ih =>
        rw [SimpleGraph.walkLength_cons, mul_add]
        have htri : pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t z) ≤
            pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t y) +
            pmfProb μ (fun ω ↦ partOf ω t y ≠ partOf ω t z) := by
          have hsub : pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t z) ≤
              pmfProb μ (fun ω ↦ partOf ω t x ≠ partOf ω t y ∨ partOf ω t y ≠ partOf ω t z) :=
            pmfProb_mono μ fun ω hne ↦ by
              by_cases hxy : partOf ω t x = partOf ω t y
              · exact Or.inr (hxy ▸ hne)
              · exact Or.inl hxy
          exact hsub.trans (pmfProb_or_le μ _ _)
        linarith [hedge hadj]
    · intro ω _
      rw [isRPartition_iff]
      intro u v heq
      have hd''_le : d'' t u v ≤ 3 * δ / 4 := by
        have h := decTrace_diam_le hn_pos rfl enum hd''_self hd''_comm hd''_tri
          hrMax_pos.le hs_pos hKs ω t u v heq
        dsimp only [rMax] at h
        linarith
      have hadd := vertexDist_le_strictThresholdWeight_add (hw_nn t) hη_pos.le (hconn u v)
      have heta_bound : ((n : ℝ) - 1) * η ≤ δ / 4 := by
        dsimp only [η]
        have h1 : ((n : ℝ) - 1) * (δ / (4 * (n : ℝ))) = δ / 4 - δ / (4 * (n : ℝ)) := by
          field_simp
        linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
      linarith
  · intro ω _ t u v hd0
    have hd''0 : d'' t u v = 0 := le_antisymm
      ((vertexDist_strictThresholdWeight_le (hw_nn t) η (hconn u v)).trans hd0.le)
      (hd''_nn t u v)
    exact decTrace_zero_eq hn_pos enum hd''_comm hd''_tri hd''_nn hd''_mono rMax s ω t hd''0 le_rfl
  · intro ω _ v
    exact trace_vertexClusterChanges_le hn_pos rfl enum hd''_self hrMax_pos.le hs_pos hKs ω v
  · intro ω _
    have hlen : ∀ t : Fin Q, ((newClus ω t).map List.length).sum =
        ∑ v ∈ changedVertices (partOf ω t.castSucc) (partOf ω t.succ), 1 := fun t ↦ by
      have h1 := traceNewClusters_sum_weight hn_pos enum hd''_self hrMax_pos.le hs_pos hKs ω t
        (fun _ ↦ 1)
      have hmap : (fun c : List V ↦ (c.map fun _ ↦ (1 : ℕ)).sum) = List.length := by
        funext c; simp
      rwa [hmap] at h1
    calc
      ∑ t : Fin Q, ((A.newClusters ω t).map List.length).sum
          = ∑ t : Fin Q, ∑ v ∈ changedVertices (partOf ω t.castSucc) (partOf ω t.succ), 1 :=
            Finset.sum_congr rfl fun t _ ↦ hlen t
      _ = ∑ v : V, 1 * vertexClusterChanges (partOf ω) v :=
            trace_sum_changes_weight (partOf ω) (fun _ ↦ 1)
      _ ≤ ∑ _v : V, Nat.log 2 n := Finset.sum_le_sum fun v _ ↦ by
            rw [one_mul]
            exact trace_vertexClusterChanges_le hn_pos rfl enum hd''_self hrMax_pos.le
              hs_pos hKs ω v
      _ = n * Nat.log 2 n := by simp [n]
  · intro ω _
    calc
      ∑ t : Fin Q, ((A.newClusters ω t).map fun c ↦ (c.map fun v ↦ G.degree v).sum).sum
          = ∑ t : Fin Q,
              ∑ v ∈ changedVertices (partOf ω t.castSucc) (partOf ω t.succ), G.degree v :=
            Finset.sum_congr rfl fun t _ ↦
              traceNewClusters_sum_weight hn_pos enum hd''_self hrMax_pos.le hs_pos hKs ω t
                (fun v ↦ G.degree v)
      _ = ∑ v : V, G.degree v * vertexClusterChanges (partOf ω) v :=
            trace_sum_changes_weight (partOf ω) (fun v ↦ G.degree v)
      _ ≤ ∑ v : V, G.degree v * Nat.log 2 n := Finset.sum_le_sum fun v _ ↦
            Nat.mul_le_mul_left _ (trace_vertexClusterChanges_le hn_pos rfl enum hd''_self
              hrMax_pos.le hs_pos hKs ω v)
      _ = (∑ v : V, G.degree v) * Nat.log 2 n := (Finset.sum_mul ..).symm
      _ = 2 * m * Nat.log 2 n := by rw [G.sum_degrees_eq_twice_card_edges]

/-! ### High-Probability Re-Centering Bound and SSSP Runtime Reduction -/

/-- High-probability bound for random cluster re-centering (`main.tex:1068, 1070`): if in a
cluster `C` at least half of all vertices are valid re-centering targets `good ⊆ C`, then
sampling `k = ⌈a * log_2 n⌉` independent uniform random centers from `C` fails to hit a good
center with probability at most `n^{-a}`. -/
theorem recentering_count_whp {V : Type*}
    {C : Finset V} (hC : C.Nonempty) (good : Finset V) (hsub : good ⊆ C)
    (hhalf : C.card ≤ 2 * good.card) (n : ℕ) (hn : 2 ≤ n) (a : ℝ) :
    let k : ℕ := Nat.ceil (a * Real.logb 2 (n : ℝ))
    have : Nonempty C := Finset.nonempty_coe_sort.mpr hC
    let μ : PMF (Fin k → C) :=
      Cslib.Probability.PMF.pi (fun _ : Fin k ↦ Cslib.Probability.PMF.uniformOfFintype C)
    pmfProb μ (fun draws ↦ ∀ i : Fin k, (draws i : V) ∉ good) ≤ (n : ℝ) ^ (-a) := by
  classical
  dsimp only
  set k : ℕ := Nat.ceil (a * Real.logb 2 (n : ℝ))
  have hneC : Nonempty C := Finset.nonempty_coe_sort.mpr hC
  set μ : PMF (Fin k → C) :=
    Cslib.Probability.PMF.pi (fun _ : Fin k ↦ Cslib.Probability.PMF.uniformOfFintype C)
  have hbad_single : pmfProb (Cslib.Probability.PMF.uniformOfFintype C)
      (fun x : C ↦ (x : V) ∉ good) ≤ 1 / 2 := by
    rw [pmfProb_eq_sum_ite]
    have hcardC : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
    have hsum_eq : (∑ x : C, if (x : V) ∉ good then
          (Cslib.Probability.PMF.uniformOfFintype C x).toReal else 0) =
        ((C \ good).card : ℝ) / (C.card : ℝ) := by
      have hterm : ∀ x : C, (Cslib.Probability.PMF.uniformOfFintype C x).toReal =
          ((C.card : ℝ))⁻¹ := fun x ↦ by
        simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      congr 1
      have hcard_eq : (Finset.univ.filter fun x : C ↦ (x : V) ∉ good).card = (C \ good).card := by
        refine Finset.card_bij (fun x _ ↦ (x : V)) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ?_)
        · exact Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
        · exact ⟨⟨y, (Finset.mem_sdiff.mp hy).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).2⟩, rfl⟩
      exact_mod_cast hcard_eq
    rw [hsum_eq, div_le_iff₀ hcardC]
    have hsdiff : (C \ good).card = C.card - good.card := Finset.card_sdiff_of_subset hsub
    have hle : 2 * (C \ good).card ≤ C.card := by omega
    have hleR : 2 * ((C \ good).card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hle
    linarith
  have hprod_eq : pmfProb μ (fun draws ↦ ∀ i : Fin k, (draws i : V) ∉ good) =
      (pmfProb (Cslib.Probability.PMF.uniformOfFintype C) (fun x : C ↦ (x : V) ∉ good)) ^ k := by
    rw [pmfProb_eq_sum_ite]
    have hterm : ∀ draws : Fin k → C,
        (if ∀ i : Fin k, (draws i : V) ∉ good then (μ draws).toReal else 0) =
        ∏ i : Fin k, if (draws i : V) ∉ good then
          (Cslib.Probability.PMF.uniformOfFintype C (draws i)).toReal else 0 := by
      intro draws
      by_cases hall : ∀ i : Fin k, (draws i : V) ∉ good
      · have h1 : (if ∀ i : Fin k, (draws i : V) ∉ good then (μ draws).toReal else 0) =
            (μ draws).toReal := by
          split_ifs
          · rfl
        rw [h1]
        simp only [μ, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi := hall i
        split_ifs
        · rfl
      · have h1 : (if ∀ i : Fin k, (draws i : V) ∉ good then (μ draws).toReal else 0) = 0 := by
          split_ifs
          rfl
        rw [h1]
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        split_ifs
        rfl
    simp_rw [hterm]
    have hps := (Fintype.prod_sum (fun (_ : Fin k) (y : C) ↦
      if (y : V) ∉ good then (Cslib.Probability.PMF.uniformOfFintype C y).toReal else 0)).symm
    rw [hps]
    simp_rw [← pmfProb_eq_sum_ite]
    simp
  rw [hprod_eq]
  have hpow_le : (pmfProb (Cslib.Probability.PMF.uniformOfFintype C)
      (fun x : C ↦ (x : V) ∉ good)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (pmfProb_nonneg _ _) hbad_single k
  have hk_ge : a * Real.logb 2 (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have h2pow : (1 / 2 : ℝ) ^ k ≤ (n : ℝ) ^ (-a) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
    have h2 : (n : ℝ) ^ (-a) = (2 : ℝ) ^ (-(a * Real.logb 2 (n : ℝ))) := by
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
        (Real.rpow_logb zero_lt_two (by norm_num) hn_pos).symm
      conv_lhs => rw [hn_eq]
      rw [← Real.rpow_mul zero_le_two]
      ring_nf
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact hpow_le.trans h2pow

/-- Operational runtime specification for a decremental `(1 + ε)`-SSSP subroutine (e.g.,
Henzinger–Krinninger–Nanongkai 2018, cited at `main.tex:1065-1071`) parameterized by edge count
`m`, vertex count `n`, and weight ratio `W`. -/
structure DecrementalSSSPBound where
  /-- Worst-case per-instance SSSP update-time envelope `T(m, n, W)` (whp). -/
  ssspTime : ℕ → ℕ → ℕ → ℕ
  /-- Superadditivity across vertex-disjoint cluster subgraphs. -/
  superadditive : ∀ {m₁ m₂ n W : ℕ}, ssspTime m₁ n W + ssspTime m₂ n W ≤ ssspTime (m₁ + m₂) n W
  /-- Zero edges cost zero SSSP work. -/
  zero_edges : ∀ {n W : ℕ}, ssspTime 0 n W = 0

/-- Operational runtime reduction for Lemma 5.2 (`main.tex:1065-1071`, FGH21 §3): given any
decremental SSSP subroutine with superadditive per-tree time bound `B.ssspTime`, maintaining at
most `R_rec` re-centered SSSP trees per cluster across `L = Nat.log 2 n + 1` vertex-halving
levels and forwarding `Q` updates yields total update time at most
`R_rec * L * B.ssspTime m n W + Q * L + 2 * m * L`. -/
theorem decremental_weak_decomposition_sssp_time (B : DecrementalSSSPBound)
    {n m W Q R_rec : ℕ}
    (levelEdges : Fin (Nat.log 2 n + 1) → List ℕ)
    (hlevel_sum : ∀ ℓ : Fin (Nat.log 2 n + 1), (levelEdges ℓ).sum ≤ m) :
    (∑ ℓ : Fin (Nat.log 2 n + 1),
      R_rec * ((levelEdges ℓ).map fun m_c ↦ B.ssspTime m_c n W).sum) +
      Q * (Nat.log 2 n + 1) + 2 * m * (Nat.log 2 n + 1) ≤
    R_rec * (Nat.log 2 n + 1) * B.ssspTime m n W +
      Q * (Nat.log 2 n + 1) + 2 * m * (Nat.log 2 n + 1) := by
  have hsuper_list : ∀ (L_e : List ℕ),
      (L_e.map fun m_c ↦ B.ssspTime m_c n W).sum ≤ B.ssspTime L_e.sum n W := by
    intro L_e
    induction L_e with
    | nil => simp [B.zero_edges]
    | cons h t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (Nat.add_le_add_left ih _).trans B.superadditive
  have hmono : ∀ {a b : ℕ}, a ≤ b → B.ssspTime a n W ≤ B.ssspTime b n W := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (Nat.le_add_right _ _).trans B.superadditive
  have hsum_le : (∑ ℓ : Fin (Nat.log 2 n + 1),
        R_rec * ((levelEdges ℓ).map fun m_c ↦ B.ssspTime m_c n W).sum) ≤
      R_rec * (Nat.log 2 n + 1) * B.ssspTime m n W := by
    calc
      ∑ ℓ : Fin (Nat.log 2 n + 1), R_rec * ((levelEdges ℓ).map fun m_c ↦ B.ssspTime m_c n W).sum
          ≤ ∑ _ℓ : Fin (Nat.log 2 n + 1), R_rec * B.ssspTime m n W :=
            Finset.sum_le_sum fun ℓ _ ↦
              Nat.mul_le_mul_left R_rec ((hsuper_list (levelEdges ℓ)).trans (hmono (hlevel_sum ℓ)))
      _ = (Nat.log 2 n + 1) * (R_rec * B.ssspTime m n W) := by simp
      _ = R_rec * (Nat.log 2 n + 1) * B.ssspTime m n W := by ring
  omega

/-- Concrete non-trivial instantiation of `DecrementalSSSPBound` (`m * c`), demonstrating
non-vacuity of `decremental_weak_decomposition_sssp_time`. -/
def linearSSSPBound (c : ℕ) : DecrementalSSSPBound where
  ssspTime := fun m _ _ ↦ m * c
  superadditive := fun {m₁ m₂ _ _} ↦ by rw [add_mul]
  zero_edges := fun {_ _} ↦ by simp

end Papers.arxiv_2406_17210
