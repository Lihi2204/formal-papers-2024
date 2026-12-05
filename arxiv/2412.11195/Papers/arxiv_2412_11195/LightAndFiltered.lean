module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11195.C4Detection
public import Papers.arxiv_2412_11195.Representative
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light $2k$-Cycles (Lemma 2) and Filtered Single-Source Flooding (Facts 2–3)

Formalization of Sections 2.3 and 2.4.2 of Fraigniaud, Luce, Magniez, and Todinca
(*Deterministic Even-Cycle Detection in Broadcast CONGEST*, arXiv:2412.11195):

* **Lemma 2 (`lem:complexity-light-cycles`)**: deterministic $O(n^{1 - 1/k})$-round Broadcast
  CONGEST flooding protocol detecting light $2k$-cycles (cycles whose vertices all have degree
  strictly smaller than $n^{1/k}$).
* **Facts 2 & 3 (`fact:not-many-paths`, `fact:cycle-through-one-vertex`)**: Monien-filtered
  single-source flooding detecting whether a $2k$-cycle passes through a given vertex $v$ in
  $\sum_{p=0}^{k-1} (p+1)\binom{2k}{p} < k \cdot 2^{2k}$ Broadcast CONGEST rounds.

## Main definitions

* `Papers.arxiv_2412_11195.HasLightCycle`, `lightDegCap`, `lightFloodProtocol`,
  `lightCycleProtocol`, `lightCycleRounds`: light $2k$-cycle predicate and Lemma 2 flooding.
* `Papers.arxiv_2412_11195.HasCycleThrough`, `singleSourceCycleProtocol`,
  `singleSourceRounds`: single-source Monien-filtered $2k$-cycle detection (Facts 2–3).

## Main results

* `Papers.arxiv_2412_11195.nat_lt_rpow_inv_iff`, `le_lightDegCap_iff`, `lightDegCap_lt_rpow`:
  exact integer equivalence of the light-degree threshold.
* `Papers.arxiv_2412_11195.lightCycleRounds_le`, `lightFloodProtocol_correct`,
  `lightCycleProtocol_correct`: Lemma 2 (`lem:complexity-light-cycles`).
* `Papers.arxiv_2412_11195.singleSourceCycle_forward_card_le`, `singleSourceRounds_lt`,
  `singleSourceCycleProtocol_correct`: Facts 2 & 3 (`fact:not-many-paths`,
  `fact:cycle-through-one-vertex`).
-/

public section

namespace Papers.arxiv_2412_11195

open Cslib.Distributed.LocalGraph
open SimpleGraph

/-! ### Lemma 2 (`lem:complexity-light-cycles`): Detection of Light $2k$-Cycles -/

/-- Exact integer equivalence of the light-vertex condition `deg(u) < n ^ (1 / k)`:
for `k ≥ 1`, `(d : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) ↔ d ^ k < n`. -/
theorem nat_lt_rpow_inv_iff {d n k : ℕ} (hk : 1 ≤ k) :
    (d : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) ↔ d ^ k < n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hpow : ((n : ℝ) ^ (1 / (k : ℝ))) ^ k = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have h1 : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk_ne
    rw [h1, Real.rpow_one]
  constructor
  · intro hlt
    have hpow_lt : (d : ℝ) ^ k < ((n : ℝ) ^ (1 / (k : ℝ))) ^ k :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg d) (by omega)
    rw [hpow] at hpow_lt
    exact_mod_cast hpow_lt
  · intro hlt
    have hpow_lt : (d : ℝ) ^ k < ((n : ℝ) ^ (1 / (k : ℝ))) ^ k := by
      rw [hpow]; exact_mod_cast hlt
    by_contra hge
    push Not at hge
    have hpow_ge : ((n : ℝ) ^ (1 / (k : ℝ))) ^ k ≤ (d : ℝ) ^ k :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) hge k
    linarith

/-- Computable maximum light degree `max { d ≤ n | d ^ k < n }` (or `0` if `n = 0`). -/
def lightDegCap (k n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun d => d ^ k < n).card - 1

theorem le_lightDegCap_iff {d k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    d ≤ lightDegCap k n ↔ d ^ k < n := by
  let S := (Finset.range (n + 1)).filter fun m => m ^ k < n
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [zero_pow (by omega)]; omega⟩
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, lt_of_le_of_lt (Nat.pow_le_pow_left hab k) hb.2⟩
  have hS_eq : S = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_range]
      have hsub : Finset.range (x + 1) ⊆ S := fun y hy =>
        hdown y x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hx
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      omega
    · rw [Finset.card_range]
  have hmem : d ∈ S ↔ d ≤ S.card - 1 := by
    have hlt : d ∈ S ↔ d < S.card := by
      conv_lhs => rw [hS_eq]
      exact Finset.mem_range
    rw [hlt]
    omega
  constructor
  · intro hd
    have hds : d ∈ S := hmem.mpr (by simpa [lightDegCap, S] using hd)
    exact (Finset.mem_filter.mp hds).2
  · intro hlt
    have hdle : d < n + 1 := by
      have : d ≤ d ^ k := Nat.le_self_pow (by omega) d
      omega
    have hds : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdle, hlt⟩
    simpa [lightDegCap, S] using hmem.mp hds

theorem lightDegCap_lt_rpow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (lightDegCap k n : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) :=
  (nat_lt_rpow_inv_iff hk).mpr ((le_lightDegCap_iff hk hn).mp le_rfl)

/-- A graph `G` has a light `2k`-cycle if it contains a copy of `cycleGraph (2 * k)` whose
vertices all have degree strictly smaller than `n ^ (1 / k)`. -/
def HasLightCycle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  ∃ f : SimpleGraph.Copy (cycleGraph (2 * k)) G,
    ∀ i : Fin (2 * k), (G.degree (f i) : ℝ) < (Fintype.card V : ℝ) ^ (1 / (k : ℝ))

theorem hasLightCycle_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    HasLightCycle G k ↔
      ∃ f : SimpleGraph.Copy (cycleGraph (2 * k)) G,
        ∀ i : Fin (2 * k), (G.degree (f i) : ℝ) < (Fintype.card V : ℝ) ^ (1 / (k : ℝ)) := by
  unfold HasLightCycle; rfl

/-- Local state during Lemma 2's light-cycle flooding (`k` phases). -/
structure LightFloodState (B : ℕ) where
  /-- Node's own identifier. -/
  myId : Fin B
  /-- Whether this node is light (`deg < n ^ (1 / k)`). -/
  isLight : Bool
  /-- Active simple ID-paths of length `p + 1` ending at `myId` to stream in phase `p`. -/
  paths : Finset (List (Fin B))
  /-- Rejection flag set after phase `k - 1` if two internally disjoint `k`-vertex paths meet. -/
  rejected : Bool

/-- Check whether a vertex `myId` has received two simple paths `P₁, P₂` sharing their first vertex
`w`, avoiding `myId`, and intersecting only at `w`. -/
def detectsCycleFromPaths {B : ℕ} (myId : Fin B)
    (rec : Finset (Fin B × List (Fin B))) : Bool :=
  decide (∃ p1 ∈ rec, ∃ p2 ∈ rec,
    ∃ w : Fin B, p1.2.head? = some w ∧ p2.2.head? = some w ∧
    myId ∉ p1.2 ∧ myId ∉ p2.2 ∧
    ∀ x ∈ p1.2, x ∈ p2.2 → x = w)

theorem detectsCycleFromPaths_eq_true {B : ℕ} (myId : Fin B)
    (rec : Finset (Fin B × List (Fin B))) :
    detectsCycleFromPaths myId rec = true ↔
      ∃ p1 ∈ rec, ∃ p2 ∈ rec,
        ∃ w : Fin B, p1.2.head? = some w ∧ p2.2.head? = some w ∧
        myId ∉ p1.2 ∧ myId ∉ p2.2 ∧
        ∀ x ∈ p1.2, x ∈ p2.2 → x = w := by
  unfold detectsCycleFromPaths
  rw [decide_eq_true_eq]

/-- Round complexity of the light-cycle flooding phases in Lemma 2:
`∑ p ∈ range k, (lightDegCap k n) ^ p * (p + 1)`. -/
def lightFloodRounds (k n : ℕ) : ℕ :=
  phasedStreamRounds (fun p => (lightDegCap k n) ^ p) (fun p => p + 1) k

/-- Total round complexity of Lemma 2's light-cycle detection protocol (`2` degree-exchange rounds
plus `lightFloodRounds k n`). -/
def lightCycleRounds (k n : ℕ) : ℕ :=
  2 + lightFloodRounds k n

theorem lightCycleRounds_eq (k n : ℕ) : lightCycleRounds k n = 2 + lightFloodRounds k n := by
  unfold lightCycleRounds; rfl

private def initLightFloodState (k n : ℕ) {B : ℕ} (info : DegreeInfo B) : LightFloodState B :=
  let light := decide (info.myDeg ^ k < n)
  { myId := info.myId
    isLight := light
    paths := if light then {[info.myId]} else ∅
    rejected := false }

/-- Multi-phase light-cycle flooding subroutine (starting from `DegreeInfo B`, running for
`lightFloodRounds k n` rounds over `CongestMsg B n`). -/
noncomputable def lightFloodProtocol (k B n : ℕ) :
    BroadcastProtocol (DegreeInfo B) (PhasedState B (LightFloodState B) k)
      (CongestMsg B n) (LightFloodState B) :=
  (phasedStreamProtocol B n (LightFloodState B)
    (fun p => (lightDegCap k n) ^ p) (fun p => p + 1)
    (fun st => st.myId)
    (fun _ st => if st.isLight then st.paths.toList else [])
    (fun p st rec =>
      if !st.isLight then st
      else if p + 1 < k then
        let nextPaths :=
          (rec.filter fun q => st.myId ∉ q.2).image fun q => q.2 ++ [st.myId]
        { st with paths := nextPaths }
      else
        { st with rejected := st.rejected || detectsCycleFromPaths st.myId rec })
    k).comapInput (initLightFloodState k n)

/-- Complete Lemma 2 (`lem:complexity-light-cycles`) Broadcast CONGEST protocol compiled to
`BitVec (congestBitWidth B n)` messages. -/
noncomputable def lightCycleProtocol (k B n : ℕ) :
    BroadcastProtocol (Fin B)
      (DegreeInfo B × PhasedState B (LightFloodState B) k)
      (BitVec (congestBitWidth B n)) Decision :=
  let raw :=
    (seqSameMsg (degreeExchangeProtocol B n) 2 (lightFloodProtocol k B n)).mapOutput fun st =>
      if st.rejected then Decision.reject else Decision.accept
  mapMsg raw CongestMsg.encode CongestMsg.decode

/-- Exact asymptotic round bound of Lemma 2 (`main.tex:214`): for `k ≥ 2` and `n ≥ 1`,
`lightCycleRounds k n ≤ (k ^ 2 + 2) * n ^ (1 - 1 / k)`. -/
theorem lightCycleRounds_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (lightCycleRounds k n : ℝ) ≤ ((k : ℝ) ^ 2 + 2) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have hr_exp : ((n : ℝ) ^ (1 / (k : ℝ))) ^ (k - 1) = (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp
  have h1_le_goal : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    rw [← hr_exp]
    exact one_le_pow₀ hr_ge1
  have hsum : (lightFloodRounds k n : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    rw [lightFloodRounds, phasedStreamRounds_eq]
    push_cast
    calc ∑ p ∈ Finset.range k, ((lightDegCap k n : ℝ) ^ p * ((p : ℝ) + 1))
        ≤ ∑ _p ∈ Finset.range k, ((n : ℝ) ^ (1 - 1 / (k : ℝ)) * (k : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpk : p < k := Finset.mem_range.mp hp
          have hbase : (lightDegCap k n : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
            le_of_lt (lightDegCap_lt_rpow (by omega) hn)
          have hpow1 : (lightDegCap k n : ℝ) ^ p ≤ ((n : ℝ) ^ (1 / (k : ℝ))) ^ p :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hbase p
          have hpow2 : ((n : ℝ) ^ (1 / (k : ℝ))) ^ p ≤ ((n : ℝ) ^ (1 / (k : ℝ))) ^ (k - 1) :=
            pow_le_pow_right₀ hr_ge1 (by omega)
          have hp_le : (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hpk
          rw [hr_exp] at hpow2
          exact mul_le_mul (hpow1.trans hpow2) hp_le (by positivity) (by positivity)
      _ = (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  unfold lightCycleRounds
  push_cast
  nlinarith

/-- Core correctness of `lightFloodProtocol` given accurate `DegreeInfo`: a vertex rejects after
`lightFloodRounds k n` rounds if and only if `HasLightCycle G k`. -/
theorem lightFloodProtocol_correct {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k B n : ℕ} (hk : 2 ≤ k) (hn : Fintype.card V = n)
    (id : V → Fin B) (hid : Function.Injective id) :
    let degInfo : V → DegreeInfo B := fun v =>
      { myId := id v
        myDeg := G.degree v
        nbrIds := (G.neighborFinset v).image id
        nbrInfo := (G.neighborFinset v).image fun w => (id w, G.degree w) }
    HasLightCycle G k ↔
      ∃ v : V,
        ((lightFloodProtocol k B n).run G degInfo (lightFloodRounds k n) v).rejected = true := by
  classical
  intro degInfo
  have hn1 : 1 ≤ n ∨ IsEmpty V := by
    by_cases hne : Nonempty V
    · left; have := Fintype.card_pos (α := V); omega
    · right; exact not_nonempty_iff.mp hne
  rcases hn1 with hn1 | hEmpty
  · -- Nonempty graph (`n ≥ 1`).
    let initSt : V → LightFloodState B := fun v =>
      let light := decide (G.degree v ^ k < n)
      { myId := id v
        isLight := light
        paths := if light then {[id v]} else ∅
        rejected := false }
    let prep : ℕ → LightFloodState B → List (List (Fin B)) :=
      fun _ st => if st.isLight then st.paths.toList else []
    let upd : ℕ → LightFloodState B → Finset (Fin B × List (Fin B)) → LightFloodState B :=
      fun p st rec =>
        if !st.isLight then st
        else if p + 1 < k then
          let nextPaths :=
            (rec.filter fun q => st.myId ∉ q.2).image fun q => q.2 ++ [st.myId]
          { st with paths := nextPaths }
        else
          { st with rejected := st.rejected || detectsCycleFromPaths st.myId rec }
    let stAt : ℕ → V → LightFloodState B :=
      evalPhases G (fun st => st.myId) prep upd initSt
    have hId_upd : ∀ p s rec, (upd p s rec).myId = s.myId := by
      intro p s rec; dsimp only [upd]; split_ifs <;> rfl
    have hisLight_upd : ∀ p s rec, (upd p s rec).isLight = s.isLight := by
      intro p s rec; dsimp only [upd]; split_ifs <;> rfl
    have hstatic : ∀ p v,
        (stAt p v).myId = id v ∧ (stAt p v).isLight = decide (G.degree v ^ k < n) := by
      intro p v
      induction p with
      | zero => simp [stAt, evalPhases_zero, initSt]
      | succ p ih =>
        rw [show stAt (p + 1) v = upd p (stAt p v) _ from evalPhases_succ _ _ _ _ _ p v]
        rw [hId_upd, hisLight_upd]
        exact ih
    -- Exact characterization of `(stAt p v).paths` for `p < k`:
    -- all light simple paths of `p + 1` vertices ending at `v`!
    let IsLightIdPath (p : ℕ) (v : V) (L : List (Fin B)) : Prop :=
      ∃ vs : List V, ∃ hvs : IsSimplePathList G vs,
        vs.length = p + 1 ∧ vs.getLast hvs.ne_nil = v ∧
        (∀ u ∈ vs, G.degree u ^ k < n) ∧ vs.map id = L
    have hpaths_iff : ∀ p < k, ∀ v L, L ∈ (stAt p v).paths ↔ IsLightIdPath p v L := by
      intro p hp
      induction p with
      | zero =>
        intro v L
        simp only [stAt, evalPhases_zero, initSt, IsLightIdPath]
        by_cases hv : G.degree v ^ k < n
        · simp only [hv, decide_true, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro rfl
            refine ⟨[v], ⟨by simp, by simp, fun i hi => by simp at hi⟩, rfl, rfl, ?_, rfl⟩
            intro u hu; rw [List.mem_singleton] at hu; subst hu; exact hv
          · rintro ⟨vs, hvs, hlen, hlast, _, rfl⟩
            cases vs with
            | nil => simp at hlen
            | cons a t =>
              cases t with
              | nil =>
                simp only [List.getLast_singleton] at hlast
                subst hlast; rfl
              | cons _ _ => simp at hlen
        · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
            false_iff]
          rintro ⟨vs, hvs, _, hlast, hall, _⟩
          have hvmem : v ∈ vs := hlast ▸ List.getLast_mem hvs.ne_nil
          exact hv (hall v hvmem)
      | succ p ih =>
        intro v L
        have hlt : p + 1 < k := hp
        rw [show stAt (p + 1) v = upd p (stAt p v) _ from evalPhases_succ _ _ _ _ _ p v]
        dsimp only [upd]
        rw [(hstatic p v).1, (hstatic p v).2]
        by_cases hv : G.degree v ^ k < n
        · simp only [hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt,
            Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
            SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨⟨sid, L0⟩, ⟨⟨w, hvw, L0', hL0', hEqPair⟩, hvNot⟩, rfl⟩
            rcases Prod.mk.inj hEqPair with ⟨rfl, rfl⟩
            dsimp only [prep] at hL0'
            rw [(hstatic p w).2] at hL0'
            split_ifs at hL0' with hwl
            · rw [Finset.mem_toList] at hL0'
              rcases (ih (by omega) w L0').mp hL0' with ⟨vs0, hvs0, hlen0, hlast0, hall0, hmap0⟩
              have hv_not_vs0 : v ∉ vs0 := by
                intro hmem
                exact hvNot (hmap0 ▸ List.mem_map_of_mem hmem)
              have hvs : IsSimplePathList G (vs0 ++ [v]) := by
                refine ⟨by simp, ?_, ?_⟩
                · rw [List.nodup_append]
                  refine ⟨hvs0.nodup, List.nodup_singleton v, fun a ha b hb hEq => ?_⟩
                  rw [List.mem_singleton] at hb; subst hb; subst hEq
                  exact hv_not_vs0 ha
                · intro i hi
                  have hlen_app : (vs0 ++ [v]).length = p + 2 := by simp [hlen0]
                  by_cases hi1 : i + 1 < vs0.length
                  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
                    exact hvs0.adj i hi1
                  · have hi_eq : i = vs0.length - 1 := by omega
                    rw [List.getElem_append_left (by omega),
                      List.getElem_append_right (by omega)]
                    have h1 : vs0[i]'(by omega) = w := by
                      rw [← hlast0, List.getLast_eq_getElem]; congr 1
                    have h2 : ([v])[i + 1 - vs0.length]'(by simp; omega) = v := by simp
                    rw [h1, h2]
                    exact hvw.symm
              refine ⟨vs0 ++ [v], hvs, by simp [hlen0], by simp, ?_, by simp [hmap0]⟩
              intro u hu
              rw [List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact hall0 u hu
              · exact hv
            · simp at hL0'
          · rintro ⟨vs, hvs, hlen, hlast, hall, rfl⟩
            let vs0 := vs.dropLast
            have hvs_eq : vs = vs0 ++ [v] := by
              rw [← hlast]
              exact (List.dropLast_append_getLast hvs.ne_nil).symm
            have hlen0 : vs0.length = p + 1 := by
              have := congrArg List.length hvs_eq
              simp only [List.length_append, List.length_singleton] at this
              omega
            have hvs0_ne : vs0 ≠ [] := by
              intro h; simp [h] at hlen0
            have hvs0_nd : vs0.Nodup := by
              have hnd := hvs.nodup
              rw [hvs_eq, List.nodup_append] at hnd
              exact hnd.1
            have hv_not_vs0 : v ∉ vs0 := by
              have hnd := hvs.nodup
              rw [hvs_eq, List.nodup_append] at hnd
              intro hmem
              exact hnd.2.2 v hmem v (List.mem_singleton_self v) rfl
            have hvs0 : IsSimplePathList G vs0 := by
              refine ⟨hvs0_ne, hvs0_nd, fun i hi => ?_⟩
              have hadj := hvs.adj i (by omega)
              have ha : vs[i]'(by omega) = vs0[i]'(by omega) := by
                simp only [hvs_eq]; rw [List.getElem_append_left (by omega)]
              have hb : vs[i + 1]'(by omega) = vs0[i + 1]'hi := by
                simp only [hvs_eq]; rw [List.getElem_append_left hi]
              rwa [ha, hb] at hadj
            let w := vs0.getLast hvs0_ne
            have hvw : G.Adj v w := by
              have hadj := hvs.adj p (by omega)
              have ha : vs[p]'(by omega) = w := by
                simp only [hvs_eq]
                rw [List.getElem_append_left (by omega)]
                dsimp only [w]
                rw [List.getLast_eq_getElem]
                congr 1; omega
              have hb : vs[p + 1]'(by omega) = v := by
                simp only [hvs_eq]
                rw [List.getElem_append_right (by omega)]
                simp [hlen0]
              rw [ha, hb] at hadj
              exact hadj.symm
            have hall0 : ∀ u ∈ vs0, G.degree u ^ k < n := fun u hu =>
              hall u (by rw [hvs_eq]; exact List.mem_append_left _ hu)
            have hw_light : G.degree w ^ k < n := hall0 w (List.getLast_mem hvs0_ne)
            have hL0_mem : vs0.map id ∈ (stAt p w).paths :=
              (ih (by omega) w (vs0.map id)).mpr ⟨vs0, hvs0, hlen0, rfl, hall0, rfl⟩
            refine ⟨(id w, vs0.map id), ⟨⟨w, hvw, vs0.map id, ?_, ?_⟩, ?_⟩, ?_⟩
            · dsimp only [prep]
              rw [(hstatic p w).2]
              simp only [hw_light, decide_true, ↓reduceIte, Finset.mem_toList]
              exact hL0_mem
            · rw [(hstatic p w).1]
            · intro hmem
              rcases List.mem_map.mp hmem with ⟨u, hu, huEq⟩
              exact hv_not_vs0 (hid huEq ▸ hu)
            · simp [hvs_eq]
        · simp only [hv, decide_false, Bool.not_false, ↓reduceIte]
          -- If `v` is not light, `(stAt p v).paths = ∅` and no light path ends at `v`.
          constructor
          · intro hL
            rcases (ih (by omega) v L).mp hL with ⟨vs, hvs, _, hlast, hall, _⟩
            exact absurd (hall v (hlast ▸ List.getLast_mem hvs.ne_nil)) hv
          · rintro ⟨vs, hvs, _, hlast, hall, _⟩
            exact absurd (hall v (hlast ▸ List.getLast_mem hvs.ne_nil)) hv
    -- Bound on `(stAt p v).paths.card ≤ (lightDegCap k n) ^ p` for `p < k`.
    have hpaths_card : ∀ p < k, ∀ v, (stAt p v).paths.card ≤ (lightDegCap k n) ^ p := by
      intro p hp
      induction p with
      | zero =>
        intro v
        simp only [stAt, evalPhases_zero, initSt, pow_zero]
        split_ifs <;> simp
      | succ p ih =>
        intro v
        by_cases hv : G.degree v ^ k < n
        · have hsub : (stAt (p + 1) v).paths ⊆
              (G.neighborFinset v).biUnion fun w =>
                (stAt p w).paths.image fun L => L ++ [id v] := by
            intro L hL
            rcases (hpaths_iff (p + 1) hp v L).mp hL with ⟨vs, hvs, hlen, hlast, hall, rfl⟩
            let vs0 := vs.dropLast
            have hvs_eq : vs = vs0 ++ [v] := by
              rw [← hlast]; exact (List.dropLast_append_getLast hvs.ne_nil).symm
            have hlen0 : vs0.length = p + 1 := by
              have := congrArg List.length hvs_eq
              simp only [List.length_append, List.length_singleton] at this; omega
            have hvs0_ne : vs0 ≠ [] := by intro h; simp [h] at hlen0
            have hvs0 : IsSimplePathList G vs0 := by
              refine ⟨hvs0_ne, ?_, fun i hi => ?_⟩
              · have hnd := hvs.nodup; rw [hvs_eq, List.nodup_append] at hnd; exact hnd.1
              · have hadj := hvs.adj i (by omega)
                have ha : vs[i]'(by omega) = vs0[i]'(by omega) := by
                  simp only [hvs_eq]; rw [List.getElem_append_left (by omega)]
                have hb : vs[i + 1]'(by omega) = vs0[i + 1]'hi := by
                  simp only [hvs_eq]; rw [List.getElem_append_left hi]
                rwa [ha, hb] at hadj
            let w := vs0.getLast hvs0_ne
            have hvw : G.Adj v w := by
              have hadj := hvs.adj p (by omega)
              have ha : vs[p]'(by omega) = w := by
                simp only [hvs_eq]
                rw [List.getElem_append_left (by omega)]
                dsimp only [w]
                rw [List.getLast_eq_getElem]
                congr 1; omega
              have hb : vs[p + 1]'(by omega) = v := by
                simp only [hvs_eq]; rw [List.getElem_append_right (by omega)]; simp [hlen0]
              rw [ha, hb] at hadj; exact hadj.symm
            rw [Finset.mem_biUnion]
            refine ⟨w, (G.mem_neighborFinset _ _).mpr hvw,
              Finset.mem_image.mpr ⟨vs0.map id, ?_, by simp [hvs_eq]⟩⟩
            exact (hpaths_iff p (by omega) w (vs0.map id)).mpr
              ⟨vs0, hvs0, hlen0, rfl,
                fun u hu => hall u (by rw [hvs_eq]; exact List.mem_append_left _ hu), rfl⟩
          have hdeg_le : (G.neighborFinset v).card ≤ lightDegCap k n := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact (le_lightDegCap_iff (by omega) hn1).mpr hv
          calc (stAt (p + 1) v).paths.card
              ≤ ((G.neighborFinset v).biUnion fun w =>
                  (stAt p w).paths.image fun L => L ++ [id v]).card := Finset.card_le_card hsub
            _ ≤ ∑ w ∈ G.neighborFinset v, ((stAt p w).paths.image fun L => L ++ [id v]).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ G.neighborFinset v, (lightDegCap k n) ^ p :=
                Finset.sum_le_sum fun w _ => Finset.card_image_le.trans (ih (by omega) w)
            _ = (G.neighborFinset v).card * (lightDegCap k n) ^ p := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ lightDegCap k n * (lightDegCap k n) ^ p := Nat.mul_le_mul_right _ hdeg_le
            _ = (lightDegCap k n) ^ (p + 1) := by rw [pow_succ']
        · have hemp : (stAt (p + 1) v).paths = ∅ := by
            ext L
            simp only [Finset.notMem_empty, iff_false]
            intro hL
            rcases (hpaths_iff (p + 1) hp v L).mp hL with ⟨vs, hvs, _, hlast, hall, _⟩
            exact hv (hall v (hlast ▸ List.getLast_mem hvs.ne_nil))
          rw [hemp, Finset.card_empty]
          exact Nat.zero_le _
    -- Evaluate `lightFloodProtocol` via `phasedStreamProtocol_run`.
    have hrun : ∀ v,
        (lightFloodProtocol k B n).run G degInfo (lightFloodRounds k n) v = stAt k v := by
      intro v
      unfold lightFloodProtocol lightFloodRounds
      rw [BroadcastProtocol.comapInput_run]
      have hcomp : initLightFloodState k n ∘ degInfo = initSt := by
        funext w; rfl
      rw [hcomp]
      refine phasedStreamProtocol_run G (fun p => (lightDegCap k n) ^ p) (fun p => p + 1)
        (fun st => st.myId) prep upd hId_upd initSt hid k (fun _ _ => by omega) ?_ ?_ v
      · intro p hp u
        dsimp only [prep]
        split_ifs
        · rw [Finset.length_toList]; exact hpaths_card p hp u
        · exact Nat.zero_le _
      · intro p hp u lst hlst
        dsimp only [prep] at hlst
        split_ifs at hlst
        · rw [Finset.mem_toList] at hlst
          rcases (hpaths_iff p hp u lst).mp hlst with ⟨vs, _, hlen, _, _, rfl⟩
          simp [hlen]
        · simp at hlst
    -- No vertex rejects before the final phase `k - 1`.
    have hrej_before : ∀ p < k, ∀ v, (stAt p v).rejected = false := by
      intro p hp
      induction p with
      | zero => intro v; simp [stAt, evalPhases_zero, initSt]
      | succ p ih =>
        intro v
        rw [show stAt (p + 1) v = upd p (stAt p v) _ from evalPhases_succ _ _ _ _ _ p v]
        dsimp only [upd]
        split_ifs <;> exact ih (by omega) v
    -- Characterize `(stAt k v).rejected = true`.
    have hrej_final : ∀ v, (stAt k v).rejected = true ↔
        G.degree v ^ k < n ∧
        ∃ u1 ∈ G.neighborFinset v, ∃ u2 ∈ G.neighborFinset v,
          ∃ L1 ∈ (stAt (k - 1) u1).paths, ∃ L2 ∈ (stAt (k - 1) u2).paths,
            ∃ wId : Fin B, L1.head? = some wId ∧ L2.head? = some wId ∧
              id v ∉ L1 ∧ id v ∉ L2 ∧ ∀ x ∈ L1, x ∈ L2 → x = wId := by
      intro v
      have hk_eq : k = (k - 1) + 1 := by omega
      have hst_k : stAt k v = upd (k - 1) (stAt (k - 1) v)
          ((G.neighborFinset v).biUnion fun w =>
            (prep (k - 1) (stAt (k - 1) w)).toFinset.image fun lst =>
              ((stAt (k - 1) w).myId, lst)) := by
        conv_lhs => rw [hk_eq]
        exact evalPhases_succ _ _ _ _ _ (k - 1) v
      rw [hst_k]
      dsimp only [upd]
      rw [(hstatic (k - 1) v).1, (hstatic (k - 1) v).2, hrej_before (k - 1) (by omega) v]
      have hnotlt : ¬ (k - 1) + 1 < k := by omega
      by_cases hv : G.degree v ^ k < n
      · simp only [hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotlt,
          Bool.false_or, true_and, detectsCycleFromPaths, decide_eq_true_eq,
          Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨⟨s1, L1⟩, ⟨u1, hu1, L1', hL1', hEq1⟩, ⟨s2, L2⟩, ⟨u2, hu2, L2', hL2', hEq2⟩,
            wId, hhd1, hhd2, hv1, hv2, hint⟩
          rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
          dsimp only [prep] at hL1' hL2'
          split_ifs at hL1' hL2'
          · rw [Finset.mem_toList] at hL1' hL2'
            exact ⟨u1, hu1, u2, hu2, L1', hL1', L2', hL2', wId, hhd1, hhd2, hv1, hv2, hint⟩
          · simp at hL2'
          · simp at hL1'
          · simp at hL1'
        · rintro ⟨u1, hu1, u2, hu2, L1, hL1, L2, hL2, wId, hhd1, hhd2, hv1, hv2, hint⟩
          have hu1_light : G.degree u1 ^ k < n := by
            rcases (hpaths_iff (k - 1) (by omega) u1 L1).mp hL1 with ⟨vs, hvs, _, hlast, hall, _⟩
            exact hall u1 (hlast ▸ List.getLast_mem hvs.ne_nil)
          have hu2_light : G.degree u2 ^ k < n := by
            rcases (hpaths_iff (k - 1) (by omega) u2 L2).mp hL2 with ⟨vs, hvs, _, hlast, hall, _⟩
            exact hall u2 (hlast ▸ List.getLast_mem hvs.ne_nil)
          refine ⟨(id u1, L1), ⟨u1, hu1, L1, ?_, Prod.ext (hstatic (k - 1) u1).1 rfl⟩,
            (id u2, L2), ⟨u2, hu2, L2, ?_, Prod.ext (hstatic (k - 1) u2).1 rfl⟩,
            wId, hhd1, hhd2, hv1, hv2, hint⟩
          · dsimp only [prep]; rw [(hstatic (k - 1) u1).2]
            simp only [hu1_light, decide_true, ↓reduceIte, Finset.mem_toList]; exact hL1
          · dsimp only [prep]; rw [(hstatic (k - 1) u2).2]
            simp only [hu2_light, decide_true, ↓reduceIte, Finset.mem_toList]; exact hL2
      · simp [hv, hrej_before (k - 1) (by omega) v]
    -- Conclude the iff!
    simp only [hrun]
    constructor
    · rintro ⟨f, hflight⟩
      obtain ⟨P₁, P₂, hP₁, hP₂, hlen₁, hlen₂, hhd₁, hhd₂, hadj₁, hadj₂, hv₁, hv₂, hinter,
        hrg₁, hrg₂, hrgv⟩ := exists_two_paths_of_cycleGraph_copy hk f ⟨0, by omega⟩
      let w : V := f ⟨0, by omega⟩
      let v : V := f (⟨0, by omega⟩ + ⟨k, by omega⟩)
      have hall_light : ∀ x ∈ Set.range f, G.degree x ^ k < n := by
        rintro x ⟨i, rfl⟩
        have hlt := hflight i
        rw [hn] at hlt
        exact (nat_lt_rpow_inv_iff (by omega)).mp hlt
      have hL1 : P₁.map id ∈ (stAt (k - 1) (P₁.getLast hP₁.ne_nil)).paths :=
        (hpaths_iff (k - 1) (by omega) _ _).mpr
          ⟨P₁, hP₁, by omega, rfl, fun u hu => hall_light u (hrg₁ u hu), rfl⟩
      have hL2 : P₂.map id ∈ (stAt (k - 1) (P₂.getLast hP₂.ne_nil)).paths :=
        (hpaths_iff (k - 1) (by omega) _ _).mpr
          ⟨P₂, hP₂, by omega, rfl, fun u hu => hall_light u (hrg₂ u hu), rfl⟩
      refine ⟨v, (hrej_final v).mpr ⟨hall_light v hrgv,
        P₁.getLast hP₁.ne_nil, (G.mem_neighborFinset _ _).mpr hadj₁.symm,
        P₂.getLast hP₂.ne_nil, (G.mem_neighborFinset _ _).mpr hadj₂.symm,
        P₁.map id, hL1, P₂.map id, hL2, id w, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [List.head?_map, List.head?_eq_some_head hP₁.ne_nil, hhd₁]; rfl
      · rw [List.head?_map, List.head?_eq_some_head hP₂.ne_nil, hhd₂]; rfl
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨u, hu, huEq⟩
        have huv : u = v := hid huEq
        rw [huv] at hu; exact hv₁ hu
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨u, hu, huEq⟩
        have huv : u = v := hid huEq
        rw [huv] at hu; exact hv₂ hu
      · intro x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨b, hb, hEq⟩
        have hab : b = a := hid hEq; subst hab
        exact congrArg id (hinter b ha hb)
    · rintro ⟨v, hv⟩
      rcases (hrej_final v).mp hv with ⟨hv_light, u1, hu1, u2, hu2, L1, hL1, L2, hL2,
        wId, hhd1, hhd2, hv1, hv2, hint⟩
      rcases (hpaths_iff (k - 1) (by omega) u1 L1).mp hL1 with ⟨P₁, hP₁, hlen₁, hlast₁, hall₁, rfl⟩
      rcases (hpaths_iff (k - 1) (by omega) u2 L2).mp hL2 with ⟨P₂, hP₂, hlen₂, hlast₂, hall₂, rfl⟩
      rw [List.head?_map, List.head?_eq_some_head hP₁.ne_nil] at hhd1
      rw [List.head?_map, List.head?_eq_some_head hP₂.ne_nil] at hhd2
      have hhd_eq : P₁.head hP₁.ne_nil = P₂.head hP₂.ne_nil :=
        hid ((Option.some.inj hhd1).trans (Option.some.inj hhd2).symm)
      let w := P₁.head hP₁.ne_nil
      have hwId : id w = wId := Option.some.inj hhd1
      obtain ⟨f, hf_mem, _⟩ := exists_cycleGraph_copy_of_two_paths hk hP₁ hP₂
        (by omega) (by omega) rfl hhd_eq.symm
        (hlast₁.symm ▸ ((G.mem_neighborFinset _ _).mp hu1).symm)
        (hlast₂.symm ▸ ((G.mem_neighborFinset _ _).mp hu2).symm)
        (fun h => hv1 (List.mem_map_of_mem h))
        (fun h => hv2 (List.mem_map_of_mem h))
        (fun x hx1 hx2 => hid ((hint (id x) (List.mem_map_of_mem hx1)
          (List.mem_map_of_mem hx2)).trans hwId.symm))
      refine ⟨f, fun i => ?_⟩
      rw [hn]
      refine (nat_lt_rpow_inv_iff (by omega)).mpr ?_
      rcases hf_mem i with h | h | h
      · rw [h]; exact hv_light
      · exact hall₁ _ h
      · exact hall₂ _ h
  · -- Empty graph (`IsEmpty V`): both sides are `False`.
    constructor
    · rintro ⟨f, _⟩; exact hEmpty.elim (f ⟨0, by omega⟩)
    · rintro ⟨v, _⟩; exact hEmpty.elim v

/-- Lemma 2 (`lem:complexity-light-cycles`, `main.tex:205-207`): for every `k ≥ 2`, `n`-vertex
graph `G`, and injective ID assignment `id : V → Fin B`, `lightCycleProtocol k B n` detects
whether `G` contains a light `2k`-cycle in `lightCycleRounds k n ≤ (k^2 + 2) * n^{1 - 1/k}`
Broadcast CONGEST rounds. -/
theorem lightCycleProtocol_correct {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k B n : ℕ} (hk : 2 ≤ k) (hn : Fintype.card V = n)
    (id : V → Fin B) (hid : Function.Injective id) :
    HasLightCycle G k ↔
      ∃ v : V, (lightCycleProtocol k B n).run G id (lightCycleRounds k n) v = Decision.reject := by
  have hrun : ∀ v : V, (lightCycleProtocol k B n).run G id (lightCycleRounds k n) v =
      Decision.reject ↔
      ((lightFloodProtocol k B n).run G
        (fun u =>
          { myId := id u, myDeg := G.degree u, nbrIds := (G.neighborFinset u).image id,
            nbrInfo := (G.neighborFinset u).image fun w => (id w, G.degree w) })
        (lightFloodRounds k n) v).rejected = true := by
    intro v
    unfold lightCycleProtocol lightCycleRounds
    rw [mapMsg_run _ _ _ CongestMsg.decode_encode, BroadcastProtocol.mapOutput_run,
      seqSameMsg_run, show (degreeExchangeProtocol B n).run G id 2 = fun u =>
        { myId := id u, myDeg := G.degree u, nbrIds := (G.neighborFinset u).image id,
          nbrInfo := (G.neighborFinset u).image fun w => (id w, G.degree w) } by
        funext u; exact degreeExchangeProtocol_run G hn id hid u]
    cases ((lightFloodProtocol k B n).run G _ (lightFloodRounds k n) v).rejected <;> simp
  simpa only [hrun] using lightFloodProtocol_correct G hk hn id hid

/-! ### Facts 2 & 3: Single-Source Monien-Filtered Flooding -/

/-- `G` contains a `2k`-cycle passing through vertex `v`. -/
def HasCycleThrough {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V) : Prop :=
  ∃ f : SimpleGraph.Copy (cycleGraph (2 * k)) G, v ∈ Set.range f

/-- Local state for single-source Monien-filtered flooding (Facts 2 & 3). -/
structure SingleSourceState (B : ℕ) where
  /-- Node's own identifier. -/
  myId : Fin B
  /-- Filtered `(p + 1)`-vertex ID-paths from `sourceId` to `myId` forwarded in phase `p`. -/
  paths : Finset (List (Fin B))
  /-- Rejection latch set after phase `k - 1` if a `2k`-cycle through `sourceId` is detected. -/
  rejected : Bool

/-- Round count of single-source Monien-filtered flooding (Fact 3, `main.tex:272`):
`∑_{p = 0}^{k - 1} (p + 1) * Nat.choose (2 * k) p`. -/
def singleSourceRounds (k : ℕ) : ℕ :=
  phasedStreamRounds (fun p => Nat.choose (2 * k) p) (fun p => p + 1) k

/-- Fact 3 arithmetic bound (`fact:cycle-through-one-vertex`, `main.tex:272`):
for every `k ≥ 2`, `∑_{p = 0}^{k - 1} (p + 1) * C(2k, p) < k * 2 ^ (2 * k)`. -/
theorem singleSourceRounds_lt {k : ℕ} (hk : 2 ≤ k) :
    singleSourceRounds k < k * 2 ^ (2 * k) := by
  rw [singleSourceRounds, phasedStreamRounds_eq]
  have hle : ∑ p ∈ Finset.range k, Nat.choose (2 * k) p * (p + 1) ≤
      k * ∑ p ∈ Finset.range k, Nat.choose (2 * k) p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpk : p < k := Finset.mem_range.mp hp
    rw [Nat.mul_comm k (Nat.choose (2 * k) p)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hlt_sum : ∑ p ∈ Finset.range k, Nat.choose (2 * k) p <
      ∑ p ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) p := by
    have hsub : Finset.range k ⊆ Finset.range (2 * k + 1) :=
      Finset.range_mono (by omega)
    have hmem : 2 * k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hnot : 2 * k ∉ Finset.range k := by simp; omega
    have hpos : 0 < Nat.choose (2 * k) (2 * k) := by simp
    exact Finset.sum_lt_sum_of_subset hsub hmem hnot hpos (fun _ _ _ => Nat.zero_le _)
  rw [Nat.sum_range_choose] at hlt_sum
  calc ∑ p ∈ Finset.range k, Nat.choose (2 * k) p * (p + 1)
      ≤ k * ∑ p ∈ Finset.range k, Nat.choose (2 * k) p := hle
    _ < k * 2 ^ (2 * k) := Nat.mul_lt_mul_of_pos_left hlt_sum (by omega)

private def initSingleSourceState {B : ℕ} (sourceId myId : Fin B) : SingleSourceState B :=
  { myId := myId
    paths := if myId = sourceId then {[myId]} else ∅
    rejected := false }

/-- Single-source Monien-filtered flooding protocol detecting a `2k`-cycle through `sourceId`
(Section 2.4.2, Facts 2 & 3, `main.tex:259-273`). -/
noncomputable def singleSourceCycleProtocol (k B n : ℕ) (sourceId : Fin B) :
    BroadcastProtocol (Fin B) (PhasedState B (SingleSourceState B) k)
      (BitVec (congestBitWidth B n)) Decision :=
  let raw :=
    ((phasedStreamProtocol B n (SingleSourceState B)
      (fun p => Nat.choose (2 * k) p) (fun p => p + 1)
      (fun st => st.myId)
      (fun _ st => st.paths.toList)
      (fun p st rec =>
        if p + 1 < k then
          let received := (rec.filter fun q => st.myId ∉ q.2).image Prod.snd
          let filtered := repFilterPaths (p + 1) (2 * k - (p + 1)) received
          { st with paths := filtered.image fun L => L ++ [st.myId] }
        else
          { st with rejected := st.rejected || detectsCycleFromPaths st.myId rec })
      k).comapInput (initSingleSourceState sourceId)).mapOutput fun st =>
      if st.rejected then Decision.reject else Decision.accept
  mapMsg raw CongestMsg.encode CongestMsg.decode

/-- Fact 2 (`fact:not-many-paths`, `main.tex:265-267`): at every phase `p ∈ {0, …, k - 1}`, the
filtered family of `(p + 1)`-vertex paths forwarded by any node `u` has cardinality at most
`Nat.choose (2 * k) p`. -/
theorem singleSourceCycle_forward_card_le {B : ℕ} {k p : ℕ} (hp : p < k)
    (received : Finset (List (Fin B))) (myId : Fin B) :
    ((repFilterPaths p (2 * k - p) received).image fun L => L ++ [myId]).card ≤
      Nat.choose (2 * k) p := by
  refine Finset.card_image_le.trans ?_
  have h := repFilterPaths_card_le p (2 * k - p) received
  have hadd : p + (2 * k - p) = 2 * k := by omega
  rwa [hadd] at h

/-- Fact 3 (`fact:cycle-through-one-vertex`, `main.tex:271-273`): for every `k ≥ 2`, finite
`n`-vertex graph `G`, injective ID assignment `id : V → Fin B`, and source vertex `v₀ : V`,
`singleSourceCycleProtocol k B n (id v₀)` detects `HasCycleThrough G k v₀` in
`singleSourceRounds k < k * 2 ^ (2 * k)` Broadcast CONGEST rounds. -/
theorem singleSourceCycleProtocol_correct {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k B n : ℕ} (hk : 2 ≤ k)
    (id : V → Fin B) (hid : Function.Injective id) (v₀ : V) :
    HasCycleThrough G k v₀ ↔
      ∃ u : V, (singleSourceCycleProtocol k B n (id v₀)).run G id (singleSourceRounds k) u =
        Decision.reject := by
  classical
  let initSt : V → SingleSourceState B := fun u =>
    { myId := id u
      paths := if id u = id v₀ then {[id u]} else ∅
      rejected := false }
  let prep : ℕ → SingleSourceState B → List (List (Fin B)) :=
    fun _ st => st.paths.toList
  let upd : ℕ → SingleSourceState B → Finset (Fin B × List (Fin B)) → SingleSourceState B :=
    fun p st rec =>
      if p + 1 < k then
        let received := (rec.filter fun q => st.myId ∉ q.2).image Prod.snd
        let filtered := repFilterPaths (p + 1) (2 * k - (p + 1)) received
        { st with paths := filtered.image fun L => L ++ [st.myId] }
      else
        { st with rejected := st.rejected || detectsCycleFromPaths st.myId rec }
  let stAt : ℕ → V → SingleSourceState B :=
    evalPhases G (fun st => st.myId) prep upd initSt
  have hId_upd : ∀ p s rec, (upd p s rec).myId = s.myId := by
    intro p s rec; dsimp only [upd]; split_ifs <;> rfl
  have hmyId : ∀ p u, (stAt p u).myId = id u := fun p u =>
    evalPhases_getId G (fun st => st.myId) prep upd hId_upd initSt p u
  -- Soundness & cardinality invariant on `(stAt p u).paths` for `p < k`.
  have hsound_card : ∀ p < k, ∀ u,
      (stAt p u).paths.card ≤ Nat.choose (2 * k) p ∧
      ∀ L ∈ (stAt p u).paths,
        ∃ vs : List V, ∃ hvs : IsSimplePathList G vs,
          vs.length = p + 1 ∧ vs.head hvs.ne_nil = v₀ ∧ vs.getLast hvs.ne_nil = u ∧
          vs.map id = L := by
    intro p hp
    induction p with
    | zero =>
      intro u
      simp only [stAt, evalPhases_zero, initSt, Nat.choose_zero_right]
      by_cases hu : id u = id v₀
      · have huv : u = v₀ := hid hu; subst huv
        refine ⟨by simp, fun L hL => ?_⟩
        simp only [↓reduceIte, Finset.mem_singleton] at hL; subst hL
        exact ⟨[u], ⟨by simp, by simp, fun _ hi => by simp at hi⟩, rfl, rfl, rfl, rfl⟩
      · simp [hu]
    | succ p ih =>
      intro u
      have hlt : p + 1 < k := hp
      rw [show stAt (p + 1) u = upd p (stAt p u) _ from evalPhases_succ _ _ _ _ _ p u]
      dsimp only [upd]
      simp only [hlt, ↓reduceIte, hmyId p u]
      refine ⟨singleSourceCycle_forward_card_le hp _ _, ?_⟩
      intro L hL
      rcases Finset.mem_image.mp hL with ⟨L0, hL0f, rfl⟩
      have hL0r := repFilterPaths_subset (p + 1) (2 * k - (p + 1)) _ hL0f
      rcases Finset.mem_image.mp hL0r with ⟨⟨sid, L0'⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hrec, huNot⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
        SimpleGraph.mem_neighborFinset, prep, Finset.mem_toList] at hrec
      rcases hrec with ⟨w, huw, L0'', hL0'', hEq⟩
      rcases Prod.mk.inj hEq with ⟨_, rfl⟩
      rcases (ih (by omega) w).2 L0'' hL0'' with ⟨vs0, hvs0, hlen0, hhd0, hlast0, hmap0⟩
      have hu_not_vs0 : u ∉ vs0 := fun h => huNot (hmap0 ▸ List.mem_map_of_mem h)
      have hvs : IsSimplePathList G (vs0 ++ [u]) := by
        refine ⟨by simp, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hvs0.nodup, List.nodup_singleton u, fun a ha b hb hEq => ?_⟩
          rw [List.mem_singleton] at hb; subst hb; subst hEq; exact hu_not_vs0 ha
        · intro i hi
          have hlen_app : (vs0 ++ [u]).length = p + 2 := by simp [hlen0]
          by_cases hi1 : i + 1 < vs0.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
            exact hvs0.adj i hi1
          · have hi_eq : i = vs0.length - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h1 : vs0[i]'(by omega) = w := by
              rw [← hlast0, List.getLast_eq_getElem]; congr 1
            have h2 : ([u])[i + 1 - vs0.length]'(by simp; omega) = u := by simp
            rw [h1, h2]; exact huw.symm
      refine ⟨vs0 ++ [u], hvs, by simp [hlen0], ?_, by simp, by simp [hmap0]⟩
      rw [List.head_append_of_ne_nil hvs0.ne_nil, hhd0]
  -- Representative completeness invariant for `p < k`:
  -- every `(p + 1)`-vertex simple path `P` from `v₀` to `u` avoiding `X` (`|X| ≤ 2k - (p + 1)`)
  -- is represented by some `L ∈ (stAt p u).paths` disjoint from `X`!
  have hrep : ∀ p < k, ∀ (u : V) (P : List V) (hP : IsSimplePathList G P),
      P.length = p + 1 → P.head hP.ne_nil = v₀ → P.getLast hP.ne_nil = u →
      ∀ X : Finset (Fin B), X.card ≤ 2 * k - (p + 1) →
        Disjoint (P.map id).toFinset X →
        ∃ L ∈ (stAt p u).paths, Disjoint L.toFinset X := by
    intro p hp
    induction p with
    | zero =>
      intro u P hP hlen hhd hlast X _ hdisj
      have hP_eq : P = [v₀] := by
        cases P with
        | nil => simp at hlen
        | cons a t =>
          cases t with
          | nil => simp only [List.head_cons] at hhd; rw [hhd]
          | cons _ _ => simp at hlen
      have huv : u = v₀ := by rw [← hlast]; simp [hP_eq]
      subst huv
      refine ⟨[id u], ?_, by simpa [hP_eq] using hdisj⟩
      simp [stAt, evalPhases_zero, initSt]
    | succ p ih =>
      intro u P hP hlen hhd hlast X hX hdisj
      let P0 := P.dropLast
      have hP_eq : P = P0 ++ [u] := by
        rw [← hlast]; exact (List.dropLast_append_getLast hP.ne_nil).symm
      have hlen0 : P0.length = p + 1 := by
        have := congrArg List.length hP_eq
        simp only [List.length_append, List.length_singleton] at this; omega
      have hP0_ne : P0 ≠ [] := by intro h; simp [h] at hlen0
      have hP0_nd : P0.Nodup := by
        have hnd := hP.nodup; rw [hP_eq, List.nodup_append] at hnd; exact hnd.1
      have hu_not_P0 : u ∉ P0 := by
        have hnd := hP.nodup; rw [hP_eq, List.nodup_append] at hnd
        intro hmem; exact hnd.2.2 u hmem u (List.mem_singleton_self u) rfl
      have hP0 : IsSimplePathList G P0 := by
        refine ⟨hP0_ne, hP0_nd, fun i hi => ?_⟩
        have hadj := hP.adj i (by omega)
        have ha : P[i]'(by omega) = P0[i]'(by omega) := by
          simp only [hP_eq]; rw [List.getElem_append_left (by omega)]
        have hb : P[i + 1]'(by omega) = P0[i + 1]'hi := by
          simp only [hP_eq]; rw [List.getElem_append_left hi]
        rwa [ha, hb] at hadj
      let w := P0.getLast hP0_ne
      have huw : G.Adj u w := by
        have hadj := hP.adj p (by omega)
        have ha : P[p]'(by omega) = w := by
          simp only [hP_eq]
          rw [List.getElem_append_left (by omega)]
          dsimp only [w]
          rw [List.getLast_eq_getElem]
          congr 1; omega
        have hb : P[p + 1]'(by omega) = u := by
          simp only [hP_eq]; rw [List.getElem_append_right (by omega)]; simp [hlen0]
        rw [ha, hb] at hadj; exact hadj.symm
      have hhd0 : P0.head hP0_ne = v₀ := by
        rw [← hhd]
        simp only [hP_eq, List.head_append_of_ne_nil hP0_ne]
      have hu_not_X : id u ∉ X := by
        have huP : id u ∈ (P.map id).toFinset := by
          rw [List.mem_toFinset, hP_eq]; simp
        exact Finset.disjoint_left.mp hdisj huP
      let X' : Finset (Fin B) := insert (id u) X
      have hX'card : X'.card ≤ 2 * k - (p + 1) := by
        have := Finset.card_insert_le (id u) X
        dsimp only [X']
        omega
      have hdisj0 : Disjoint (P0.map id).toFinset X' := by
        rw [Finset.disjoint_right]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxX
        · rw [List.mem_toFinset]
          intro hmem
          rcases List.mem_map.mp hmem with ⟨a, ha, haEq⟩
          exact hu_not_P0 (hid haEq ▸ ha)
        · intro hmem
          have hxP : x ∈ (P.map id).toFinset := by
            rw [List.mem_toFinset] at hmem ⊢
            rw [hP_eq, List.map_append]; exact List.mem_append_left _ hmem
          exact Finset.disjoint_left.mp hdisj hxP hxX
      obtain ⟨L0, hL0, hL0X'⟩ := ih (by omega) w P0 hP0 hlen0 hhd0 rfl X' hX'card hdisj0
      have hu_not_L0 : id u ∉ L0 := fun h =>
        Finset.disjoint_left.mp hL0X' (List.mem_toFinset.mpr h) (Finset.mem_insert_self _ _)
      -- Show `L0` belongs to `received` at node `u` in phase `p`.
      rw [show stAt (p + 1) u = upd p (stAt p u) _ from evalPhases_succ _ _ _ _ _ p u]
      dsimp only [upd]
      simp only [hp, ↓reduceIte, hmyId p u]
      let recU := (G.neighborFinset u).biUnion fun z =>
        (prep p (stAt p z)).toFinset.image fun lst => ((stAt p z).myId, lst)
      let recvSet := (recU.filter fun q => id u ∉ q.2).image Prod.snd
      have hL0_recv : L0 ∈ recvSet := by
        rw [Finset.mem_image]
        refine ⟨(id w, L0), Finset.mem_filter.mpr ⟨?_, hu_not_L0⟩, rfl⟩
        rw [Finset.mem_biUnion]
        refine ⟨w, (G.mem_neighborFinset _ _).mpr huw,
          Finset.mem_image.mpr ⟨L0, ?_, by rw [hmyId p w]⟩⟩
        simp [prep, hL0]
      have hrecv_card : ∀ L ∈ recvSet, L.toFinset.card ≤ p + 1 := by
        intro L hL
        rcases Finset.mem_image.mp hL with ⟨⟨_, L'⟩, hmem, rfl⟩
        have hrec := (Finset.mem_filter.mp hmem).1
        simp only [recU, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, prep,
          Finset.mem_toList] at hrec
        rcases hrec with ⟨z, _, L'', hL'', hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, rfl⟩
        rcases (hsound_card p (by omega) z).2 L'' hL'' with ⟨vs, _, hlenv, _, _, rfl⟩
        exact (List.toFinset_card_le _).trans (by simp [hlenv])
      obtain ⟨L0', hL0'f, hL0'X'⟩ :=
        repFilterPaths_exists_disjoint hrecv_card hX'card hL0_recv hL0X'
      refine ⟨L0' ++ [id u], Finset.mem_image_of_mem _ hL0'f, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx
      rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx0 | rfl
      · exact fun hxX =>
          Finset.disjoint_left.mp hL0'X' (List.mem_toFinset.mpr hx0) (Finset.mem_insert_of_mem hxX)
      · exact hu_not_X
  -- Evaluate `singleSourceCycleProtocol` via `phasedStreamProtocol_run`.
  have hrun : ∀ u, (singleSourceCycleProtocol k B n (id v₀)).run G id (singleSourceRounds k) u =
      if (stAt k u).rejected then Decision.reject else Decision.accept := by
    intro u
    unfold singleSourceCycleProtocol singleSourceRounds
    rw [mapMsg_run _ _ _ CongestMsg.decode_encode, BroadcastProtocol.mapOutput_run,
      BroadcastProtocol.comapInput_run]
    have hcomp : initSingleSourceState (id v₀) ∘ id = initSt := by
      funext w; rfl
    rw [hcomp]
    have hph := phasedStreamProtocol_run (n := n) G
      (fun p => Nat.choose (2 * k) p) (fun p => p + 1)
      (fun st => st.myId) prep upd hId_upd initSt hid k (fun _ _ => by omega)
      (fun p hp w => by dsimp only [prep]; rw [Finset.length_toList]; exact (hsound_card p hp w).1)
      (fun p hp w lst hlst => by
        dsimp only [prep] at hlst; rw [Finset.mem_toList] at hlst
        rcases (hsound_card p hp w).2 lst hlst with ⟨vs, _, hlen, _, _, rfl⟩
        simp [hlen]) u
    rw [hph]
  have hrej_before : ∀ p < k, ∀ u, (stAt p u).rejected = false := by
    intro p hp
    induction p with
    | zero => intro u; simp [stAt, evalPhases_zero, initSt]
    | succ p ih =>
      intro u
      rw [show stAt (p + 1) u = upd p (stAt p u) _ from evalPhases_succ _ _ _ _ _ p u]
      dsimp only [upd]
      simp only [hp, ↓reduceIte]
      exact ih (by omega) u
  have hrej_final : ∀ u, (stAt k u).rejected = true ↔
      ∃ w1 ∈ G.neighborFinset u, ∃ w2 ∈ G.neighborFinset u,
        ∃ L1 ∈ (stAt (k - 1) w1).paths, ∃ L2 ∈ (stAt (k - 1) w2).paths,
          ∃ wId : Fin B, L1.head? = some wId ∧ L2.head? = some wId ∧
            id u ∉ L1 ∧ id u ∉ L2 ∧ ∀ x ∈ L1, x ∈ L2 → x = wId := by
    intro u
    have hk_eq : k = (k - 1) + 1 := by omega
    have hst_k : stAt k u = upd (k - 1) (stAt (k - 1) u)
        ((G.neighborFinset u).biUnion fun w =>
          (prep (k - 1) (stAt (k - 1) w)).toFinset.image fun lst =>
            ((stAt (k - 1) w).myId, lst)) := by
      conv_lhs => rw [hk_eq]
      exact evalPhases_succ _ _ _ _ _ (k - 1) u
    rw [hst_k]
    dsimp only [upd]
    have hnotlt : ¬ (k - 1) + 1 < k := by omega
    simp only [hnotlt, ↓reduceIte, hmyId (k - 1) u, hrej_before (k - 1) (by omega) u]
    simp only [Bool.false_or, detectsCycleFromPaths, decide_eq_true_eq,
      Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, prep, Finset.mem_toList]
    constructor
    · rintro ⟨⟨s1, L1⟩, ⟨w1, hw1, L1', hL1', hEq1⟩, ⟨s2, L2⟩, ⟨w2, hw2, L2', hL2', hEq2⟩,
        wId, hhd1, hhd2, hu1, hu2, hint⟩
      rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact ⟨w1, hw1, w2, hw2, L1', hL1', L2', hL2', wId, hhd1, hhd2, hu1, hu2, hint⟩
    · rintro ⟨w1, hw1, w2, hw2, L1, hL1, L2, hL2, wId, hhd1, hhd2, hu1, hu2, hint⟩
      exact ⟨(id w1, L1), ⟨w1, hw1, L1, hL1, Prod.ext (hmyId (k - 1) w1) rfl⟩,
        (id w2, L2), ⟨w2, hw2, L2, hL2, Prod.ext (hmyId (k - 1) w2) rfl⟩,
        wId, hhd1, hhd2, hu1, hu2, hint⟩
  have hrun_rej : ∀ u, (singleSourceCycleProtocol k B n (id v₀)).run G id (singleSourceRounds k) u =
      Decision.reject ↔ (stAt k u).rejected = true := by
    intro u; rw [hrun u]; cases (stAt k u).rejected <;> simp
  simp only [hrun_rej]
  constructor
  · -- Completeness: `HasCycleThrough G k v₀ → ∃ u, (stAt k u).rejected = true`.
    rintro ⟨f, j₀, rfl⟩
    obtain ⟨P₁, P₂, hP₁, hP₂, hlen₁, hlen₂, hhd₁, hhd₂, hadj₁, hadj₂, hv₁, hv₂, hinter, _, _, _⟩ :=
      exists_two_paths_of_cycleGraph_copy hk f j₀
    let v : V := f (j₀ + ⟨k, by omega⟩)
    let w1 := P₁.getLast hP₁.ne_nil
    let w2 := P₂.getLast hP₂.ne_nil
    -- Step 1: replace `P₁` by a representative `L1 ∈ (stAt (k - 1) w1).paths` avoiding `X1`.
    let X1 : Finset (Fin B) := insert (id v) (P₂.tail.map id).toFinset
    have hX1_card : X1.card ≤ 2 * k - ((k - 1) + 1) := by
      have h1 := Finset.card_insert_le (id v) (P₂.tail.map id).toFinset
      have h2 := List.toFinset_card_le (P₂.tail.map id)
      simp only [List.length_map, List.length_tail, hlen₂] at h2
      dsimp only [X1]
      omega
    have hP₂_cons : P₂ = f j₀ :: P₂.tail := by
      cases P₂ with
      | nil => exact absurd rfl hP₂.ne_nil
      | cons a t => simp only [List.head_cons] at hhd₂; simp [hhd₂]
    have hdisj1 : Disjoint (P₁.map id).toFinset X1 := by
      rw [Finset.disjoint_right]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · rw [List.mem_toFinset]; intro hm
        rcases List.mem_map.mp hm with ⟨a, ha, haEq⟩
        have hav : a = v := hid haEq
        rw [hav] at ha; exact hv₁ ha
      · rw [List.mem_toFinset] at hx2 ⊢
        rcases List.mem_map.mp hx2 with ⟨b, hb, rfl⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨a, ha, haEq⟩
        have hab : a = b := hid haEq; subst hab
        have hba : a = f j₀ := hinter a ha (List.mem_of_mem_tail hb)
        subst hba
        have hnd := hP₂.nodup; rw [hP₂_cons, List.nodup_cons] at hnd
        exact hnd.1 hb
    obtain ⟨L1, hL1, hL1X1⟩ :=
      hrep (k - 1) (by omega) w1 P₁ hP₁ (by omega) hhd₁ rfl X1 hX1_card hdisj1
    -- Step 2: replace `P₂` by a representative `L2 ∈ (stAt (k - 1) w2).paths` avoiding `X2`.
    rcases (hsound_card (k - 1) (by omega) w1).2 L1 hL1 with ⟨Q1, hQ1, hQ1len, hQ1hd, _, hQ1map⟩
    have hL1_head : L1.head? = some (id (f j₀)) := by
      rw [← hQ1map, List.head?_map, List.head?_eq_some_head hQ1.ne_nil, hQ1hd]; rfl
    have hL1_cons : L1 = id (f j₀) :: L1.tail := by
      cases L1 with
      | nil => simp at hL1_head
      | cons a t => simp only [List.head?_cons, Option.some.injEq] at hL1_head; simp [hL1_head]
    have hL1_nodup : L1.Nodup := by
      rw [← hQ1map]; exact hQ1.nodup.map hid
    let X2 : Finset (Fin B) := insert (id v) L1.tail.toFinset
    have hX2_card : X2.card ≤ 2 * k - ((k - 1) + 1) := by
      have h1 := Finset.card_insert_le (id v) L1.tail.toFinset
      have h2 := List.toFinset_card_le L1.tail
      have hL1_len : L1.length = k := by rw [← hQ1map, List.length_map]; omega
      simp only [List.length_tail, hL1_len] at h2
      dsimp only [X2]
      omega
    have hdisj2 : Disjoint (P₂.map id).toFinset X2 := by
      rw [Finset.disjoint_right]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxL1
      · rw [List.mem_toFinset]; intro hm
        rcases List.mem_map.mp hm with ⟨a, ha, haEq⟩
        have hav : a = v := hid haEq
        rw [hav] at ha; exact hv₂ ha
      · rw [List.mem_toFinset] at hxL1 ⊢
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
        rw [hP₂_cons, List.mem_cons] at hb
        rcases hb with rfl | hbt
        · rw [hL1_cons, List.nodup_cons] at hL1_nodup
          exact hL1_nodup.1 hxL1
        · exact Finset.disjoint_left.mp hL1X1
            (List.mem_toFinset.mpr (List.mem_of_mem_tail hxL1))
            (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hbt)))
    obtain ⟨L2, hL2, hL2X2⟩ :=
      hrep (k - 1) (by omega) w2 P₂ hP₂ (by omega) hhd₂ rfl X2 hX2_card hdisj2
    rcases (hsound_card (k - 1) (by omega) w2).2 L2 hL2 with ⟨Q2, hQ2, _, hQ2hd, _, hQ2map⟩
    have hL2_head : L2.head? = some (id (f j₀)) := by
      rw [← hQ2map, List.head?_map, List.head?_eq_some_head hQ2.ne_nil, hQ2hd]; rfl
    refine ⟨v, (hrej_final v).mpr ⟨w1, (G.mem_neighborFinset _ _).mpr hadj₁.symm,
      w2, (G.mem_neighborFinset _ _).mpr hadj₂.symm,
      L1, hL1, L2, hL2, id (f j₀), hL1_head, hL2_head, ?_, ?_, ?_⟩⟩
    · exact fun hm => Finset.disjoint_left.mp hL1X1 (List.mem_toFinset.mpr hm)
        (Finset.mem_insert_self _ _)
    · exact fun hm => Finset.disjoint_left.mp hL2X2 (List.mem_toFinset.mpr hm)
        (Finset.mem_insert_self _ _)
    · intro x hx1 hx2
      rw [hL1_cons, List.mem_cons] at hx1
      rcases hx1 with rfl | hx1t
      · rfl
      · exact absurd (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx1t))
          (Finset.disjoint_left.mp hL2X2 (List.mem_toFinset.mpr hx2))
  · -- Soundness: `(∃ u, (stAt k u).rejected = true) → HasCycleThrough G k v₀`.
    rintro ⟨u, hu⟩
    rcases (hrej_final u).mp hu with ⟨w1, hw1, w2, hw2, L1, hL1, L2, hL2,
      wId, hhd1, hhd2, hu1, hu2, hint⟩
    rcases (hsound_card (k - 1) (by omega) w1).2 L1 hL1 with ⟨P₁, hP₁, hlen₁, hhd₁, hlast₁, rfl⟩
    rcases (hsound_card (k - 1) (by omega) w2).2 L2 hL2 with ⟨P₂, hP₂, hlen₂, hhd₂, hlast₂, rfl⟩
    rw [List.head?_map, List.head?_eq_some_head hP₁.ne_nil, hhd₁] at hhd1
    have hwId : id v₀ = wId := Option.some.inj hhd1
    obtain ⟨f, _, hv₀_mem⟩ := exists_cycleGraph_copy_of_two_paths hk hP₁ hP₂
      (by omega) (by omega) hhd₁ hhd₂
      (hlast₁.symm ▸ ((G.mem_neighborFinset _ _).mp hw1).symm)
      (hlast₂.symm ▸ ((G.mem_neighborFinset _ _).mp hw2).symm)
      (fun h => hu1 (List.mem_map_of_mem h))
      (fun h => hu2 (List.mem_map_of_mem h))
      (fun x hx1 hx2 => hid ((hint (id x) (List.mem_map_of_mem hx1)
        (List.mem_map_of_mem hx2)).trans hwId.symm))
    exact ⟨f, hv₀_mem⟩

end Papers.arxiv_2412_11195
