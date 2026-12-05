module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.NP
public import PaperLib.Computability.Complexity.ThreeMinBisection
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Definitions and Claim 1 for 2-Switched RRP (Theorem 9)

Defines `twoSwitchedReduction`, the chain-edge and remainder-graph tracing primitives, and proves
**Claim 1** (`clm:2switchedRRP1`) of Kutner and Stewart (`arXiv:2401.13359`): every chain-edge in
`E_α` is necessarily a dynamic link in any witnessing configuration.

## Main definitions

* `Papers.arxiv_2401_13359.twoSwitchedReduction`: reduction from `ThreeMinBisection` to
  `RRP2Switched`.
* `Papers.arxiv_2401_13359.twoSwitchedPathFrom`: maximal simple path traced from a chain endpoint
  in the non-chain dynamic remainder graph `twoSwitchedNrem`.

## Main results

* `Papers.arxiv_2401_13359.claim_2switchedRRP1`: Claim 1 (`clm:2switchedRRP1`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Membership in `List.eraseDupsBy` implies membership in the original list. -/
theorem ts_mem_of_mem_eraseDupsBy {α : Type*} {r : α → α → Bool} {l : List α} {a : α}
    (h : a ∈ l.eraseDupsBy r) : a ∈ l :=
  (List.eraseDupsBy_sublist l).subset h

/-- An in-bounds `List.getD` element belongs to the list. -/
theorem ts_getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-! ### Construction of the 2-switched RRP instance from a 3-Min-Bisection instance -/

/-- Check well-formedness and 3-regularity of a `MinBisectionInstance` graph with even `n ≥ 2`. -/
@[expose]
def isValid3RegEven (G : Graph) : Bool :=
  decide G.vertices.Nodup &&
  (G.edges.all fun e => decide (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)) &&
  (G.vertices.all fun v =>
    ((G.vertices.filter fun u => G.adjBool v u).length == 3)) &&
  decide (2 ≤ G.distinctVertices.length) &&
  (G.distinctVertices.length % 2 == 0)

/-- Fixed YES-instance of `RRP2Switched H σ dμ Cμ`. -/
@[expose]
def twoSwitchedYes (H : PolyGraphFamily) : RRPInstance :=
  let G0 := H.firstGraphGe 2
  let nH := G0.vertices.length
  ⟨singleSwitchHybrid G0 2, 1 / (6 * (nH : ℚ) ^ 2), [], 0⟩

/-- Fixed NO-instance of `RRP2Switched H σ dμ Cμ`. -/
@[expose]
def twoSwitchedNo (H : PolyGraphFamily) : RRPInstance :=
  let G0 := H.firstGraphGe 2
  let nH := G0.vertices.length
  ⟨singleSwitchHybrid G0 2, 1 / (6 * (nH : ℚ) ^ 2), [⟨0, 1, 1⟩], 0⟩

/-- Chain-node indices for `x_i` (`-L/2 ≤ i ≤ L/2`, encoded by `j = i + L/2 ∈ {0, …, L}`). -/
@[expose]
def twoSwitchedX (n j : ℕ) : ℕ := n + j

/-- Chain-node indices for `y_i` (`-L/2 ≤ i ≤ L/2`, encoded by `j = i + L/2 ∈ {0, …, L}`). -/
@[expose]
def twoSwitchedY (n j : ℕ) : ℕ := n + (3 * n * n + 1) + j

/-- The chain-edges `E_α` of weight `α = 24 n^6` (Figure `fig:Dprime0`). -/
@[expose]
def twoSwitchedEAlpha (n : ℕ) : List Demand :=
  let halfL := 3 * n * n / 2
  let α : ℚ := 24 * (n : ℚ) ^ 6
  (List.range halfL).flatMap fun j =>
    [⟨twoSwitchedX n (halfL + j), twoSwitchedX n (halfL + j + 1), α⟩,
     ⟨twoSwitchedY n (halfL + j), twoSwitchedY n (halfL + j + 1), α⟩,
     ⟨twoSwitchedX n (halfL - j), twoSwitchedX n (halfL - j - 1), α⟩,
     ⟨twoSwitchedY n (halfL - j), twoSwitchedY n (halfL - j - 1), α⟩]

/-- The star-edges `E_β` of weight `β = 6 n^3` from `x_0, y_0` to every `u ∈ V`. -/
@[expose]
def twoSwitchedEBeta (n : ℕ) : List Demand :=
  let halfL := 3 * n * n / 2
  let β : ℚ := 6 * (n : ℚ) ^ 3
  (List.range n).flatMap fun u =>
    [⟨twoSwitchedX n halfL, u, β⟩, ⟨twoSwitchedY n halfL, u, β⟩]

/-- The unit-edges `E_1` of weight `1` copying the undirected edges of `G` (oriented `u < v`). -/
@[expose]
def twoSwitchedEOne (G : Graph) : List Demand :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0)).map
      fun v => ⟨u, v, 1⟩

/-- Polynomial-time reduction from `ThreeMinBisection` to `RRP2Switched H σ dμ Cμ`
  (`thm:2switchedRRP`). -/
@[expose]
def twoSwitchedReduction (H : PolyGraphFamily) (x : MinBisectionInstance) : RRPInstance :=
  if x.graph.vertices.isEmpty && x.graph.edges.isEmpty then
    twoSwitchedYes H
  else if !isValid3RegEven x.graph then
    twoSwitchedNo H
  else
    let V := x.graph.distinctVertices
    let n := V.length
    if 3 * n / 2 ≤ x.bound then
      twoSwitchedYes H
    else
      let reqN := n + 6 * n * n + 2
      let GH := H.firstGraphGe reqN
      let μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
      let k : ℚ := (x.bound : ℚ)
      let κ : ℚ :=
        24 * (n : ℚ) ^ 6 +
        (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
        (k / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + k / (3 * (n : ℚ) ^ 2))
      ⟨singleSwitchHybrid GH 2, μ,
        twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph, κ⟩

theorem isValid3RegEven_eq (G : Graph) :
    isValid3RegEven G = (decide G.vertices.Nodup &&
      (G.edges.all fun e => decide (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)) &&
      (G.vertices.all fun v => ((G.vertices.filter fun u => G.adjBool v u).length == 3)) &&
      decide (2 ≤ G.distinctVertices.length) && (G.distinctVertices.length % 2 == 0)) := rfl

theorem twoSwitchedYes_eq (H : PolyGraphFamily) :
    twoSwitchedYes H =
      let G0 := H.firstGraphGe 2
      ⟨singleSwitchHybrid G0 2, 1 / (6 * (G0.vertices.length : ℚ) ^ 2), [], 0⟩ := rfl

theorem twoSwitchedNo_eq (H : PolyGraphFamily) :
    twoSwitchedNo H =
      let G0 := H.firstGraphGe 2
      ⟨singleSwitchHybrid G0 2, 1 / (6 * (G0.vertices.length : ℚ) ^ 2), [⟨0, 1, 1⟩], 0⟩ := rfl

theorem twoSwitchedX_eq (n j : ℕ) : twoSwitchedX n j = n + j := rfl

theorem twoSwitchedY_eq (n j : ℕ) : twoSwitchedY n j = n + (3 * n * n + 1) + j := rfl

theorem twoSwitchedEAlpha_eq (n : ℕ) :
    twoSwitchedEAlpha n =
      let halfL := 3 * n * n / 2
      let α : ℚ := 24 * (n : ℚ) ^ 6
      (List.range halfL).flatMap fun j =>
        [⟨twoSwitchedX n (halfL + j), twoSwitchedX n (halfL + j + 1), α⟩,
         ⟨twoSwitchedY n (halfL + j), twoSwitchedY n (halfL + j + 1), α⟩,
         ⟨twoSwitchedX n (halfL - j), twoSwitchedX n (halfL - j - 1), α⟩,
         ⟨twoSwitchedY n (halfL - j), twoSwitchedY n (halfL - j - 1), α⟩] := rfl

theorem twoSwitchedEBeta_eq (n : ℕ) :
    twoSwitchedEBeta n =
      let halfL := 3 * n * n / 2
      let β : ℚ := 6 * (n : ℚ) ^ 3
      (List.range n).flatMap fun u =>
        [⟨twoSwitchedX n halfL, u, β⟩, ⟨twoSwitchedY n halfL, u, β⟩] := rfl

theorem twoSwitchedEOne_eq (G : Graph) :
    twoSwitchedEOne G =
      let V := G.distinctVertices
      let n := V.length
      (List.range n).flatMap fun u =>
        ((List.range n).filter fun v => decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0)).map
          fun v => ⟨u, v, 1⟩ := rfl

theorem twoSwitchedReduction_eq (H : PolyGraphFamily) (x : MinBisectionInstance) :
    twoSwitchedReduction H x =
      if x.graph.vertices.isEmpty && x.graph.edges.isEmpty then twoSwitchedYes H
      else if !isValid3RegEven x.graph then twoSwitchedNo H
      else
        let n := x.graph.distinctVertices.length
        if 3 * n / 2 ≤ x.bound then twoSwitchedYes H
        else
          let GH := H.firstGraphGe (n + 6 * n * n + 2)
          let μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
          let k : ℚ := (x.bound : ℚ)
          let κ : ℚ := 24 * (n : ℚ) ^ 6 +
            (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
            (k / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + k / (3 * (n : ℚ) ^ 2))
          ⟨singleSwitchHybrid GH 2, μ,
            twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph, κ⟩ := rfl

/-! ### Helper lemmas on `singleSwitchHybrid` and undirected dynamic-link graphs -/

theorem singleSwitchHybrid_wellFormed (G : Graph) (hG : 2 ≤ G.vertices.length)
    (deg : ℕ) (hdeg : 1 ≤ deg) :
    (singleSwitchHybrid G deg).IsWellFormed := by
  simp only [singleSwitchHybrid_eq, HybridNetwork.isWellFormed_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    have hm := ts_mem_of_mem_eraseDupsBy he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, hpred⟩ := List.mem_filter.mp he'
    simp only [decide_eq_true_eq] at hpred
    rcases Nat.le_total e'.1 e'.2 with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact ⟨hpred.1, hpred.2.1, hpred.2.2, by norm_num⟩
    · rw [min_eq_right hle, max_eq_left hle]
      exact ⟨hpred.2.1, hpred.1, hpred.2.2.symm, by norm_num⟩
  · have hnd : ((G.edges.filter fun e => decide (e.1 < G.vertices.length ∧
        e.2 < G.vertices.length ∧ e.1 ≠ e.2)).map
        (fun e => (⟨min e.1 e.2, max e.1 e.2, 1⟩ : StaticLink))).eraseDupsBy
        (fun a b => decide (a = b)) |>.Nodup := List.nodup_eraseDupsBy_eq _
    refine hnd.map_on fun e1 he1 e2 he2 hkey => ?_
    have hm1 := ts_mem_of_mem_eraseDupsBy he1
    have hm2 := ts_mem_of_mem_eraseDupsBy he2
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm2
    have h1 := Prod.mk.inj hkey
    simp only [StaticLink.mk.injEq, and_true]
    exact ⟨by simpa [min_eq_left min_le_max] using h1.1,
           by simpa [max_eq_right min_le_max] using h1.2⟩
  · intro p hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨v, hv, _, _, rfl⟩ := hp
    exact ⟨hv, Nat.zero_lt_one⟩
  · intro s hs
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    simp only [HybridNetwork.switchPortDegree_eq]
    have hall : ((List.range G.vertices.length).flatMap fun v =>
        (List.range deg).map fun _ => (v, 0)).filter (fun p => p.2 == 0) =
        (List.range G.vertices.length).flatMap fun v => (List.range deg).map fun _ => (v, 0) :=
      List.filter_eq_self.mpr fun p hp => by
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
        obtain ⟨_, _, _, _, rfl⟩ := hp; simp
    rw [hall, List.length_flatMap]
    have hmap : ((List.range G.vertices.length).map fun v => ((List.range deg).map fun _ => (v,
      0)).length) =
        List.replicate G.vertices.length deg := by
      simp [List.map_const']
    rw [hmap, List.sum_replicate, smul_eq_mul]
    nlinarith

theorem singleSwitchHybrid_extPortDegree (G : Graph) (deg v : ℕ)
    (hv : v < G.vertices.length) :
    (singleSwitchHybrid G deg).extPortDegree v = deg := by
  simp only [singleSwitchHybrid_eq, HybridNetwork.extPortDegree_eq]
  simp only [List.filter_flatMap, List.length_flatMap]
  have hmap : ((List.range G.vertices.length).map fun u =>
      (((List.range deg).map fun _ => (u, 0)).filter fun p => p.1 == v).length) =
      (List.range G.vertices.length).map fun u => if u = v then deg else 0 := by
    refine List.map_congr_left fun u _ => ?_
    by_cases huv : u = v
    · subst huv; rw [List.filter_eq_self.mpr (by simp)]; simp
    · rw [List.filter_eq_nil_iff.mpr (by simp [huv])]; simp [huv]
  rw [hmap, ← sum_range_eq_list_sum]
  simp [Finset.sum_ite_eq', Finset.mem_range.mpr hv]

/-- Build a valid configuration `N` on `singleSwitchHybrid G 2` from any list of simple undirected
edges `E` whose vertices all have degree `≤ 2` in `E`. -/
theorem singleSwitchHybrid_config_of_deg_le_two {G : Graph} {n : ℕ}
    (hn : G.vertices.length = n) (E : List (ℕ × ℕ))
    (hE_lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hdeg : ∀ v < n, (E.filter fun e => decide (e.1 = v ∨ e.2 = v)).length ≤ 2) :
    ∃ N : Finset (ℕ × ℕ), (singleSwitchHybrid G 2).IsConfiguration N ∧
      ∀ e ∈ E, (singleSwitchHybrid G 2).HasDynamicLink N e.1 e.2 := by
  classical
  -- Node `v < n` owns switch-link indices `2 * v` and `2 * v + 1`!
  let sw := (singleSwitchHybrid G 2).switchLinks
  have hsw_len : sw.length = 2 * n := by
    simp only [sw, singleSwitchHybrid_eq, hn, List.length_flatMap]
    have hmap : ((List.range n).map fun v => ((List.range 2).map fun _ => (v, 0)).length) =
        List.replicate n 2 := by simp [List.map_const']
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hsw_get : ∀ v < n, ∀ j < 2, sw.getD (2 * v + j) (0, 0) = (v, 0) := by
    intro v hv j hj
    have hlt : 2 * v + j < sw.length := by omega
    rw [List.getD_eq_getElem _ _ hlt]
    -- Show `sw = (List.range (2 * n)).map (fun i => (i / 2, 0))`!
    have hsw_eq : sw = (List.range (2 * n)).map fun i => (i / 2, 0) := by
      simp only [sw, singleSwitchHybrid_eq]
      rw [hn]
      have haux : ∀ m : ℕ, ((List.range m).flatMap fun v => (List.range 2).map fun _ => (v, 0)) =
          (List.range (2 * m)).map fun i => (i / 2, 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show List.range (m + 1) = List.range m ++ [m] from List.range_succ,
            List.flatMap_append, ih]
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
            show List.range ((2 * m + 1) + 1) = List.range (2 * m) ++ [2 * m, 2 * m + 1] by
              rw [List.range_succ, List.range_succ, List.append_assoc]; rfl]
          simp [show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
      exact haux n
    simp only [hsw_eq, List.getElem_map, List.getElem_range]
    exact Prod.ext (by omega) rfl
  let incList (v : ℕ) : List (ℕ × ℕ) := E.filter fun e => decide (e.1 = v ∨ e.2 = v)
  let portOf (v : ℕ) (e : ℕ × ℕ) : ℕ := 2 * v + (incList v).idxOf e
  let N : Finset (ℕ × ℕ) := E.toFinset.image fun e =>
    (min (portOf e.1 e) (portOf e.2 e), max (portOf e.1 e) (portOf e.2 e))
  have hport_idx : ∀ v < n, ∀ e ∈ E, e.1 = v ∨ e.2 = v → (incList v).idxOf e < 2 :=
    fun v hv e he hinc =>
    lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨he,
      decide_eq_true hinc⟩)) (hdeg v hv)
  refine ⟨N, ⟨fun q hq => ?_, fun q1 hq1 q2 hq2 hne => ?_⟩, fun e he => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    rw [List.mem_toFinset] at he
    have he_lt := hE_lt e he
    have hi1 := hport_idx e.1 he_lt.1 e he (Or.inl rfl)
    have hi2 := hport_idx e.2 he_lt.2.1 e he (Or.inr rfl)
    have hpne : portOf e.1 e ≠ portOf e.2 e := by dsimp [portOf]; omega
    have hlt1 : portOf e.1 e < sw.length := by dsimp [portOf]; omega
    have hlt2 : portOf e.2 e < sw.length := by dsimp [portOf]; omega
    have hg1 := hsw_get e.1 he_lt.1 _ hi1
    have hg2 := hsw_get e.2 he_lt.2.1 _ hi2
    refine ⟨by dsimp only [sw] at hlt1 hlt2; omega, by dsimp only [sw] at hlt1 hlt2; omega, ?_⟩
    dsimp only [sw] at hg1 hg2
    rcases Nat.le_total (portOf e.1 e) (portOf e.2 e) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, hg1, hg2]
    · rw [min_eq_right hle, max_eq_left hle, hg1, hg2]
  · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp hq2
    rw [List.mem_toFinset] at he1 he2
    have he12 : e1 ≠ e2 := fun h => hne (by rw [h])
    have hlt1 := hE_lt e1 he1; have hlt2 := hE_lt e2 he2
    have hdisj : ∀ a b, (a = e1.1 ∨ a = e1.2) → (b = e2.1 ∨ b = e2.2) →
        portOf a e1 ≠ portOf b e2 := by
      intro a b ha hb hpeq
      have hi1 :=
        hport_idx a (by rcases ha with rfl | rfl <;> omega) e1 he1 (by rcases ha with rfl | rfl
          <;> simp)
      have hi2 :=
        hport_idx b (by rcases hb with rfl | rfl <;> omega) e2 he2 (by rcases hb with rfl | rfl
          <;> simp)
      have hab : a = b := by dsimp [portOf] at hpeq; omega
      subst hab
      have hidx : (incList a).idxOf e1 = (incList a).idxOf e2 := by dsimp [portOf] at hpeq; omega
      exact he12 ((List.idxOf_inj (List.mem_filter.mpr ⟨he1,
        decide_eq_true (by rcases ha with rfl | rfl <;> simp)⟩)).mp hidx)
    have h11 := hdisj e1.1 e2.1 (Or.inl rfl) (Or.inl rfl)
    have h12 := hdisj e1.1 e2.2 (Or.inl rfl) (Or.inr rfl)
    have h21 := hdisj e1.2 e2.1 (Or.inr rfl) (Or.inl rfl)
    have h22 := hdisj e1.2 e2.2 (Or.inr rfl) (Or.inr rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rcases min_choice (portOf e1.1 e1) (portOf e1.2 e1) with h1 | h1 <;>
        rcases min_choice (portOf e2.1 e2) (portOf e2.2 e2) with h2 | h2 <;>
        rw [h1, h2] <;> assumption
    · dsimp only
      rcases min_choice (portOf e1.1 e1) (portOf e1.2 e1) with h1 | h1 <;>
        rcases max_choice (portOf e2.1 e2) (portOf e2.2 e2) with h2 | h2 <;>
        rw [h1, h2] <;> assumption
    · dsimp only
      rcases max_choice (portOf e1.1 e1) (portOf e1.2 e1) with h1 | h1 <;>
        rcases min_choice (portOf e2.1 e2) (portOf e2.2 e2) with h2 | h2 <;>
        rw [h1, h2] <;> assumption
    · dsimp only
      rcases max_choice (portOf e1.1 e1) (portOf e1.2 e1) with h1 | h1 <;>
        rcases max_choice (portOf e2.1 e2) (portOf e2.2 e2) with h2 | h2 <;>
        rw [h1, h2] <;> assumption
  · have he_lt := hE_lt e he
    have hi1 := hport_idx e.1 he_lt.1 e he (Or.inl rfl)
    have hi2 := hport_idx e.2 he_lt.2.1 e he (Or.inr rfl)
    refine ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he), ?_⟩
    have hg1 := hsw_get e.1 he_lt.1 _ hi1
    have hg2 := hsw_get e.2 he_lt.2.1 _ hi2
    dsimp only [sw] at hg1 hg2
    rcases Nat.le_total (portOf e.1 e) (portOf e.2 e) with hle | hle
    · left; rw [min_eq_left hle, max_eq_right hle, hg1, hg2]; exact ⟨rfl, rfl⟩
    · right; rw [min_eq_right hle, max_eq_left hle, hg1, hg2]; exact ⟨rfl, rfl⟩

/-- Build a dynamic-only walk along a cyclic list `cyc` (with `cyc.Nodup`, length `m ≥ 3`)
between any two vertices in `cyc` of length `≤ m / 2` (the shorter arc of the cycle!). -/
theorem cycle_dynamic_walk {G : HybridNetwork} {N : Finset (ℕ × ℕ)} (cyc : List ℕ)
    (hlen : 3 ≤ cyc.length)
    (hadj : ∀ i < cyc.length, G.HasDynamicLink N (cyc.getD i 0) (cyc.getD ((i + 1) % cyc.length) 0))
    {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length) :
    ∃ p : List AugmentedStep,
      FlowPath.IsValid G N (cyc.getD i 0) (cyc.getD j 0) p ∧
      (∀ s ∈ p, s.isDynamic = true) ∧
      FlowPath.alternations p = 0 ∧
      p.length = min ((j + cyc.length - i) % cyc.length) ((i + cyc.length - j) % cyc.length) := by
  have hsymm : ∀ a b, G.HasDynamicLink N a b → G.HasDynamicLink N b a := by
    rintro a b ⟨q, hq, h1 | h2⟩
    · exact ⟨q, hq, Or.inr h1⟩
    · exact ⟨q, hq, Or.inl h2⟩
  -- Forward walk of `d` steps from `i` along `cyc`
  have hfwd : ∀ d (i : ℕ), i < cyc.length →
      ∃ p : List AugmentedStep,
        FlowPath.IsValid G N (cyc.getD i 0) (cyc.getD ((i + d) % cyc.length) 0) p ∧
        (∀ s ∈ p, s.isDynamic = true) ∧ FlowPath.alternations p = 0 ∧ p.length = d := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact ⟨[], by simp [ Nat.mod_eq_of_lt hi],
        (fun _ h => by cases h), rfl, rfl⟩
    | succ d ih =>
      intro i hi
      have h1 := hadj i hi
      obtain ⟨p, hv, hd, ha, hl⟩ := ih ((i + 1) % cyc.length) (Nat.mod_lt _ (by omega))
      have hmod : ((i + 1) % cyc.length + d) % cyc.length = (i + (d + 1)) % cyc.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]
      rw [hmod] at hv
      refine ⟨⟨cyc.getD ((i + 1) % cyc.length) 0, true⟩ :: p, ⟨h1, hv⟩,
        fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs'
          · rfl
          · exact hd s hs', ?_, by simp [hl]⟩
      cases p with
      | nil => rfl
      | cons s2 p' =>
        have hs2 := hd s2 List.mem_cons_self
        simp only [FlowPath.alternations_cons_cons, hs2, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte,
          zero_add]; exact ha
  -- Backward walk of `d` steps from `i` along `cyc`
  have hbwd : ∀ d (i : ℕ), i < cyc.length →
      ∃ p : List AugmentedStep,
        FlowPath.IsValid G N (cyc.getD ((i + d) % cyc.length) 0) (cyc.getD i 0) p ∧
        (∀ s ∈ p, s.isDynamic = true) ∧ FlowPath.alternations p = 0 ∧ p.length = d := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact ⟨[], by simp [ Nat.mod_eq_of_lt hi],
        (fun _ h => by cases h), rfl, rfl⟩
    | succ d ih =>
      intro i hi
      obtain ⟨p, hv, hd, ha, hl⟩ := ih i hi
      have hprev := hsymm _ _ (hadj ((i + d) % cyc.length) (Nat.mod_lt _ (by omega)))
      have hmod : ((i + d) % cyc.length + 1) % cyc.length = (i + (d + 1)) % cyc.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hmod] at hprev
      -- Prepend `cyc[(i + d) % m]` to `p`
      refine ⟨⟨cyc.getD ((i + d) % cyc.length) 0, true⟩ :: p, ⟨hprev, hv⟩,
        fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs'
          · rfl
          · exact hd s hs', ?_, by simp [hl]⟩
      cases p with
      | nil => rfl
      | cons s2 p' =>
        have hs2 := hd s2 List.mem_cons_self
        simp only [FlowPath.alternations_cons_cons, hs2, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte,
          zero_add]; exact ha
  set d1 := (j + cyc.length - i) % cyc.length
  set d2 := (i + cyc.length - j) % cyc.length
  by_cases hle : d1 ≤ d2
  · obtain ⟨p, hv, hd, ha, hl⟩ := hfwd d1 i hi
    have hmod : (i + d1) % cyc.length = j := by
      calc (i + d1) % cyc.length
          = (i + (j + cyc.length - i)) % cyc.length := by
            dsimp only [d1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (j + cyc.length) % cyc.length := by congr 1; omega
        _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [hmod] at hv
    exact ⟨p, hv, hd, ha, by rw [hl, min_eq_left hle]⟩
  · obtain ⟨p, hv, hd, ha, hl⟩ := hbwd d2 j hj
    have hmod : (j + d2) % cyc.length = i := by
      calc (j + d2) % cyc.length
          = (j + (i + cyc.length - j)) % cyc.length := by
            dsimp only [d2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i + cyc.length) % cyc.length := by congr 1; omega
        _ = i := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [hmod] at hv
    exact ⟨p, hv, hd, ha, by rw [hl, min_eq_right (le_of_not_ge hle)]⟩

theorem weight_allDynamic {G : HybridNetwork} {μ : ℚ} {u : ℕ} {p : List AugmentedStep}
    (hd : ∀ s ∈ p, s.isDynamic = true) :
    FlowPath.weight G μ u p = (p.length : ℚ) * μ := by
  induction p generalizing u with
  | nil => simp
  | cons s rest ih =>
    have hs := hd s List.mem_cons_self
    simp only [FlowPath.weight_cons, hs, ↓reduceIte, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    rw [ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    ring

/-! ### Claims 1 & 2 (`clm:2switchedRRP1`,
  `clm:2switchedRRP2`) and Theorem 9 (`thm:2switchedRRP`) -/

/-- **Claim 1** (`clm:2switchedRRP1`): In any witnessing configuration `N` for the 2-switched RRP
instance constructed from a 3-regular graph of even size `n ≥ 2` with `k < 3n/2`, every chain-edge
`(u, v) ∈ E_α` is necessarily a dynamic link in `N`, and the total `α`-demand cost is `24 n^6`. -/
theorem claim_2switchedRRP1 {H : PolyGraphFamily} {σ : WithTop ℕ} {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    (∀ d ∈ twoSwitchedEAlpha x.graph.distinctVertices.length,
      (twoSwitchedReduction H x).network.HasDynamicLink N d.u d.v) ∧
    ((twoSwitchedEAlpha x.graph.distinctVertices.length).map fun d =>
      d.amount * FlowPath.weight (twoSwitchedReduction H x).network
        (twoSwitchedReduction H x).mu d.u (φ d.u d.v)).sum =
      24 * (x.graph.distinctVertices.length : ℚ) ^ 6 := by
  set n := x.graph.distinctVertices.length
  have hnot_bad : (!isValid3RegEven x.graph) = false := by simp [hvalid]
  have hnot_empty : x.graph.vertices.isEmpty = false := by
    have hn2 : 2 ≤ n := by
      simp only [isValid3RegEven, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1.2
    cases hv : x.graph.vertices with
    | nil =>
      have : x.graph.distinctVertices = [] := by
        unfold Graph.distinctVertices; rw [hv]; rfl
      simp [n, this] at hn2
    | cons _ _ => rfl
  have hk_not : ¬ (3 * n / 2 ≤ x.bound) := by omega
  have hred : twoSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2,
       1 / (6 * (n : ℚ) ^ 2),
       twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
       24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
         ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))⟩ := by
    simp [twoSwitchedReduction, hnot_empty, hnot_bad, hk_not, n]
  rw [hred] at hφ hcost ⊢
  set inst := twoSwitchedReduction H x
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    exact hvalid.1.2
  have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℚ) < (n : ℚ) := by linarith
  have hμ_pos : 0 < μ := by positivity
  have h2μ_lt1 : 2 * μ < 1 := by
    dsimp [μ]
    have h6 : (1 : ℚ) < 3 * (n : ℚ) ^ 2 := by nlinarith
    rw [show 2 * (1 / (6 * (n : ℚ) ^ 2)) = 1 / (3 * (n : ℚ) ^ 2) by ring]
    exact (div_lt_one (by positivity)).mpr h6
  have hstat_ge1 : ∀ e ∈ G.staticLinks, e.weight = 1 := by
    intro e he
    have hm := ts_mem_of_mem_eraseDupsBy he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl
  have hstat_getD1 : ∀ a b, (∃ w, G.HasStaticLink a b w) →
      (G.staticLinkWeight? a b).getD 0 = 1 := by
    intro a b ⟨_, e, he, hab, rfl⟩
    simp only [HybridNetwork.staticLinkWeight?_eq]
    have hpred : ((e.u == a && e.v == b) || (e.u == b && e.v == a)) = true := by simp [hab]
    have hsome : (G.staticLinks.find? fun e =>
        (e.u == a && e.v == b) || (e.u == b && e.v == a)).isSome = true :=
      List.find?_isSome.mpr ⟨e, he, hpred⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
    rw [he', Option.map_some, hstat_ge1 e' (List.mem_of_find?_eq_some he')]; rfl
  have hnn : ∀ cur b q, FlowPath.IsValid G N cur b q → 0 ≤ FlowPath.weight G μ cur q := by
    intro cur b q hq
    induction q generalizing cur with
    | nil => simp
    | cons s rest ih =>
      cases hs : s.isDynamic <;> simp only [FlowPath.isValid_cons,
        FlowPath.weight_cons, hs,
        Bool.false_eq_true, ↓reduceIte] at hq ⊢
      · rw [hstat_getD1 cur s.next hq.1]; exact add_nonneg zero_le_one (ih s.next hq.2)
      · exact add_nonneg (le_of_lt hμ_pos) (ih s.next hq.2)
  -- Any valid path between distinct nodes has weight `≥ μ` (and `≥ 2μ` if no dynamic link between
  -- them)!
  have hstep_wt_ge : ∀ a b p, FlowPath.IsValid G N a b p → a ≠ b →
      μ ≤ FlowPath.weight G μ a p ∧
      (¬ G.HasDynamicLink N a b → 2 * μ ≤ FlowPath.weight G μ a p) := by
    intro a b p hp hne
    cases p with
    | nil => exact absurd hp hne
    | cons s0 rest =>
      cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
        FlowPath.weight_cons, hs0,
        Bool.false_eq_true, ↓reduceIte] at hp ⊢
      · rw [hstat_getD1 a s0.next hp.1]
        have := hnn s0.next b rest hp.2
        exact ⟨by linarith, fun _ => by linarith⟩
      · obtain ⟨hd0, hr⟩ := hp
        have := hnn s0.next b rest hr
        refine ⟨by linarith, fun hnod => ?_⟩
        -- Since `¬ G.HasDynamicLink N a b`, `s0.next ≠ b`, so `rest` is nonempty!
        have hsne : s0.next ≠ b := fun h => hnod (h ▸ hd0)
        cases rest with
        | nil => exact absurd hr hsne
        | cons s1 rest' =>
          cases hs1 : s1.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs1,
            Bool.false_eq_true, ↓reduceIte] at hr ⊢
          · rw [hstat_getD1 s0.next s1.next hr.1]; have := hnn s1.next b rest' hr.2; linarith
          · have := hnn s1.next b rest' hr.2; linarith
  -- Every demand in `E_α` has `d.u ≠ d.v`, `d.amount = 24 n^6`, and `|E_α| = 6 n^2`
  have hEα_len : (twoSwitchedEAlpha n).length = 6 * n * n := by
    simp only [twoSwitchedEAlpha, List.length_flatMap]
    have hmap : ((List.range (3 * n * n / 2)).map fun _ => 4) =
      List.replicate (3 * n * n / 2) 4 := by
      simp [List.map_const']
    have hev : n % 2 = 0 := by
      simp only [isValid3RegEven, Bool.and_eq_true, beq_iff_eq] at hvalid
      exact hvalid.2
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    simp only [List.length_cons, List.length_nil] at *
    rw [hmap, List.sum_replicate, smul_eq_mul, hm]
    rw [show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring, Nat.mul_div_right _ (by omega)]
    ring
  have hEα_ne : ∀ d ∈ twoSwitchedEAlpha n, d.u ≠ d.v ∧ d.amount = 24 * (n : ℚ) ^ 6 := by
    intro d hd
    simp only [twoSwitchedEAlpha, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ := hd <;>
      exact ⟨by dsimp only [twoSwitchedX, twoSwitchedY]; omega, rfl⟩
  -- Lower bound on `E_α` cost: `≥ 24 n^6`, and if any edge missing, `≥ 24 n^6 + 4 n^4`!
  have hα_ge : 24 * (n : ℚ) ^ 6 ≤ ((twoSwitchedEAlpha n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    have h1 : ∀ d ∈ twoSwitchedEAlpha n, 4 * (n : ℚ) ^ 4 ≤
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v) := by
      intro d hd
      have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
        List.mem_append_left _ (List.mem_append_left _ hd)
      have hge := (hstep_wt_ge d.u d.v (φ d.u d.v) (hφ d hmem).1 (hEα_ne d hd).1).1
      rw [(hEα_ne d hd).2]
      have hmul : 24 * (n : ℚ) ^ 6 * μ = 4 * (n : ℚ) ^ 4 := by
        dsimp [μ]; field_simp; ring
      have hle := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
      linarith
    have hsum_const : ∀ (L : List Demand) (f : Demand → ℚ) (c : ℚ), (∀ d ∈ L, c ≤ f d) →
        (L.length : ℚ) * c ≤ (L.map f).sum := by
      intro L f c h
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := h a List.mem_cons_self
        have := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
        linarith
    have := hsum_const _ _ _ h1
    rw [hEα_len] at this
    have hcast : ((6 * n * n : ℕ) : ℚ) * (4 * (n : ℚ) ^ 4) = 24 * (n : ℚ) ^ 6 := by push_cast; ring
    linarith
  have hβ1_nn : 0 ≤ ((twoSwitchedEBeta n ++ twoSwitchedEOne x.graph).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    refine List.sum_nonneg fun q hq => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph := by
      rw [List.append_assoc]; exact List.mem_append_right _ hd
    have hne : d.u ≠ d.v ∧ 0 ≤ d.amount := by
      rcases List.mem_append.mp hd with h | h
      · simp only [twoSwitchedEBeta, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at h
        obtain ⟨u, hu, rfl | rfl⟩ := h <;>
          exact ⟨by dsimp only [twoSwitchedX, twoSwitchedY]; omega, by positivity⟩
      · simp only [twoSwitchedEOne, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨u, _, v, ⟨_, huv, _⟩, rfl⟩ := h
        exact ⟨by dsimp only; omega, zero_le_one⟩
    have hge := (hstep_wt_ge d.u d.v (φ d.u d.v) (hφ d hmem).1 hne.1).1
    exact mul_nonneg hne.2 (le_trans (le_of_lt hμ_pos) hge)
  -- Check that `4 * n^4 > κ_β + κ_1`!
  have hgap : (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
      ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2)) <
      4 * (n : ℚ) ^ 4 := by
    have hk_le : (x.bound : ℚ) ≤ 3 * (n : ℚ) / 2 := by
      have : 2 * x.bound ≤ 3 * n := by omega
      have hq : (2 : ℚ) * (x.bound : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast this
      linarith
    have h1 : (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) ≤ 1 / (2 * (n : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 0 ≤ 1 / (4 * (n : ℚ)) := by positivity
    have h3 : (x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
      (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) < (n : ℚ) := by
      have hhalf : 1 / (2 * (n : ℚ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hlin : (n : ℚ) ^ 2 ≥ 2 * (n : ℚ) := by nlinarith
    have hsq : (n : ℚ) ^ 2 ≥ 4 := by nlinarith
    have hcube : (n : ℚ) ^ 3 ≥ 2 * (n : ℚ) ^ 2 := by nlinarith
    have hquad : (n : ℚ) ^ 4 ≥ 2 * (n : ℚ) ^ 3 := by nlinarith
    linarith
  have hall_dyn : ∀ d ∈ twoSwitchedEAlpha n, G.HasDynamicLink N d.u d.v := by
    intro d0 hd0
    by_contra hnod
    obtain ⟨L1, L2, hL_eq⟩ := List.append_of_mem hd0
    have h1_ge : ∀ d ∈ L1, 4 * (n : ℚ) ^ 4 ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) :=
      fun d hd => by
      have hda := hL_eq ▸ List.mem_append_left _ hd
      have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
        List.mem_append_left _ (List.mem_append_left _ hda)
      have hge := (hstep_wt_ge d.u d.v (φ d.u d.v) (hφ d hmem).1 (hEα_ne d hda).1).1
      rw [(hEα_ne d hda).2]
      have : 24 * (n : ℚ) ^ 6 * μ = 4 * (n : ℚ) ^ 4 := by dsimp [μ]; field_simp; ring
      have hle := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
      linarith
    have h2_ge : ∀ d ∈ L2, 4 * (n : ℚ) ^ 4 ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) :=
      fun d hd => by
      have hda := hL_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
        List.mem_append_left _ (List.mem_append_left _ hda)
      have hge := (hstep_wt_ge d.u d.v (φ d.u d.v) (hφ d hmem).1 (hEα_ne d hda).1).1
      rw [(hEα_ne d hda).2]
      have : 24 * (n : ℚ) ^ 6 * μ = 4 * (n : ℚ) ^ 4 := by dsimp [μ]; field_simp; ring
      have hle := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
      linarith
    have hd0_ge : 8 * (n : ℚ) ^ 4 ≤ d0.amount * FlowPath.weight G μ d0.u (φ d0.u d0.v) := by
      have hmem : d0 ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
        List.mem_append_left _ (List.mem_append_left _ hd0)
      have hge := (hstep_wt_ge d0.u d0.v (φ d0.u d0.v) (hφ d0 hmem).1 (hEα_ne d0 hd0).1).2 hnod
      rw [(hEα_ne d0 hd0).2]
      have : 24 * (n : ℚ) ^ 6 * (2 * μ) = 8 * (n : ℚ) ^ 4 := by dsimp [μ]; field_simp; ring
      have hle := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
      linarith
    have hsum_const : ∀ (L : List Demand) (f : Demand → ℚ) (c : ℚ), (∀ d ∈ L, c ≤ f d) →
        (L.length : ℚ) * c ≤ (L.map f).sum := by
      intro L f c h
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := h a List.mem_cons_self; have :=
          ih fun d hd => h d (List.mem_cons_of_mem _ hd); linarith
    have hsum_α : 24 * (n : ℚ) ^ 6 + 4 * (n : ℚ) ^ 4 ≤
        ((twoSwitchedEAlpha n).map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum :=
          by
      rw [hL_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have hs1 := hsum_const L1 _ _ h1_ge
      have hs2 := hsum_const L2 _ _ h2_ge
      have hlen : L1.length + L2.length + 1 = 6 * n * n := by
        have := congrArg List.length hL_eq
        simp only [List.length_append, List.length_cons] at this; omega
      have hcast : ((L1.length : ℚ) + (L2.length : ℚ) + 1) * (4 * (n : ℚ) ^ 4) =
        24 * (n : ℚ) ^ 6 := by
        have : (L1.length : ℚ) + (L2.length : ℚ) + 1 = (6 * n * n : ℕ) := by exact_mod_cast hlen
        rw [this]; push_cast; ring
      linarith
    simp only [totalWorkloadCost_eq] at hcost
    rw [List.append_assoc, List.map_append, List.sum_append] at hcost
    linarith
  -- Now prove the exact α-cost equality: if any α-demand has weight > μ, wait:
  -- In fact, the claim states total α-cost = 24 n^6 ONLY if we route α-demands via their single
  -- dynamic link,
  -- OR wait: could an α-demand in `φ` be routed via 2 dynamic links? NO, because `2μ α = 8 n^4`
  -- adds `4 n^4 > κ_β + κ_1`!
  -- Wait: what if `φ` routes an α-demand via a path of weight `> μ`? Any path from `u` to `v` of
  -- length `≥ 2`
  -- has weight `≥ 2μ`, and a length-1 static path has weight `1 > 2μ`, so ANY path of weight `> μ`
  -- has weight `≥ 2μ`!!
  refine ⟨hall_dyn, ?_⟩
  by_contra hne_eq
  have hgt : 24 * (n : ℚ) ^ 6 < ((twoSwitchedEAlpha n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := lt_of_le_of_ne hα_ge (Ne.symm hne_eq)
  -- Since sum > 24 n^6 = ∑_{d ∈ E_α} d.amount * μ, some `d0 ∈ E_α` has `weight > μ`, hence `weight
  -- ≥ 2μ`!
  have hex_gt : ∃ d0 ∈ twoSwitchedEAlpha n, μ < FlowPath.weight G μ d0.u (φ d0.u d0.v) := by
    by_contra hnone
    push Not at hnone
    have hle : ((twoSwitchedEAlpha n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum ≤
        24 * (n : ℚ) ^ 6 := by
      have h1 : ∀ d ∈ twoSwitchedEAlpha n, d.amount * FlowPath.weight G μ d.u (φ d.u d.v) ≤
        4 * (n : ℚ) ^ 4 := by
        intro d hd
        rw [(hEα_ne d hd).2]
        have : 24 * (n : ℚ) ^ 6 * μ = 4 * (n : ℚ) ^ 4 := by dsimp [μ]; field_simp; ring
        have hle := mul_le_mul_of_nonneg_left (hnone d hd)
          (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
        linarith
      have hsum_ub : ∀ (L : List Demand) (f : Demand → ℚ) (c : ℚ), (∀ d ∈ L, f d ≤ c) →
          (L.map f).sum ≤ (L.length : ℚ) * c := by
        intro L f c h
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have := h a List.mem_cons_self; have :=
            ih fun d hd => h d (List.mem_cons_of_mem _ hd); linarith
      have := hsum_ub _ _ _ h1
      rw [hEα_len] at this
      have hcast : ((6 * n * n : ℕ) : ℚ) * (4 * (n : ℚ) ^ 4) = 24 * (n : ℚ) ^ 6 := by
        push_cast; ring
      linarith
    linarith
  obtain ⟨d0, hd0, hwt_gt⟩ := hex_gt
  have hwt_ge2μ : 2 * μ ≤ FlowPath.weight G μ d0.u (φ d0.u d0.v) := by
    have hmem : d0 ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
      List.mem_append_left _ (List.mem_append_left _ hd0)
    have hval := (hφ d0 hmem).1
    have hne0 := (hEα_ne d0 hd0).1
    cases hp : φ d0.u d0.v with
    | nil => rw [hp] at hval; exact absurd hval hne0
    | cons s0 rest =>
      rw [hp] at hval hwt_gt
      cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
        FlowPath.weight_cons, hs0,
        Bool.false_eq_true, ↓reduceIte] at hval hwt_gt ⊢
      · rw [hstat_getD1 d0.u s0.next hval.1]
        have := hnn s0.next d0.v rest hval.2
        linarith
      · cases rest with
        | nil => simp at hwt_gt
        | cons s1 rest' =>
          have hge1 := hstep_wt_ge s0.next d0.v (s1 :: rest') hval.2
          by_cases hsne : s0.next = d0.v
          · -- Even if `s0.next = d0.v`,
            -- `s1 :: rest'` is a nonempty valid walk from `d0.v` to `d0.v`!
            cases hs1 : s1.isDynamic <;> simp only [FlowPath.isValid_cons,
              FlowPath.weight_cons, hs1,
              Bool.false_eq_true, ↓reduceIte] at hval ⊢
            · rw [hstat_getD1 s0.next s1.next hval.2.1]
              have := hnn s1.next d0.v rest' hval.2.2; linarith
            · have := hnn s1.next d0.v rest' hval.2.2; linarith
          · have := (hge1 hsne).1; linarith
  -- Now same contradiction as `hall_dyn`!
  obtain ⟨L1, L2, hL_eq⟩ := List.append_of_mem hd0
  have hsum_const : ∀ (L : List Demand) (f : Demand → ℚ) (c : ℚ), (∀ d ∈ L, c ≤ f d) →
      (L.length : ℚ) * c ≤ (L.map f).sum := by
    intro L f c h
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have := h a List.mem_cons_self; have :=
        ih fun d hd => h d (List.mem_cons_of_mem _ hd); linarith
  have h1_ge : ∀ d ∈ L1, 4 * (n : ℚ) ^ 4 ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) :=
    fun d hd => by
    have hda := hL_eq ▸ List.mem_append_left _ hd
    have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
      List.mem_append_left _ (List.mem_append_left _ hda)
    have hge := (hstep_wt_ge d.u d.v (φ d.u d.v) (hφ d hmem).1 (hEα_ne d hda).1).1
    rw [(hEα_ne d hda).2]
    have : 24 * (n : ℚ) ^ 6 * μ = 4 * (n : ℚ) ^ 4 := by dsimp [μ]; field_simp; ring
    have hle := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
    linarith
  have h2_ge : ∀ d ∈ L2, 4 * (n : ℚ) ^ 4 ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) :=
    fun d hd => by
    have hda := hL_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)
    have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
      List.mem_append_left _ (List.mem_append_left _ hda)
    have hge := (hstep_wt_ge d.u d.v (φ d.u d.v) (hφ d hmem).1 (hEα_ne d hda).1).1
    rw [(hEα_ne d hda).2]
    have : 24 * (n : ℚ) ^ 6 * μ = 4 * (n : ℚ) ^ 4 := by dsimp [μ]; field_simp; ring
    have hle := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
    linarith
  have hd0_ge : 8 * (n : ℚ) ^ 4 ≤ d0.amount * FlowPath.weight G μ d0.u (φ d0.u d0.v) := by
    rw [(hEα_ne d0 hd0).2]
    have : 24 * (n : ℚ) ^ 6 * (2 * μ) = 8 * (n : ℚ) ^ 4 := by dsimp [μ]; field_simp; ring
    have hle := mul_le_mul_of_nonneg_left hwt_ge2μ (by positivity : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6)
    linarith
  have hsum_α : 24 * (n : ℚ) ^ 6 + 4 * (n : ℚ) ^ 4 ≤
      ((twoSwitchedEAlpha n).map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    rw [hL_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have hs1 := hsum_const L1 _ _ h1_ge
    have hs2 := hsum_const L2 _ _ h2_ge
    have hlen : L1.length + L2.length + 1 = 6 * n * n := by
      have := congrArg List.length hL_eq
      simp only [List.length_append, List.length_cons] at this; omega
    have hcast : ((L1.length : ℚ) + (L2.length : ℚ) + 1) * (4 * (n : ℚ) ^ 4) =
      24 * (n : ℚ) ^ 6 := by
      have : (L1.length : ℚ) + (L2.length : ℚ) + 1 = (6 * n * n : ℕ) := by exact_mod_cast hlen
      rw [this]; push_cast; ring
    linarith
  simp only [totalWorkloadCost_eq] at hcost
  rw [List.append_assoc, List.map_append, List.sum_append] at hcost
  linarith


/-- Predicate identifying the `2 * L` chain-edges in `E_α` on `n` vertices (`L = 3 * n * n`). -/
@[expose]
def twoSwitchedIsChainEdge (n a b : ℕ) : Prop :=
  let L := 3 * n * n
  ∃ j < L, (a = twoSwitchedX n j ∧ b = twoSwitchedX n (j + 1)) ∨
           (b = twoSwitchedX n j ∧ a = twoSwitchedX n (j + 1)) ∨
           (a = twoSwitchedY n j ∧ b = twoSwitchedY n (j + 1)) ∨
           (b = twoSwitchedY n j ∧ a = twoSwitchedY n (j + 1))

/-- Dynamic links of `N` on `G` that are not self-loops and not chain-edges. -/
@[expose]
def twoSwitchedNrem (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (n a b : ℕ) : Prop :=
  G.HasDynamicLink N a b ∧ a ≠ b ∧ ¬ twoSwitchedIsChainEdge n a b

/-- Recursive fuel-bounded worker for `twoSwitchedTraceNrem`. -/
@[expose]
noncomputable def twoSwitchedTraceNrem.go (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (n nH : ℕ) :
    ℕ → ℕ → ℕ → List ℕ
  | 0, _, cur => [cur]
  | f + 1, prev, cur =>
    @dite _ (∃ w < nH, twoSwitchedNrem G N n cur w ∧ w ≠ prev) (Classical.propDecidable _)
      (fun h => cur :: twoSwitchedTraceNrem.go G N n nH f cur h.choose)
      (fun _ => [cur])

/-- Fuel-bounded greedy walk tracing a maximal simple path in `twoSwitchedNrem`. -/
@[expose]
noncomputable def twoSwitchedTraceNrem (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (n nH : ℕ) :
    ℕ → ℕ → ℕ → List ℕ :=
  twoSwitchedTraceNrem.go G N n nH

/-- Maximal simple path in `twoSwitchedNrem` starting from `s`. -/
@[expose]
noncomputable def twoSwitchedPathFrom (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (n nH s : ℕ) :
    List ℕ :=
  twoSwitchedTraceNrem G N n nH nH s s

@[simp] theorem twoSwitchedTraceNrem_go_zero (G : HybridNetwork) (N : Finset (ℕ × ℕ))
    (n nH prev cur : ℕ) :
    twoSwitchedTraceNrem.go G N n nH 0 prev cur = [cur] := rfl

theorem twoSwitchedTraceNrem_go_succ (G : HybridNetwork) (N : Finset (ℕ × ℕ))
    (n nH f prev cur : ℕ) :
    twoSwitchedTraceNrem.go G N n nH (f + 1) prev cur =
      @dite _ (∃ w < nH, twoSwitchedNrem G N n cur w ∧ w ≠ prev) (Classical.propDecidable _)
        (fun h => cur :: twoSwitchedTraceNrem.go G N n nH f cur h.choose)
        (fun _ => [cur]) := rfl

theorem twoSwitchedTraceNrem_eq (G : HybridNetwork) (N : Finset (ℕ × ℕ))
    (n nH f prev cur : ℕ) :
    twoSwitchedTraceNrem G N n nH f prev cur =
      twoSwitchedTraceNrem.go G N n nH f prev cur := rfl

end Papers.arxiv_2401_13359
