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

public import Papers.arxiv_2401_13359.TwoSwitchedClaim2
import Mathlib.Data.List.GetD

/-!
# Balance, Cycle Separation, and `β`-Cost Lower Bound for 2-Switched RRP

Given the two dynamic paths `pA`, `pB` from `claim_2switchedRRP2`, constructs the closed dynamic
cycle `cyc` of dynamic degree 2, proves that any all-dynamic flow-path between `pA` and `pB` has
length at least `3 * n^2 + 2`, and proves that `Aidx` and `Bidx` form an exact bisection
(`2 * Aidx.card = n`) with `β`-demand cost at least `κ_β`.

## Main results

* `Papers.arxiv_2401_13359.twoSwitched_cycle_sep`: length lower bound `3 * n^2 + 2` for
  all-dynamic paths crossing between `pA` and `pB`.
* `Papers.arxiv_2401_13359.twoSwitched_balance_and_beta_lb`: exact balance and `β`-cost bound.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Triangular lower bound for `∑ u ∈ S, min (f u) L` when `f` is injective and `≥ 1` on `S`. -/
private theorem twoSwitched_tri_min {S : Finset ℕ} {f : ℕ → ℕ} {L : ℕ}
    (hSL : S.card ≤ L) (hf : Set.InjOn f ↑S) (hpos : ∀ u ∈ S, 1 ≤ f u) :
    S.card * (S.card + 1) ≤ 2 * ∑ u ∈ S, min (f u) L := by
  let S1 := S.filter fun u => f u < L
  let S2 := S.filter fun u => ¬ f u < L
  have h1 : S1.card * (S1.card + 1) ≤ 2 * ∑ u ∈ S1, min (f u) L := by
    have hinj : Set.InjOn (fun u => min (f u) L) ↑S1 := fun u1 hu1 u2 hu2 h => by
      have hu1' := Finset.mem_filter.mp (Finset.mem_coe.mp hu1)
      have hu2' := Finset.mem_filter.mp (Finset.mem_coe.mp hu2)
      dsimp only at h
      rw [min_eq_left (le_of_lt hu1'.2), min_eq_left (le_of_lt hu2'.2)] at h
      exact hf hu1'.1 hu2'.1 h
    have hsum_tri : ∀ (m : ℕ) (U : Finset ℕ), U.card = m → (∀ z ∈ U, 1 ≤ z) →
        m * (m + 1) ≤ 2 * ∑ z ∈ U, z := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        intro U hU hgeU
        have hneU : U.Nonempty := Finset.card_pos.mp (by omega)
        set M := U.max' hneU
        have hM_mem := Finset.max'_mem U hneU
        have hM_ge : m + 1 ≤ M := by
          have := Finset.card_le_card (show U ⊆ Finset.Icc 1 M from fun z hz =>
            Finset.mem_Icc.mpr ⟨hgeU z hz, Finset.le_max' U z hz⟩)
          rw [Nat.card_Icc] at this; omega
        have hcard_er : (U.erase M).card = m := by
          rw [Finset.card_erase_of_mem hM_mem, hU]; omega
        have := ihm (U.erase M) hcard_er (fun z hz => hgeU z (Finset.mem_of_mem_erase hz))
        have hsum := Finset.add_sum_erase U id hM_mem
        dsimp only [id] at hsum; nlinarith
    have hsi := Finset.sum_image (f := id) hinj
    dsimp only [id] at hsi
    rw [← hsi]
    refine hsum_tri S1.card _ (Finset.card_image_of_injOn hinj) fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have hflt := (Finset.mem_filter.mp hu).2
    have h1u := hpos u (Finset.mem_filter.mp hu).1
    exact Nat.le_min.mpr ⟨h1u, by omega⟩
  have h2 : S2.card * L ≤ ∑ u ∈ S2, min (f u) L := by
    calc S2.card * L = ∑ _ ∈ S2, L := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u hu => by
        rw [min_eq_right (by have := (Finset.mem_filter.mp hu).2; omega)]
  have hcs : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have hss : ∑ u ∈ S1, min (f u) L + ∑ u ∈ S2, min (f u) L = ∑ u ∈ S, min (f u) L :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  by_cases hS2 : S2.card = 0
  · nlinarith
  · have hS2_pos : 1 ≤ S2.card := by omega
    nlinarith

/-- Oriented `y`-chain list for the dynamic cycle in the 2-switched backward proof. -/
private def tsYChain (n L yEnd1 : ℕ) : List ℕ :=
  if yEnd1 = twoSwitchedY n L then (List.range (L + 1)).map fun j => twoSwitchedY n (L - j)
  else (List.range (L + 1)).map fun j => twoSwitchedY n j

/-- Dynamic cycle `x_chain ++ pA ++ yChain ++ pB.reverse` in the 2-switched backward proof. -/
private def tsCyc (n L yEnd1 : ℕ) (pA pB : List ℕ) : List ℕ :=
  (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
    pA ++ tsYChain n L yEnd1 ++ pB.reverse

/-- Modular cycle-distance 1-Lipschitz step bound. -/
private theorem ts_step_mod {m j a b : ℕ} (hm : 0 < m) (hj : j < m) (ha : a < m)
    (hba : b = (a + 1) % m) :
    min ((j + m - a) % m) ((a + m - j) % m) ≤ min ((j + m - b) % m) ((b + m - j) % m) + 1 ∧
    min ((j + m - b) % m) ((b + m - j) % m) ≤ min ((j + m - a) % m) ((a + m - j) % m) + 1 := by
  have hmod_val : ∀ x < m,
      (x + m - j) % m = (if j ≤ x then x - j else x + m - j) ∧
      (j + m - x) % m = (if x ≤ j then j - x else j + m - x) := fun x hx => by
    constructor <;> split_ifs with h
    · rw [show x + m - j = (x - j) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show j + m - x = (j - x) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  by_cases hlast : a + 1 < m
  · have hbeq : b = a + 1 := by rw [hba, Nat.mod_eq_of_lt hlast]
    subst hbeq
    obtain ⟨h1a, h2a⟩ := hmod_val a ha
    obtain ⟨h1b, h2b⟩ := hmod_val (a + 1) hlast
    rw [h1a, h2a, h1b, h2b]; split_ifs <;> omega
  · have haeq : a = m - 1 := by omega
    have hbeq : b = 0 := by rw [hba, show a + 1 = m by omega, Nat.mod_self]
    subst hbeq; rw [haeq]
    obtain ⟨h1a, h2a⟩ := hmod_val (m - 1) (by omega)
    obtain ⟨h1b, h2b⟩ := hmod_val 0 hm
    rw [h1a, h2a, h1b, h2b]; split_ifs <;> omega

/-- Unfolds `twoSwitchedReduction H x` in the valid non-trivial case. -/
private theorem ts_bal_reduction_eq {H : PolyGraphFamily} {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound)) :
    let n := x.graph.distinctVertices.length
    twoSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2,
       1 / (6 * (n : ℚ) ^ 2),
       twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
       24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
         ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))⟩ := by
  dsimp only
  set V := x.graph.distinctVertices
  set n := V.length
  have hnot : (!isValid3RegEven x.graph) = false := by simp [hval]
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnot_emp : (x.graph.vertices.isEmpty && x.graph.edges.isEmpty) = false := by
    cases hv : x.graph.vertices with
    | nil =>
      have : V = [] := by unfold V Graph.distinctVertices; rw [hv]; rfl
      simp [n, this] at hn2
    | cons _ _ => simp
  have hbig' : ¬ 3 * x.graph.distinctVertices.length / 2 ≤ x.bound := hbig
  simp [twoSwitchedReduction_eq, hnot_emp, hnot, hbig', n, V]

/-- Structural properties and adjacency of the dynamic cycle `tsCyc`. -/
private theorem twoSwitched_cyc_adj {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    {pA pB : List ℕ} {yEnd1 yEnd2 : ℕ}
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa)
    (hpA_nd : pA.Nodup) (hpB_nd : pB.Nodup)
    (hAB_disj : ∀ u ∈ pA, u ∉ pB)
    (hpA_vu : ∀ u ∈ pA, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hpB_vu : ∀ u ∈ pB, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hyEnds : (yEnd1 = twoSwitchedY x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length) ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length 0) ∨
      (yEnd1 = twoSwitchedY x.graph.distinctVertices.length 0 ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
    (hpA_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
          :: pA ++ [yEnd1]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD (i + 1) 0))
    (hpB_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD (i + 1) 0)) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let cyc := tsCyc n L yEnd1 pA pB
    cyc.length = 2 * L + 2 + pA.length + pB.length ∧
    cyc.Nodup ∧
    (∀ j ≤ L, cyc.getD j 0 = twoSwitchedX n j) ∧
    (∀ j < pA.length, cyc.getD (L + 1 + j) 0 = pA.getD j 0) ∧
    (∀ j ≤ L, cyc.getD (L + 1 + pA.length + j) 0 = (tsYChain n L yEnd1).getD j 0) ∧
    (∀ j < pB.length, cyc.getD (2 * L + 2 + pA.length + j) 0 = pB.getD (pB.length - 1 - j) 0) ∧
    (∀ i < cyc.length, G.HasDynamicLink N (cyc.getD i 0) (cyc.getD ((i + 1) % cyc.length) 0)) := by
  dsimp only
  set V := x.graph.distinctVertices
  set n := V.length
  set L := 3 * n * n
  set halfL := L / 2
  set reqN := n + 6 * n * n + 2
  set GH := H.firstGraphGe reqN
  set G := singleSwitchHybrid GH 2
  set yChain := tsYChain n L yEnd1
  set cyc := tsCyc n L yEnd1 pA pB
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.2
  have hred_eq := ts_bal_reduction_eq (H := H) hval hbig
  dsimp only at hred_eq
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  have h6n2 : 6 * n ^ 2 = 2 * L := by dsimp [L]; ring
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have hneY : twoSwitchedY n 0 ≠ twoSwitchedY n L := by
    simp only [twoSwitchedY_eq]; dsimp [L]; nlinarith
  obtain ⟨hEα_dyn, _⟩ := claim_2switchedRRP1 hval (Nat.lt_of_not_ge hbig) hφ hcost
  rw [hred_eq] at hφ hcost hEα_dyn hpA_adj hpB_adj
  change ∀ i < (twoSwitchedX n L :: pA ++ [yEnd1]).length - 1,
    G.HasDynamicLink N ((twoSwitchedX n L :: pA ++ [yEnd1]).getD i 0)
      ((twoSwitchedX n L :: pA ++ [yEnd1]).getD (i + 1) 0) at hpA_adj
  change ∀ i < (twoSwitchedX n 0 :: pB ++ [yEnd2]).length - 1,
    G.HasDynamicLink N ((twoSwitchedX n 0 :: pB ++ [yEnd2]).getD i 0)
      ((twoSwitchedX n 0 :: pB ++ [yEnd2]).getD (i + 1) 0) at hpB_adj
  change ∀ d ∈ twoSwitchedEAlpha n, G.HasDynamicLink N d.u d.v at hEα_dyn
  have hyl : yChain.length = L + 1 := by dsimp [yChain, tsYChain]; split_ifs <;> simp
  have hcyc_len : cyc.length = 2 * L + 2 + pA.length + pB.length := by
    simp only [cyc, tsCyc, List.length_append, List.length_map, List.length_range,
      List.length_reverse]
    change L + 1 + pA.length + yChain.length + pB.length = 2 * L + 2 + pA.length + pB.length
    omega
  have hcyc_nd : cyc.Nodup := by
    have hndX : ((List.range (L + 1)).map fun j => twoSwitchedX n j).Nodup :=
      List.nodup_range.map fun _ _ h => by simp only [twoSwitchedX_eq] at h; omega
    have hndY : yChain.Nodup := by
      dsimp [yChain, tsYChain]; split_ifs
      · refine List.nodup_range.map_on fun a ha b hb h => ?_
        rw [List.mem_range] at ha hb; simp only [twoSwitchedY_eq] at h; omega
      · exact List.nodup_range.map fun _ _ h => by simp only [twoSwitchedY_eq] at h; omega
    have hy_mem : ∀ z ∈ yChain, ∃ j ≤ L, z = twoSwitchedY n j := fun z hz => by
      dsimp [yChain, tsYChain] at hz; split_ifs at hz <;>
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz <;> rw [List.mem_range] at hj
      · exact ⟨L - j, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    simp only [cyc, tsCyc]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hndX, hpA_nd, fun a ha b hb heq => by
      subst heq; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hj
      have := hpA_vu _ hb; simp only [twoSwitchedX_eq] at this; omega⟩, hndY,
        fun a ha b hb heq => by
      subst heq; obtain ⟨j, hj, rfl⟩ := hy_mem _ hb
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨j', hj', h'⟩ := List.mem_map.mp h
        rw [List.mem_range] at hj'
        simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h'; dsimp [L] at hj'; omega
      · have := hpA_vu _ h; simp only [twoSwitchedY_eq] at this; omega⟩,
      List.nodup_reverse.mpr hpB_nd, fun a ha b hb heq => by
      subst heq; rw [List.mem_reverse] at hb
      rcases List.mem_append.mp ha with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1; rw [List.mem_range] at hj
          have := hpB_vu _ hb; simp only [twoSwitchedX_eq] at this; omega
        · exact hAB_disj _ h1 hb
      · obtain ⟨j, hj, rfl⟩ := hy_mem _ h
        have := hpB_vu _ hb; simp only [twoSwitchedY_eq] at this; omega⟩
  have hget_seg0 : ∀ j ≤ L, cyc.getD j 0 = twoSwitchedX n j := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [cyc, tsCyc]
    have h1 : j < ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA ++
        tsYChain n L yEnd1).length := by
      change j < ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA ++ yChain).length
      simp [hyl]; omega
    have h2 : j < ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA).length := by
      simp; omega
    have h3 : j < ((List.range (L + 1)).map (fun j => twoSwitchedX n j)).length := by simp; omega
    rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_left h3,
      List.getElem_map, List.getElem_range]
  have hget_seg1 : ∀ j < pA.length, cyc.getD (L + 1 + j) 0 = pA.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    simp only [cyc, tsCyc]
    have h1 : L + 1 + j < ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        pA ++ tsYChain n L yEnd1).length := by
      change L + 1 + j < ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        pA ++ yChain).length
      simp [hyl]; omega
    have h2 : L + 1 + j < ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA).length := by
      simp; omega
    have h3 : ((List.range (L + 1)).map (fun j => twoSwitchedX n j)).length ≤ L + 1 + j := by simp
    rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_right h3]
    congr 1; simp
  have hget_seg2 : ∀ j ≤ L, cyc.getD (L + 1 + pA.length + j) 0 = yChain.getD j 0 :=
    fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [cyc, tsCyc]
    have hl2 : L + 1 + pA.length + j < ((List.range (L + 1)).map
        (fun j => twoSwitchedX n j) ++ pA ++ tsYChain n L yEnd1).length := by
      change L + 1 + pA.length + j < ((List.range (L + 1)).map
        (fun j => twoSwitchedX n j) ++ pA ++ yChain).length
      simp [hyl]; omega
    have hr2 : ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA).length ≤
        L + 1 + pA.length + j := by simp
    rw [List.getElem_append_left hl2, List.getElem_append_right hr2]
    congr 1; simp
  have hget_seg3 : ∀ j < pB.length, cyc.getD (2 * L + 2 + pA.length + j) 0 =
      pB.getD (pB.length - 1 - j) 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [cyc, tsCyc]
    have hr3 : ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA ++
        tsYChain n L yEnd1).length ≤ 2 * L + 2 + pA.length + j := by
      change ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA ++ yChain).length ≤
        2 * L + 2 + pA.length + j
      simp [hyl]; omega
    rw [List.getElem_append_right hr3, List.getElem_reverse]
    congr 1; congr 1
    change 2 * L + 2 + pA.length + j -
      ((List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ pA ++ yChain).length = j
    simp [hyl]; omega
  have hy0 : yChain.getD 0 0 = yEnd1 := by
    dsimp [yChain, tsYChain]
    rcases hyEnds with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [h1, ↓reduceIte]; rw [List.getD_eq_getElem _ _ (by simp)]; simp
    · simp only [h1, hneY, ↓reduceIte]; rw [List.getD_eq_getElem _ _ (by simp)]; simp
  have hyL : yChain.getD L 0 = yEnd2 := by
    dsimp [yChain, tsYChain]
    rcases hyEnds with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceIte]; rw [List.getD_eq_getElem _ _ (by simp)]; simp [h2]
    · simp only [h1, hneY, ↓reduceIte]; rw [List.getD_eq_getElem _ _ (by simp)]; simp [h2]
  have hcyc_adj : ∀ i < cyc.length,
      G.HasDynamicLink N (cyc.getD i 0) (cyc.getD ((i + 1) % cyc.length) 0) := by
    intro i hi
    have hdyn_symm : ∀ a b, G.HasDynamicLink N a b → G.HasDynamicLink N b a := fun a b h => by
      obtain ⟨q, hq, h1 | h2⟩ := h
      · exact ⟨q, hq, Or.inr h1⟩
      · exact ⟨q, hq, Or.inl h2⟩
    have hx_ch : ∀ j < L, G.HasDynamicLink N (twoSwitchedX n j) (twoSwitchedX n (j + 1)) :=
      fun j hj => by
      by_cases hlt : j < halfL
      · have hm : ⟨twoSwitchedX n (halfL - (halfL - 1 - j)),
            twoSwitchedX n (halfL - (halfL - 1 - j) - 1), 24 * (n : ℚ) ^ 6⟩ ∈
            twoSwitchedEAlpha n := by
          simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨halfL - 1 - j, by omega, Or.inr (Or.inr (Or.inl rfl))⟩
        have hd := hEα_dyn _ hm
        rw [show halfL - (halfL - 1 - j) = j + 1 by omega,
          show j + 1 - 1 = j by omega] at hd
        exact hdyn_symm _ _ hd
      · have hm : ⟨twoSwitchedX n (halfL + (j - halfL)),
            twoSwitchedX n (halfL + (j - halfL) + 1), 24 * (n : ℚ) ^ 6⟩ ∈
            twoSwitchedEAlpha n := by
          simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨j - halfL, by omega, Or.inl rfl⟩
        have hd := hEα_dyn _ hm
        rw [show halfL + (j - halfL) = j by omega] at hd; exact hd
    have hy_ch : ∀ j < L, G.HasDynamicLink N (twoSwitchedY n j) (twoSwitchedY n (j + 1)) :=
      fun j hj => by
      by_cases hlt : j < halfL
      · have hm : ⟨twoSwitchedY n (halfL - (halfL - 1 - j)),
            twoSwitchedY n (halfL - (halfL - 1 - j) - 1), 24 * (n : ℚ) ^ 6⟩ ∈
            twoSwitchedEAlpha n := by
          simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨halfL - 1 - j, by omega, Or.inr (Or.inr (Or.inr rfl))⟩
        have hd := hEα_dyn _ hm
        rw [show halfL - (halfL - 1 - j) = j + 1 by omega,
          show j + 1 - 1 = j by omega] at hd
        exact hdyn_symm _ _ hd
      · have hm : ⟨twoSwitchedY n (halfL + (j - halfL)),
            twoSwitchedY n (halfL + (j - halfL) + 1), 24 * (n : ℚ) ^ 6⟩ ∈
            twoSwitchedEAlpha n := by
          simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨j - halfL, by omega, Or.inr (Or.inl rfl)⟩
        have hd := hEα_dyn _ hm
        rw [show halfL + (j - halfL) = j by omega] at hd; exact hd
    have hcons_app : ∀ (x0 y0 : ℕ) (l : List ℕ) (k : ℕ), k < l.length →
        (x0 :: l ++ [y0]).getD (k + 1) 0 = l.getD k 0 := fun x0 y0 l k hk => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk,
        List.getElem_append_left (by simp; omega), List.getElem_cons_succ]
    have hcons_last : ∀ (x0 y0 : ℕ) (l : List ℕ),
        (x0 :: l ++ [y0]).getD (l.length + 1) 0 = y0 := fun x0 y0 l => by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
      simp
    by_cases h0 : i < L
    · rw [Nat.mod_eq_of_lt (by omega), hget_seg0 i (by omega), hget_seg0 (i + 1) (by omega)]
      exact hx_ch i h0
    · by_cases h0e : i = L
      · subst h0e; rw [Nat.mod_eq_of_lt (by omega), hget_seg0 L le_rfl]
        cases hpA : pA with
        | nil =>
          have hget : cyc.getD (L + 1) 0 = yEnd1 := by
            have := hget_seg2 0 (by omega)
            simp only [hpA, List.length_nil, add_zero] at this
            rw [this, hy0]
          rw [hget]; simpa [hpA] using hpA_adj 0 (by simp [hpA])
        | cons a as =>
          have hget : cyc.getD (L + 1) 0 = a := by
            have := hget_seg1 0 (by simp [hpA])
            simp only [add_zero, hpA, List.getD_cons_zero] at this; exact this
          rw [hget]; simpa [hpA] using hpA_adj 0 (by simp [hpA])
      · by_cases h1 : i < L + pA.length
        · rw [Nat.mod_eq_of_lt (by omega)]
          have h1' : i - (L + 1) < pA.length := by omega
          have h2' : i - (L + 1) + 1 < pA.length := by omega
          have hg1 := hget_seg1 (i - (L + 1)) h1'
          have hg2 := hget_seg1 (i - (L + 1) + 1) h2'
          rw [show L + 1 + (i - (L + 1)) = i by omega] at hg1
          rw [show L + 1 + (i - (L + 1) + 1) = i + 1 by omega] at hg2
          rw [hg1, hg2]
          have hadj := hpA_adj (i - L) (by simp; omega)
          have hsub1 := hcons_app (twoSwitchedX n L) yEnd1 pA (i - (L + 1)) h1'
          have hsub2 := hcons_app (twoSwitchedX n L) yEnd1 pA (i - (L + 1) + 1) h2'
          rw [show i - (L + 1) + 1 = i - L by omega] at hsub1
          rw [show i - (L + 1) + 1 + 1 = i - L + 1 by omega] at hsub2
          rwa [hsub1, hsub2] at hadj
        · by_cases h1e : i = L + pA.length
          · subst h1e; rw [Nat.mod_eq_of_lt (by omega)]
            have hg2 := hget_seg2 0 (by omega); simp only [add_zero] at hg2
            rw [show L + pA.length + 1 = L + 1 + pA.length by omega, hg2, hy0]
            have hadj := hpA_adj pA.length (by simp)
            have hsub2 := hcons_last (twoSwitchedX n L) yEnd1 pA
            have hsub1 : (twoSwitchedX n L :: pA ++ [yEnd1]).getD pA.length 0 =
                cyc.getD (L + pA.length) 0 := by
              cases hpA : pA with
              | nil =>
                simp only [List.length_nil, add_zero]
                exact (hget_seg0 L le_rfl).symm
              | cons a as =>
                have hg1 := hget_seg1 as.length (by simp [hpA])
                rw [show L + 1 + as.length = L + (a :: as).length by simp; omega] at hg1
                rw [hg1]
                have hca := hcons_app (twoSwitchedX n L) yEnd1 (a :: as) as.length (by simp)
                simpa [hpA] using hca
            rw [hsub1, hsub2] at hadj; exact hadj
          · by_cases h2 : i < 2 * L + 1 + pA.length
            · rw [Nat.mod_eq_of_lt (by omega)]
              set j := i - (L + 1 + pA.length)
              have hg1 := hget_seg2 j (by omega); have hg2 := hget_seg2 (j + 1) (by omega)
              rw [show L + 1 + pA.length + j = i by omega] at hg1
              rw [show L + 1 + pA.length + (j + 1) = i + 1 by omega] at hg2
              rw [hg1, hg2]
              dsimp [yChain, tsYChain]; split_ifs
              · rw [List.getD_eq_getElem _ _ (by simp; omega),
                  List.getD_eq_getElem _ _ (by simp; omega)]
                simp only [List.getElem_map, List.getElem_range]
                have := hy_ch (L - (j + 1)) (by omega)
                rw [show L - (j + 1) + 1 = L - j by omega] at this
                exact hdyn_symm _ _ this
              · rw [List.getD_eq_getElem _ _ (by simp; omega),
                  List.getD_eq_getElem _ _ (by simp; omega)]
                simp only [List.getElem_map, List.getElem_range]; exact hy_ch j (by omega)
            · by_cases h2e : i = 2 * L + 1 + pA.length
              · subst h2e
                have hg1 := hget_seg2 L le_rfl
                rw [show L + 1 + pA.length + L = 2 * L + 1 + pA.length by omega] at hg1
                rw [hg1, hyL]
                cases hpB : pB with
                | nil =>
                  have hmod : (2 * L + 1 + pA.length + 1) % cyc.length = 0 := by
                    rw [show 2 * L + 1 + pA.length + 1 = cyc.length by
                      rw [hcyc_len, hpB]; simp; omega, Nat.mod_self]
                  rw [hmod, hget_seg0 0 (by omega)]
                  exact hdyn_symm _ _ (by simpa [hpB] using hpB_adj 0 (by simp [hpB]))
                | cons b bs =>
                  rw [Nat.mod_eq_of_lt (by rw [hcyc_len, hpB]; simp; omega)]
                  have hg2 := hget_seg3 0 (by simp [hpB])
                  rw [show 2 * L + 2 + pA.length + 0 = 2 * L + 1 + pA.length + 1 by omega] at hg2
                  rw [hg2]
                  have hadj := hpB_adj pB.length (by simp)
                  rw [hpB] at hadj
                  have hsub1 := hcons_app (twoSwitchedX n 0) yEnd2 (b :: bs) bs.length (by simp)
                  have hsub2 := hcons_last (twoSwitchedX n 0) yEnd2 (b :: bs)
                  have hsub1' : (twoSwitchedX n 0 :: (b :: bs) ++ [yEnd2]).getD (b :: bs).length
                      0 = (b :: bs).getD ((b :: bs).length - 1 - 0) 0 := by
                    simpa using hsub1
                  rw [hsub1', hsub2] at hadj; rw [← hpB] at hadj; exact hdyn_symm _ _ hadj
              · by_cases h3 : i < 2 * L + 1 + pA.length + pB.length
                · rw [Nat.mod_eq_of_lt (by omega)]
                  set j := i - (2 * L + 2 + pA.length)
                  have hg1 := hget_seg3 j (by omega); have hg2 := hget_seg3 (j + 1) (by omega)
                  rw [show 2 * L + 2 + pA.length + j = i by omega] at hg1
                  rw [show 2 * L + 2 + pA.length + (j + 1) = i + 1 by omega] at hg2
                  rw [hg1, hg2]
                  have hadj := hpB_adj (pB.length - 1 - j) (by simp; omega)
                  have hsub1 := hcons_app (twoSwitchedX n 0) yEnd2 pB
                    (pB.length - 1 - (j + 1)) (by omega)
                  have hsub2 := hcons_app (twoSwitchedX n 0) yEnd2 pB (pB.length - 1 - j) (by omega)
                  rw [show pB.length - 1 - (j + 1) + 1 = pB.length - 1 - j by omega] at hsub1
                  rw [hsub1, hsub2] at hadj; exact hdyn_symm _ _ hadj
                · have hilast : i = 2 * L + 1 + pA.length + pB.length := by omega
                  have hmod : (i + 1) % cyc.length = 0 := by
                    rw [show i + 1 = cyc.length by rw [hilast, hcyc_len]; omega, Nat.mod_self]
                  rw [hmod, hget_seg0 0 (by omega)]
                  have hpB_pos : 0 < pB.length := by omega
                  have hg1 := hget_seg3 (pB.length - 1) (by omega)
                  rw [show 2 * L + 2 + pA.length + (pB.length - 1) = i by omega,
                    show pB.length - 1 - (pB.length - 1) = 0 by omega] at hg1
                  rw [hg1]
                  have hadj := hpB_adj 0 (by simp)
                  cases hpB : pB with
                  | nil => simp [hpB] at hpB_pos
                  | cons b bs => exact hdyn_symm _ _ (by simpa [hpB] using hadj)
  exact ⟨hcyc_len, hcyc_nd, hget_seg0, hget_seg1, hget_seg2, hget_seg3, hcyc_adj⟩

/-- All-dynamic shortest-path distance lower bound on the dynamic cycle `tsCyc`. -/
private theorem twoSwitched_cyc_dist {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    {pA pB : List ℕ} {yEnd1 yEnd2 : ℕ}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa)
    (hpA_nd : pA.Nodup) (hpB_nd : pB.Nodup)
    (hAB_disj : ∀ u ∈ pA, u ∉ pB)
    (hpA_vu : ∀ u ∈ pA, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hpB_vu : ∀ u ∈ pB, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hyEnds : (yEnd1 = twoSwitchedY x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length) ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length 0) ∨
      (yEnd1 = twoSwitchedY x.graph.distinctVertices.length 0 ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
    (hpA_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
          :: pA ++ [yEnd1]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD (i + 1) 0))
    (hpB_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD (i + 1) 0)) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let cyc := tsCyc n L yEnd1 pA pB
    ∀ i < cyc.length, ∀ j < cyc.length, ∀ w : List AugmentedStep,
      FlowPath.IsValid G N (cyc.getD i 0) (cyc.getD j 0) w →
      (∀ s ∈ w, s.isDynamic = true) →
      min ((j + cyc.length - i) % cyc.length) ((i + cyc.length - j) % cyc.length) ≤ w.length := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set reqN := n + 6 * n * n + 2
  set GH := H.firstGraphGe reqN
  set nH := GH.vertices.length
  set G := singleSwitchHybrid GH 2
  set cyc := tsCyc n L yEnd1 pA pB
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnH_ge : reqN ≤ nH := by
    simp only [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    exact (H.firstIndexGe_spec reqN).1
  obtain ⟨hdyn_deg2, _⟩ := twoSwitched_trace_props hval (by omega) hN hφ hcost
  obtain ⟨hcyc_len, hcyc_nd, _, _, _, _, hcyc_adj⟩ :=
    twoSwitched_cyc_adj hval hbig hφ hcost hpA_nd hpB_nd hAB_disj hpA_vu hpB_vu hyEnds
      hpA_adj hpB_adj
  change cyc.length = 2 * L + 2 + pA.length + pB.length at hcyc_len
  change cyc.Nodup at hcyc_nd
  change ∀ i < cyc.length, G.HasDynamicLink N (cyc.getD i 0)
    (cyc.getD ((i + 1) % cyc.length) 0) at hcyc_adj
  have hred_eq := ts_bal_reduction_eq (H := H) hval hbig
  dsimp only at hred_eq
  rw [hred_eq] at hN
  change G.IsConfiguration N at hN
  intro i hi j hj w hw hall
  let cdist (z : ℕ) : ℕ :=
    if z ∈ cyc then
      let r := cyc.idxOf z
      min ((j + cyc.length - r) % cyc.length) ((r + cyc.length - j) % cyc.length)
    else 0
  have hcd_step : ∀ a b, G.HasDynamicLink N a b → a ∈ cyc →
      b ∈ cyc ∧ cdist a ≤ cdist b + 1 := by
    intro a b hab ha
    set r := cyc.idxOf a
    have hr : r < cyc.length := List.idxOf_lt_length_of_mem ha
    have hget_r : cyc.getD r 0 = a := by
      rw [List.getD_eq_getElem _ _ hr, List.getElem_idxOf hr]
    have hfwd := hcyc_adj r hr; rw [hget_r] at hfwd
    have hbwd := hcyc_adj ((r + cyc.length - 1) % cyc.length) (Nat.mod_lt _ (by omega))
    have hmod_bwd : ((r + cyc.length - 1) % cyc.length + 1) % cyc.length = r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show r + cyc.length - 1 + 1 = r + cyc.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [hmod_bwd, hget_r] at hbwd
    have hbwd' : G.HasDynamicLink N a (cyc.getD ((r + cyc.length - 1) % cyc.length) 0) := by
      obtain ⟨q, hq, h1 | h2⟩ := hbwd
      · exact ⟨q, hq, Or.inr h1⟩
      · exact ⟨q, hq, Or.inl h2⟩
    have hlen3 : 3 ≤ cyc.length := by rw [hcyc_len]; dsimp [L]; nlinarith
    have hne_fb : cyc.getD ((r + 1) % cyc.length) 0 ≠
        cyc.getD ((r + cyc.length - 1) % cyc.length) 0 := by
      intro hc
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega)),
        List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))] at hc
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcyc_nd)
        (a₁ := ⟨_, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨_, Nat.mod_lt _ (by omega)⟩) hc)
      dsimp only at this
      have hm1 : (r + 1) % cyc.length = if r + 1 < cyc.length then r + 1 else 0 := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [show r + 1 = cyc.length by omega, Nat.mod_self]
      have hm2 : (r + cyc.length - 1) % cyc.length = if r = 0 then cyc.length - 1 else r - 1 := by
        split_ifs with h
        · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show r + cyc.length - 1 = (r - 1) + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at this; split_ifs at this <;> omega
    have hlt_a : a < nH := by
      obtain ⟨q, hq, hcases⟩ := hab; have hlt := hN.1 q hq
      have hGwf := singleSwitchHybrid_wellFormed GH (by dsimp [reqN] at hnH_ge; omega) 2
        (by omega)
      have hsw : ∀ idx < G.switchLinks.length, (G.switchLinks.getD idx (0, 0)).1 < nH :=
        fun idx hidx => (hGwf.2.2.1 _ (ts_getD_mem_of_lt hidx)).1
      rcases hcases with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ hsw q.1 (lt_trans hlt.1 hlt.2.1)
      · exact h2 ▸ hsw q.2 hlt.2.1
    have hb_cases : b = cyc.getD ((r + 1) % cyc.length) 0 ∨
        b = cyc.getD ((r + cyc.length - 1) % cyc.length) 0 := by
      by_contra hnone; push Not at hnone
      exact hdyn_deg2 a hlt_a _ _ b hne_fb hnone.2.symm hnone.1.symm hfwd hbwd' hab
    rcases hb_cases with rfl | rfl
    · have hbm : cyc.getD ((r + 1) % cyc.length) 0 ∈ cyc :=
        ts_getD_mem_of_lt (Nat.mod_lt _ (by omega))
      refine ⟨hbm, ?_⟩
      have hrb : cyc.idxOf (cyc.getD ((r + 1) % cyc.length) 0) = (r + 1) % cyc.length := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
        exact List.Nodup.idxOf_getElem hcyc_nd _ (Nat.mod_lt _ (by omega))
      simp only [cdist, ha, hbm, ↓reduceIte, hrb]
      exact (ts_step_mod (by omega) hj hr rfl).1
    · have hbm : cyc.getD ((r + cyc.length - 1) % cyc.length) 0 ∈ cyc :=
        ts_getD_mem_of_lt (Nat.mod_lt _ (by omega))
      refine ⟨hbm, ?_⟩
      have hrb : cyc.idxOf (cyc.getD ((r + cyc.length - 1) % cyc.length) 0) =
          (r + cyc.length - 1) % cyc.length := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
        exact List.Nodup.idxOf_getElem hcyc_nd _ (Nat.mod_lt _ (by omega))
      simp only [cdist, ha, hbm, ↓reduceIte, hrb]
      exact (ts_step_mod (by omega) hj (Nat.mod_lt _ (by omega)) hmod_bwd.symm).2
  have hwalk : ∀ cur (q : List AugmentedStep),
      FlowPath.IsValid G N cur (cyc.getD j 0) q →
      (∀ s ∈ q, s.isDynamic = true) → cur ∈ cyc → cdist cur ≤ q.length := by
    intro cur q; induction q generalizing cur with
    | nil =>
      intro hq _ hcm; simp only [FlowPath.isValid_nil] at hq; subst hq
      have hjidx : cyc.idxOf (cyc.getD j 0) = j := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.Nodup.idxOf_getElem hcyc_nd j hj
      simp only [cdist, hcm, ↓reduceIte, hjidx, Nat.add_sub_cancel_left, Nat.mod_self, min_self,
        zero_le]
    | cons s rs ih =>
      intro hq hd hcm; have hs := hd s List.mem_cons_self
      simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hq
      obtain ⟨hsn, hle⟩ := hcd_step cur s.next hq.1 hcm
      have := ih s.next hq.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) hsn
      simp only [List.length_cons]; omega
  have him : cyc.getD i 0 ∈ cyc := ts_getD_mem_of_lt hi
  have hiidx : cyc.idxOf (cyc.getD i 0) = i := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.Nodup.idxOf_getElem hcyc_nd i hi
  have := hwalk _ w hw hall him
  simp only [cdist, him, ↓reduceIte, hiidx] at this
  exact this

/-- Any all-dynamic flow-path crossing between `pA` and `pB` has length at least `3 * n^2 + 2`. -/
theorem twoSwitched_cycle_sep {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    {pA pB : List ℕ} {yEnd1 yEnd2 : ℕ}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa)
    (hpA_nd : pA.Nodup) (hpB_nd : pB.Nodup)
    (hAB_disj : ∀ u ∈ pA, u ∉ pB)
    (hpA_vu : ∀ u ∈ pA, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hpB_vu : ∀ u ∈ pB, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hyEnds : (yEnd1 = twoSwitchedY x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length) ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length 0) ∨
      (yEnd1 = twoSwitchedY x.graph.distinctVertices.length 0 ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
    (hpA_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
          :: pA ++ [yEnd1]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD (i + 1) 0))
    (hpB_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD (i + 1) 0))
    {u v : ℕ} (huv : (u ∈ pA ∧ v ∈ pB) ∨ (u ∈ pB ∧ v ∈ pA)) {w : List AugmentedStep}
    (hw : FlowPath.IsValid (singleSwitchHybrid (H.firstGraphGe
      (x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length *
        x.graph.distinctVertices.length + 2)) 2) N u v w)
    (hall : ∀ s ∈ w, s.isDynamic = true) :
    3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length + 2 ≤ w.length := by
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set cyc := tsCyc n L yEnd1 pA pB
  obtain ⟨hcyc_len, _, _, hget_seg1, _, hget_seg3, _⟩ :=
    twoSwitched_cyc_adj hval hbig hφ hcost hpA_nd hpB_nd hAB_disj hpA_vu hpB_vu hyEnds
      hpA_adj hpB_adj
  have hcyc_dist :=
    twoSwitched_cyc_dist hval hbig hN hφ hcost hpA_nd hpB_nd hAB_disj hpA_vu hpB_vu hyEnds
      hpA_adj hpB_adj
  change cyc.length = 2 * L + 2 + pA.length + pB.length at hcyc_len
  have hsep_pair : ∀ a ∈ pA, ∀ b ∈ pB,
      let ia := L + 1 + pA.idxOf a
      let jb := 2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf b)
      ia < cyc.length ∧ jb < cyc.length ∧ cyc.getD ia 0 = a ∧ cyc.getD jb 0 = b ∧
      L + 2 ≤ min ((jb + cyc.length - ia) % cyc.length) ((ia + cyc.length - jb) % cyc.length) := by
    intro a ha b hb
    have hltA := List.idxOf_lt_length_of_mem ha
    have hltB := List.idxOf_lt_length_of_mem hb
    dsimp only
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · rw [hget_seg1 _ hltA, List.getD_eq_getElem _ _ hltA, List.getElem_idxOf hltA]
    · rw [hget_seg3 _ (by omega),
        show pB.length - 1 - (pB.length - 1 - pB.idxOf b) = pB.idxOf b by omega,
        List.getD_eq_getElem _ _ hltB, List.getElem_idxOf hltB]
    · have ha1 : (2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf b) + cyc.length -
          (L + 1 + pA.idxOf a)) % cyc.length =
          L + 1 + (pA.length - pA.idxOf a) + (pB.length - 1 - pB.idxOf b) := by
        rw [show 2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf b) + cyc.length -
            (L + 1 + pA.idxOf a) =
            (L + 1 + (pA.length - pA.idxOf a) + (pB.length - 1 - pB.idxOf b)) + cyc.length
            by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have ha2 : (L + 1 + pA.idxOf a + cyc.length -
          (2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf b))) % cyc.length =
          L + 1 + pA.idxOf a + (pB.idxOf b + 1) := by
        rw [show L + 1 + pA.idxOf a + cyc.length -
            (2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf b)) =
            L + 1 + pA.idxOf a + (pB.idxOf b + 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [ha1, ha2]; omega
  rcases huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · obtain ⟨hi, hj, hgi, hgj, hmin⟩ := hsep_pair u huA v hvB
    have hd := hcyc_dist _ hi _ hj w (by rwa [hgi, hgj]) hall
    change min ((_ + cyc.length - _) % cyc.length) ((_ + cyc.length - _) % cyc.length) ≤ w.length
      at hd
    omega
  · obtain ⟨hi, hj, hgi, hgj, hmin⟩ := hsep_pair v hvA u huB
    have hd := hcyc_dist _ hj _ hi w (by rwa [hgi, hgj]) hall
    change min ((_ + cyc.length - _) % cyc.length) ((_ + cyc.length - _) % cyc.length) ≤ w.length
      at hd
    rw [min_comm] at hd; omega

/-- Helper bounding the `β`-demand step lengths summed over `Aidx` and `Bidx`. -/
private theorem twoSwitched_AB_sum_lb {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    {pA pB : List ℕ} {yEnd1 yEnd2 : ℕ}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa)
    (hβ_dyn : ∀ d ∈ twoSwitchedEBeta x.graph.distinctVertices.length,
      ∀ s ∈ φ d.u d.v, s.isDynamic = true)
    (hpA_nd : pA.Nodup) (hpB_nd : pB.Nodup)
    (hAB_disj : ∀ u ∈ pA, u ∉ pB)
    (hpA_vu : ∀ u ∈ pA, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hpB_vu : ∀ u ∈ pB, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hyEnds : (yEnd1 = twoSwitchedY x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length) ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length 0) ∨
      (yEnd1 = twoSwitchedY x.graph.distinctVertices.length 0 ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
    (hpA_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
          :: pA ++ [yEnd1]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD (i + 1) 0))
    (hpB_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD (i + 1) 0)) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let halfL := L / 2
    let Aidx := (Finset.range n).filter (· ∈ pA)
    let Bidx := (Finset.range n).filter (· ∈ pB)
    Aidx.card * L + Aidx.card * (Aidx.card + 1) ≤
      ∑ u ∈ Aidx, ((φ (twoSwitchedX n halfL) u).length + (φ (twoSwitchedY n halfL) u).length) ∧
    Bidx.card * L + Bidx.card * (Bidx.card + 1) ≤
      ∑ u ∈ Bidx, ((φ (twoSwitchedX n halfL) u).length + (φ (twoSwitchedY n halfL) u).length) := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  set yChain := tsYChain n L yEnd1
  set cyc := tsCyc n L yEnd1 pA pB
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.2
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  have hred_eq := ts_bal_reduction_eq (H := H) hval hbig
  dsimp only at hred_eq
  obtain ⟨hcyc_len, _, hget_seg0, hget_seg1, hget_seg2, hget_seg3, _⟩ :=
    twoSwitched_cyc_adj hval hbig hφ hcost hpA_nd hpB_nd hAB_disj hpA_vu hpB_vu hyEnds
      hpA_adj hpB_adj
  have hcyc_dist :=
    twoSwitched_cyc_dist hval hbig hN hφ hcost hpA_nd hpB_nd hAB_disj hpA_vu hpB_vu hyEnds
      hpA_adj hpB_adj
  change cyc.length = 2 * L + 2 + pA.length + pB.length at hcyc_len
  change ∀ j ≤ L, cyc.getD j 0 = twoSwitchedX n j at hget_seg0
  change ∀ j < pA.length, cyc.getD (L + 1 + j) 0 = pA.getD j 0 at hget_seg1
  change ∀ j ≤ L, cyc.getD (L + 1 + pA.length + j) 0 = yChain.getD j 0 at hget_seg2
  change ∀ j < pB.length, cyc.getD (2 * L + 2 + pA.length + j) 0 =
    pB.getD (pB.length - 1 - j) 0 at hget_seg3
  change ∀ i < cyc.length, ∀ j < cyc.length, ∀ w : List AugmentedStep,
    FlowPath.IsValid (singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2) N
      (cyc.getD i 0) (cyc.getD j 0) w → (∀ s ∈ w, s.isDynamic = true) →
    min ((j + cyc.length - i) % cyc.length) ((i + cyc.length - j) % cyc.length) ≤
      w.length at hcyc_dist
  rw [hred_eq] at hφ
  set Aidx : Finset ℕ := (Finset.range n).filter (· ∈ pA)
  set Bidx : Finset ℕ := (Finset.range n).filter (· ∈ pB)
  have hget_x0 : cyc.getD halfL 0 = twoSwitchedX n halfL := hget_seg0 halfL (by omega)
  have hget_y0 : cyc.getD (L + 1 + pA.length + halfL) 0 = twoSwitchedY n halfL := by
    rw [hget_seg2 halfL (by omega)]
    dsimp [yChain, tsYChain]; split_ifs
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [show L - halfL = halfL by omega]
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  constructor
  · have hget_u : ∀ u ∈ Aidx, cyc.getD (L + 1 + pA.idxOf u) 0 = u := fun u hu => by
      have hlt := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2
      rw [hget_seg1 _ hlt, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    have hxA : ∀ u ∈ Aidx, halfL + min (pA.idxOf u + 1) L ≤
        (φ (twoSwitchedX n halfL) u).length := fun u hu => by
      have hlt := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2
      have hm : ⟨twoSwitchedX n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
        simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1, Or.inl rfl⟩
      have hd := hcyc_dist halfL (by omega) (L + 1 + pA.idxOf u) (by omega) _
        (by rw [hget_x0, hget_u u hu]; exact (hφ _ (List.mem_append_left _
          (List.mem_append_right _ hm))).1) (hβ_dyn _ hm)
      have ha1 : (L + 1 + pA.idxOf u + cyc.length - halfL) % cyc.length =
          halfL + 1 + pA.idxOf u := by
        rw [show L + 1 + pA.idxOf u + cyc.length - halfL =
          (halfL + 1 + pA.idxOf u) + cyc.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have ha2 : (halfL + cyc.length - (L + 1 + pA.idxOf u)) % cyc.length =
          cyc.length - (halfL + 1 + pA.idxOf u) := by
        rw [show halfL + cyc.length - (L + 1 + pA.idxOf u) =
          cyc.length - (halfL + 1 + pA.idxOf u) by omega, Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at hd; dsimp only at hd; omega
    have hyA : ∀ u ∈ Aidx, halfL + min (pA.length - pA.idxOf u) L ≤
        (φ (twoSwitchedY n halfL) u).length := fun u hu => by
      have hlt := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2
      have hm : ⟨twoSwitchedY n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
        simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1, Or.inr rfl⟩
      have hd := hcyc_dist (L + 1 + pA.length + halfL) (by omega) (L + 1 + pA.idxOf u)
        (by omega) _ (by rw [hget_y0, hget_u u hu]; exact (hφ _ (List.mem_append_left _
          (List.mem_append_right _ hm))).1) (hβ_dyn _ hm)
      have ha1 : (L + 1 + pA.idxOf u + cyc.length - (L + 1 + pA.length + halfL)) % cyc.length =
          cyc.length - (halfL + (pA.length - pA.idxOf u)) := by
        rw [show L + 1 + pA.idxOf u + cyc.length - (L + 1 + pA.length + halfL) =
          cyc.length - (halfL + (pA.length - pA.idxOf u)) by omega, Nat.mod_eq_of_lt (by omega)]
      have ha2 : (L + 1 + pA.length + halfL + cyc.length - (L + 1 + pA.idxOf u)) % cyc.length =
          halfL + (pA.length - pA.idxOf u) := by
        rw [show L + 1 + pA.length + halfL + cyc.length - (L + 1 + pA.idxOf u) =
          (halfL + (pA.length - pA.idxOf u)) + cyc.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at hd; dsimp only at hd; omega
    have hAL : Aidx.card ≤ L := by
      have : Aidx.card ≤ n := by
        have := Finset.card_le_card (Finset.filter_subset (· ∈ pA) (Finset.range n))
        simpa [Aidx] using this
      dsimp [L]; nlinarith
    have h1 := twoSwitched_tri_min hAL (f := fun u => pA.idxOf u + 1)
      (fun u1 hu1 u2 hu2 heq => (List.idxOf_inj (Finset.mem_filter.mp
        (Finset.mem_coe.mp hu1)).2).mp (by dsimp only at heq; omega))
      (fun _ _ => by omega)
    have h2 := twoSwitched_tri_min hAL (f := fun u => pA.length - pA.idxOf u)
      (fun u1 hu1 u2 hu2 heq => by
        have l1 := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2
        have l2 := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp (Finset.mem_coe.mp hu2)).2
        exact (List.idxOf_inj (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2).mp
          (by dsimp only at heq; omega))
      (fun u hu => by have := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2; omega)
    have hsx := Finset.sum_le_sum hxA; have hsy := Finset.sum_le_sum hyA
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsx hsy
    rw [Finset.sum_add_distrib]
    have hmulL : Aidx.card * halfL + Aidx.card * halfL = Aidx.card * L := by rw [hL_ev]; ring
    omega
  · have hget_u : ∀ u ∈ Bidx,
        cyc.getD (2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf u)) 0 = u := fun u hu => by
      have hlt := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2
      rw [hget_seg3 _ (by omega),
        show pB.length - 1 - (pB.length - 1 - pB.idxOf u) = pB.idxOf u by omega,
        List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    have hxB : ∀ u ∈ Bidx, halfL + min (pB.idxOf u + 1) L ≤
        (φ (twoSwitchedX n halfL) u).length := fun u hu => by
      have hlt := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2
      have hm : ⟨twoSwitchedX n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
        simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1, Or.inl rfl⟩
      set j := 2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf u)
      have hd := hcyc_dist halfL (by omega) j (by omega) _
        (by rw [hget_x0, hget_u u hu]; exact (hφ _ (List.mem_append_left _
          (List.mem_append_right _ hm))).1) (hβ_dyn _ hm)
      have ha1 : (j + cyc.length - halfL) % cyc.length = j - halfL := by
        rw [show j + cyc.length - halfL = (j - halfL) + cyc.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have ha2 : (halfL + cyc.length - j) % cyc.length = halfL + 1 + pB.idxOf u := by
        rw [show halfL + cyc.length - j = halfL + 1 + pB.idxOf u by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at hd; dsimp only at hd; omega
    have hyB : ∀ u ∈ Bidx, halfL + min (pB.length - pB.idxOf u) L ≤
        (φ (twoSwitchedY n halfL) u).length := fun u hu => by
      have hlt := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2
      have hm : ⟨twoSwitchedY n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
        simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1, Or.inr rfl⟩
      set j := 2 * L + 2 + pA.length + (pB.length - 1 - pB.idxOf u)
      have hd := hcyc_dist (L + 1 + pA.length + halfL) (by omega) j (by omega) _
        (by rw [hget_y0, hget_u u hu]; exact (hφ _ (List.mem_append_left _
          (List.mem_append_right _ hm))).1) (hβ_dyn _ hm)
      have ha1 : (j + cyc.length - (L + 1 + pA.length + halfL)) % cyc.length =
          halfL + (pB.length - pB.idxOf u) := by
        rw [show j + cyc.length - (L + 1 + pA.length + halfL) =
          (halfL + (pB.length - pB.idxOf u)) + cyc.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have ha2 : (L + 1 + pA.length + halfL + cyc.length - j) % cyc.length =
          cyc.length - (halfL + (pB.length - pB.idxOf u)) := by
        rw [show L + 1 + pA.length + halfL + cyc.length - j =
          cyc.length - (halfL + (pB.length - pB.idxOf u)) by omega, Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at hd; dsimp only at hd; omega
    have hBL : Bidx.card ≤ L := by
      have : Bidx.card ≤ n := by
        have := Finset.card_le_card (Finset.filter_subset (· ∈ pB) (Finset.range n))
        simpa [Bidx] using this
      dsimp [L]; nlinarith
    have h1 := twoSwitched_tri_min hBL (f := fun u => pB.idxOf u + 1)
      (fun u1 hu1 u2 hu2 heq => (List.idxOf_inj (Finset.mem_filter.mp
        (Finset.mem_coe.mp hu1)).2).mp (by dsimp only at heq; omega))
      (fun _ _ => by omega)
    have h2 := twoSwitched_tri_min hBL (f := fun u => pB.length - pB.idxOf u)
      (fun u1 hu1 u2 hu2 heq => by
        have l1 := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2
        have l2 := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp (Finset.mem_coe.mp hu2)).2
        exact (List.idxOf_inj (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2).mp
          (by dsimp only at heq; omega))
      (fun u hu => by have := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2; omega)
    have hsx := Finset.sum_le_sum hxB; have hsy := Finset.sum_le_sum hyB
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsx hsy
    rw [Finset.sum_add_distrib]
    have hmulL : Bidx.card * halfL + Bidx.card * halfL = Bidx.card * L := by rw [hL_ev]; ring
    omega

/-- Exact bisection balance and `β`-demand cost lower bound from the two-path structure of
`claim_2switchedRRP2`. -/
theorem twoSwitched_balance_and_beta_lb {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    {pA pB : List ℕ} {yEnd1 yEnd2 : ℕ}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa)
    (hβ_dyn : ∀ d ∈ twoSwitchedEBeta x.graph.distinctVertices.length,
      ∀ s ∈ φ d.u d.v, s.isDynamic = true)
    (hpA_nd : pA.Nodup) (hpB_nd : pB.Nodup)
    (hAB_disj : ∀ u ∈ pA, u ∉ pB)
    (hAB_cov : ∀ u < x.graph.distinctVertices.length, u ∈ pA ∨ u ∈ pB)
    (hpA_vu : ∀ u ∈ pA, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hpB_vu : ∀ u ∈ pB, u < x.graph.distinctVertices.length ∨
      x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u)
    (hyEnds : (yEnd1 = twoSwitchedY x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length) ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length 0) ∨
      (yEnd1 = twoSwitchedY x.graph.distinctVertices.length 0 ∧
        yEnd2 = twoSwitchedY x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
    (hpA_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length
        (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
          :: pA ++ [yEnd1]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length
          (3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
            :: pA ++ [yEnd1]).getD (i + 1) 0))
    (hpB_adj : ∀ i < (twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).length - 1,
      (twoSwitchedReduction H x).network.HasDynamicLink N
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD i 0)
        ((twoSwitchedX x.graph.distinctVertices.length 0 :: pB ++ [yEnd2]).getD (i + 1) 0)) :
    let n := x.graph.distinctVertices.length
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
    2 * ((Finset.range n).filter (· ∈ pA)).card = n ∧
      3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 ≤
        ((twoSwitchedEBeta n).map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  set reqN := n + 6 * n * n + 2
  set GH := H.firstGraphGe reqN
  set G := singleSwitchHybrid GH 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.2
  have hred_eq := ts_bal_reduction_eq (H := H) hval hbig
  dsimp only at hred_eq
  obtain ⟨hA_sum_lb, hB_sum_lb⟩ :=
    twoSwitched_AB_sum_lb hval hbig hN hφ hcost hβ_dyn hpA_nd hpB_nd hAB_disj hpA_vu hpB_vu
      hyEnds hpA_adj hpB_adj
  obtain ⟨_, hEα_cost⟩ := claim_2switchedRRP1 hval (by omega) hφ hcost
  rw [hred_eq] at hN hφ hcost hEα_cost
  let Aidx : Finset ℕ := (Finset.range n).filter (· ∈ pA)
  let Bidx : Finset ℕ := (Finset.range n).filter (· ∈ pB)
  change Aidx.card * L + Aidx.card * (Aidx.card + 1) ≤
    ∑ u ∈ Aidx, ((φ (twoSwitchedX n halfL) u).length +
      (φ (twoSwitchedY n halfL) u).length) at hA_sum_lb
  change Bidx.card * L + Bidx.card * (Bidx.card + 1) ≤
    ∑ u ∈ Bidx, ((φ (twoSwitchedX n halfL) u).length +
      (φ (twoSwitchedY n halfL) u).length) at hB_sum_lb
  have hAB_disj_f : Disjoint Aidx Bidx := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    exact hAB_disj u (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
  have hAB_un : Aidx ∪ Bidx = Finset.range n := by
    ext u; simp only [Aidx, Bidx, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu
      rcases hAB_cov u hu with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
  have hAB_sum : Aidx.card + Bidx.card = n := by
    rw [← Finset.card_union_of_disjoint hAB_disj_f, hAB_un, Finset.card_range]
  have hβ_sum_eq : ((twoSwitchedEBeta n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
      (n : ℚ) * (∑ u ∈ Finset.range n, ((φ (twoSwitchedX n halfL) u).length +
        (φ (twoSwitchedY n halfL) u).length) : ℕ) := by
    have hsum_pair : ∀ (l : List ℕ) (g1 g2 : ℕ → ℚ),
        ((l.flatMap fun u => [g1 u, g2 u]).sum) = (l.map fun u => g1 u + g2 u).sum := by
      intro l g1 g2; induction l with
      | nil => rfl
      | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero]; linarith
    simp only [twoSwitchedEBeta_eq, List.map_flatMap, List.map_cons, List.map_nil]
    rw [hsum_pair, ← sum_range_eq_list_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hm1 : ⟨twoSwitchedX n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]; exact ⟨u, Finset.mem_range.mp hu, Or.inl rfl⟩
    have hm2 : ⟨twoSwitchedY n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]; exact ⟨u, Finset.mem_range.mp hu, Or.inr rfl⟩
    rw [weight_allDynamic (hβ_dyn _ hm1), weight_allDynamic (hβ_dyn _ hm2)]
    dsimp [μ]; push_cast; field_simp
  have hL_q : (L : ℚ) = 3 * (n : ℚ) ^ 2 := by dsimp [L]; push_cast; ring
  have hnn_q : ((n * n / 2 : ℕ) : ℚ) = (n : ℚ) ^ 2 / 2 := by
    have hev : 2 ∣ n * n := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hnev) n
    obtain ⟨m, hm⟩ := hev; rw [hm, Nat.mul_div_cancel_left _ (by omega)]
    have hq : (n : ℚ) ^ 2 = 2 * (m : ℚ) := by rw [sq]; exact_mod_cast hm
    linarith
  have hA_card' : 2 * Aidx.card = n := by
    by_contra hne_half
    have hdiff2 : 2 ≤ (if 2 * Aidx.card ≤ n then n - 2 * Aidx.card else 2 * Aidx.card - n) := by
      split_ifs <;> omega
    have hquad : n * n / 2 + n + 2 ≤
        Aidx.card * (Aidx.card + 1) + Bidx.card * (Bidx.card + 1) := by
      have h1 : 4 ≤ (if 2 * Aidx.card ≤ n then n - 2 * Aidx.card else 2 * Aidx.card - n) ^ 2 := by
        split_ifs at hdiff2 ⊢ <;> nlinarith
      have h2 : 2 * (Aidx.card * (Aidx.card + 1) + Bidx.card * (Bidx.card + 1)) =
          n * n + 2 * n + (if 2 * Aidx.card ≤ n then n - 2 * Aidx.card
            else 2 * Aidx.card - n) ^ 2 := by
        split_ifs with hle
        · have hsub : n - 2 * Aidx.card + 2 * Aidx.card = n := by omega
          nlinarith only [hAB_sum, hsub]
        · have hsub : 2 * Aidx.card - n + n = 2 * Aidx.card := by omega
          nlinarith only [hAB_sum, hsub]
      omega
    have htot_lb : n * L + n * n / 2 + n + 2 ≤
        ∑ u ∈ Finset.range n, ((φ (twoSwitchedX n halfL) u).length +
          (φ (twoSwitchedY n halfL) u).length) := by
      rw [← hAB_un, Finset.sum_union hAB_disj_f]
      have : Aidx.card * L + Bidx.card * L = n * L := by rw [← Nat.add_mul, hAB_sum]
      omega
    have hE1_nn : 0 ≤ ((twoSwitchedEOne x.graph).map fun d =>
        d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
      refine List.sum_nonneg fun q hq => ?_
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
      have hvd := (hφ d (List.mem_append_right _ hd)).1
      have hd1 : d.amount = 1 := by
        simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map] at hd
        obtain ⟨_, _, _, _, rfl⟩ := hd; rfl
      rw [hd1, one_mul]; generalize φ d.u d.v = p at hvd ⊢; generalize d.u = cur at hvd ⊢
      induction p generalizing cur with
      | nil => simp
      | cons s rs ih =>
        cases hs : s.isDynamic <;> simp only [FlowPath.isValid_cons,
          FlowPath.weight_cons, hs,
          Bool.false_eq_true, ↓reduceIte] at hvd ⊢
        · obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hvd
          have h1 : (G.staticLinkWeight? cur s.next).getD 0 = 1 := by
            simp only [HybridNetwork.staticLinkWeight?_eq]
            have hsome : (G.staticLinks.find? fun e =>
                (e.u == cur && e.v == s.next) || (e.u == s.next && e.v == cur)).isSome =
                true := List.find?_isSome.mpr ⟨e, he, by simp [hab]⟩
            obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
            have hst : e'.weight = 1 := by
              obtain ⟨_, _, rfl⟩ :=
                List.mem_map.mp (ts_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some he')); rfl
            rw [he', Option.map_some, hst]; rfl
          rw [h1]; exact add_nonneg zero_le_one (ih s.next hr)
        · exact add_nonneg (by positivity) (ih s.next hvd.2)
    simp only [totalWorkloadCost_eq] at hcost
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hEα_cost,
      hβ_sum_eq] at hcost
    have hmul_q : 3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 + 2 * (n : ℚ) ≤
        (n : ℚ) * ((∑ u ∈ Finset.range n, ((φ (twoSwitchedX n halfL) u).length +
          (φ (twoSwitchedY n halfL) u).length) : ℕ) : ℚ) := by
      have h1 : (n : ℚ) * ((n : ℚ) * (L : ℚ) + (n : ℚ) ^ 2 / 2 + (n : ℚ) + 2) =
          3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 + 2 * (n : ℚ) := by rw [hL_q]; ring
      have h2 := (Nat.cast_le (α := ℚ)).mpr htot_lb
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2
      rw [hnn_q] at h2
      have : (0 : ℚ) ≤ (n : ℚ) := by positivity
      nlinarith
    have hk_le : (x.bound : ℚ) ≤ 3 * (n : ℚ) / 2 := by
      have : 2 * x.bound ≤ 3 * n := by omega
      have hq : (2 : ℚ) * (x.bound : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast this
      linarith
    have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    have h1 : (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) ≤ 1 / (2 * (n : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 1 / (2 * (n : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 : (x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
        (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) < 2 * (n : ℚ) := by
      have : 0 < 1 / (4 * (n : ℚ)) := by positivity
      linarith
    linarith
  refine ⟨hA_card', ?_⟩
  rw [hβ_sum_eq]
  have hquad0 : n * n / 2 + n ≤
      Aidx.card * (Aidx.card + 1) + Bidx.card * (Bidx.card + 1) := by
    have h2 : 2 * (Aidx.card * (Aidx.card + 1) + Bidx.card * (Bidx.card + 1)) =
        n * n + 2 * n := by nlinarith only [hA_card', hAB_sum]
    omega
  have htot0 : n * L + n * n / 2 + n ≤
      ∑ u ∈ Finset.range n, ((φ (twoSwitchedX n halfL) u).length +
        (φ (twoSwitchedY n halfL) u).length) := by
    rw [← hAB_un, Finset.sum_union hAB_disj_f]
    have : Aidx.card * L + Bidx.card * L = n * L := by rw [← Nat.add_mul, hAB_sum]
    omega
  have h2 := (Nat.cast_le (α := ℚ)).mpr htot0
  simp only [Nat.cast_add, Nat.cast_mul] at h2
  rw [hnn_q, hL_q] at h2
  have hnn : (0 : ℚ) ≤ (n : ℚ) := by positivity
  nlinarith only [h2, hnn]

end Papers.arxiv_2401_13359
