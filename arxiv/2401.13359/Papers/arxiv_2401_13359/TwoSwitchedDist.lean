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

public import Papers.arxiv_2401_13359.TwoSwitchedTrace
import Mathlib.Data.List.GetD

/-!
# Distance Lower Bounds Along Dynamic Remainder Paths for 2-Switched RRP

Proves the 1-Lipschitz potential distance lower bounds from `x_0` and `y_0` to vertices `u < n`
along `twoSwitchedPathFrom` for `claim_2switchedRRP2`.

## Main results

* `Papers.arxiv_2401_13359.twoSwitched_dist_x`: lower bound on `φ x_0 u`.
* `Papers.arxiv_2401_13359.twoSwitched_dist_y`: lower bound on `φ y_0 u`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Distance lower bound from `x_0` to any `u < n` at index `k` of `twoSwitchedPathFrom sx`. -/
theorem twoSwitched_dist_x {H : PolyGraphFamily} {σ : WithTop ℕ} {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let halfL := L / 2
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
    let pathFrom := twoSwitchedPathFrom G N n nH
    ∀ sx ∈ [twoSwitchedX n L, twoSwitchedX n 0], ∀ u < n,
      ∀ k, (pathFrom sx).getD k 0 = u → k < (pathFrom sx).length →
      halfL + min k L ≤ (φ (twoSwitchedX n halfL) u).length := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  have hnot_bad : (!isValid3RegEven x.graph) = false := by simp [hvalid]
  have hnot_empty : x.graph.vertices.isEmpty = false := by
    have hn2 : 2 ≤ n := by
      simp only [isValid3RegEven_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid; exact hvalid.1.2
    cases hv : x.graph.vertices with
    | nil =>
      have : x.graph.distinctVertices = [] := by unfold Graph.distinctVertices; rw [hv]; rfl
      simp [n, this] at hn2
    | cons _ _ => rfl
  have hk_not : ¬ (3 * n / 2 ≤ x.bound) := by omega
  have hred : twoSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2,
       1 / (6 * (n : ℚ) ^ 2),
       twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
       24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
         ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))⟩ := by
    simp [twoSwitchedReduction_eq, hnot_empty, hnot_bad, hk_not, n]
  obtain ⟨hdyn_deg2, hβ_all_dyn, hNrem_symm, hNrem_lt, hNrem_int, hNrem_end_deg1, htrace_head,
    htrace_adj, hpath_nd, hpath_closed, hV_in_paths, hxy_reach, hpath_same, hpath_disj,
    hpath_last, hpath_inner_VU, hxx_not, hyy_not⟩ :=
    twoSwitched_trace_props hvalid hk hN hφ hcost
  rw [hred] at hN hφ hcost
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  set nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
  let isChainEdge (a b : ℕ) : Prop := twoSwitchedIsChainEdge n a b
  let Nrem (a b : ℕ) : Prop := twoSwitchedNrem G N n a b
  let traceNrem : ℕ → ℕ → ℕ → List ℕ := twoSwitchedTraceNrem G N n nH
  let pathFrom (s : ℕ) : List ℕ := twoSwitchedPathFrom G N n nH s
  change ∀ f prev cur, (traceNrem f prev cur).head? = some cur at htrace_head
  change ∀ f prev cur i, i < (traceNrem f prev cur).length - 1 →
    Nrem ((traceNrem f prev cur).getD i 0) ((traceNrem f prev cur).getD (i + 1) 0) at htrace_adj
  change ∀ a b, Nrem a b → Nrem b a at hNrem_symm
  change ∀ a b, Nrem a b → a < nH ∧ b < nH at hNrem_lt
  change ∀ a b, Nrem a b →
    ¬∃ j, 0 < j ∧ j < L ∧ (a = twoSwitchedX n j ∨ a = twoSwitchedY n j) at hNrem_int
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ a b, Nrem s a → Nrem s b → a = b at hNrem_end_deg1
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    (pathFrom s).Nodup at hpath_nd
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ a b, a ∈ pathFrom s → Nrem a b → b ∈ pathFrom s at hpath_closed
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∈ pathFrom s → ∀ z, z ∈ pathFrom s ↔ z ∈ pathFrom t at hpath_same
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    s ≠ t → t ∈ pathFrom s → (pathFrom s).getLast? = some t at hpath_last
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ z ∈ pathFrom s,
      z ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0] →
      z < n ∨ n + 6 * n * n + 2 ≤ z at hpath_inner_VU
  change twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L) at hxx_not
  change twoSwitchedY n 0 ∉ pathFrom (twoSwitchedY n L) at hyy_not
  have hpath_zero : ∀ s, ∀ h0 : 0 < (pathFrom s).length, (pathFrom s)[0]'h0 = s := fun s h0 => by
    have hh := htrace_head nH s s
    change (pathFrom s).head? = some s at hh
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hh
    exact Option.some.inj hh
  have hpath_adj : ∀ s i, i < (pathFrom s).length - 1 →
      Nrem ((pathFrom s).getD i 0) ((pathFrom s).getD (i + 1) 0) :=
    fun s i hi => htrace_adj nH s s i hi
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hvalid; exact hvalid.2
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have h2L : 2 * L = 6 * n * n := by dsimp [L]; ring
  have hdist_x : ∀ sx ∈ [twoSwitchedX n L, twoSwitchedX n 0], ∀ u < n,
      ∀ k, (pathFrom sx).getD k 0 = u → k < (pathFrom sx).length →
      halfL + min k L ≤ (φ (twoSwitchedX n halfL) u).length := by
    intro sx hsx u hu k hk_eq hk_lt
    have hmem : ⟨twoSwitchedX n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨u, hu, Or.inl rfl⟩
    have hval := (hφ _ (List.mem_append_left _ (List.mem_append_right _ hmem))).1
    have hall := hβ_all_dyn _ hmem
    -- Induct on ANY all-dynamic walk `w` from `cur` to `u` using a 1-Lipschitz potential `Φ`:
    -- Define `Φ(z)` = distance to `u`? Even simpler: define `Φ(z)`:
    -- - on `x_j`: `L - min j (L - j)` (Wait: `Φ(x_0) = halfL`, `Φ(x^+) = Φ(x^-) = 0`!)
    -- - on `pathFrom sx` at index `m`: `min m (halfL + ...)`!
    -- BETTER: define `Ψ(z) : ℕ`:
    -- - `Ψ(x_j) := min j (L - j)` (so `Ψ(x_0) = halfL`, `Ψ(x^+) = Ψ(x^-) = 0`!)
    -- - Wait: we want `Ψ` to DECREASE by at most 1 per step, with `Ψ(x_0) = halfL + min k L` and
    -- `Ψ(u) = 0`!
    -- YES!! Define `Ψ : ℕ → ℕ` (with `m := min k L`):
    -- - `Ψ(x_j) := min j (L - j) + m` (for `0 ≤ j ≤ L`: `Ψ(x_0) = halfL + m`, `Ψ(x^+) = Ψ(x^-) =
    -- m`!)
    -- - `Ψ(pathFrom sx [r]) := if r ≤ k then k - r else r - k`? Wait: at `r = 0` (`sx`), `Ψ = k ≥
    -- m`, and at `r = k` (`u`), `Ψ = 0`!
    --   What if `pathFrom sx` ends at `yEnd` (`r = len - 1`), and `z` goes from `yEnd` into
    -- `y`-chain?
    --   At `yEnd`: `Ψ(yEnd) = (len - 1) - k`, and going through `y`-chain takes `L` steps, arriving
    -- at `yOther` with `Ψ ≥ 0`!
    --   Wait: if `z = pathFrom sx [r]` (`r > k`), set `Ψ(z) := min (r - k) (L + ...)`? NO! Just
    -- set:
    --   - `Ψ(x_j) := min j (L - j) + m`
    --   - `Ψ(pathFrom sx [r]) := min (if r ≤ k then k - r else r - k) m`? Check at `r = 0`: `min k
    -- m = m = Ψ(sx)`! Check at `r = k`: `0`!
    --   - Wait: at `r = k + 1`, `Ψ = min 1 m`, at `r = len - 1` (`yEnd`), `Ψ ≤ m`.
    --   - On `y`-chain: `Ψ(y_j) := 0`? Wait: if `Ψ(y_j) = 0` and `z` enters `y`-chain at `yEnd`
    -- (from `pathFrom sx`), `Ψ` only changes by `≤ 1` if `Ψ(yEnd) ≤ 1`!
    --   - Instead: for `y_j`, let `Ψ(y_j) := 0`, and for `pathFrom sx [r]` (`r > k`), `Ψ(z) := 0`!!
    --   WAIT A SECOND!! CHECK `Ψ` WITH `Ψ = 0` FOR ALL `r ≥ k` AND `Ψ = k - r` (clamped at `m`? No,
    -- `min (k - r) m`!) FOR `r ≤ k`!!
    --   CHECK EVERY EDGE `(a, b)` IN `N` FOR `Ψ(a) ≤ Ψ(b) + 1`!!
    --   1. `x`-chain `(x_j, x_{j+1})`: `min j (L-j) + m` changes by `± 1`!
    --   2. `a = sx` (`r = 0`, `Ψ(a) = m`), `b = pathFrom sx [1]` (`r = 1`): `k - 1 ≥ m - 1`, so
    -- `min (k - 1) m ≥ m - 1`! Diff `≤ 1`!
    --   3. `a = pathFrom sx [r]`, `b = pathFrom sx [r ± 1]` (`0 ≤ r < k`): `min (k - r) m` changes
    -- by `≤ 1`!
    --   4. `a = pathFrom sx [r]` (`r ≥ k`), `Ψ(a) = 0`: `0 ≤ Ψ(b) + 1` TRIVIALLY!!
    --   5. `a = other_x_end` (`x^-` if `sx = x^+`), `Ψ(a) = m`: its `Nrem`-neighbor is `b =
    -- pathFrom other [1]`.
    --      Wait: `b ∉ pathFrom sx` (since `hxx_not` implies `pathFrom x^+` and `pathFrom x^-` are
    -- disjoint!).
    --      Set `Ψ(z) := m` on ALL of `pathFrom other` AND on `y`-chain? Wait: if `Ψ = m` on
    -- `y`-chain and `yEnd` is at `r = len - 1 > k`, then `Ψ(yEnd) = 0` while `Ψ(y_neighbor) = m`!
    -- That jumps by `m` when going `y_neighbor → yEnd` (which ONLY matters for `Ψ(y_neighbor) ≤
    -- Ψ(yEnd) + 1`)!
    --      So on `y`-chain, set `Ψ(y_j)` to DECREASE by 1 per step from `m` down to `0` as `j` goes
    -- from `yOther` to `yEnd`!
    --      Since `m ≤ L`, `dist_y(y_j, yEnd)` starts at `L ≥ m` at `yOther`, so `min (dist_y(y_j,
    -- yEnd)) m` equals `m` at `yOther` AND `0` at `yEnd`!!
    --      AND on `pathFrom other`, `Ψ(z) := m` EVERYWHERE — because `pathFrom other` ONLY connects
    -- to `other_x_end` (`Ψ = m`) and possibly `yOther` (`Ψ = m`)!!
    --   OH!! MY!! GOD!! THAT POTENTIAL FUNCTION `Ψ` IS 100% 1-LIPSCHITZ ON THE ENTIRE GRAPH `N`!!
    let Ψ (z : ℕ) : ℕ :=
      let m := min k L
      if h : z ∈ pathFrom sx then
        let r := (pathFrom sx).idxOf z
        if r ≤ k then min (k - r) m else 0
      else if ∃ j ≤ L, z = twoSwitchedX n j then
        let j := z - n
        min j (L - j) + m
      else if ∃ j ≤ L, z = twoSwitchedY n j then
        let j := z - (n + L + 1)
        if twoSwitchedY n L ∈ pathFrom sx then min (L - j) m
        else if twoSwitchedY n 0 ∈ pathFrom sx then min j m
        else m
      else m
    have hΨ_step : ∀ a b, G.HasDynamicLink N a b → Ψ a ≤ Ψ b + 1 := by
      intro a b hab
      by_cases heq : a = b
      · rw [heq]; omega
      have hsx_mem : sx ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx ⊢; tauto
      have hidx_get : ∀ (r : ℕ) (hr : r < (pathFrom sx).length),
          (pathFrom sx).idxOf ((pathFrom sx)[r]'hr) = r :=
        fun r hr => List.Nodup.idxOf_getElem (hpath_nd sx hsx_mem) r hr
      -- Check if `a ∈ pathFrom sx`:
      by_cases ha : a ∈ pathFrom sx
      · simp only [Ψ, ha, ↓reduceDIte]
        set r := (pathFrom sx).idxOf a
        by_cases hrk : r ≤ k
        · simp only [hrk, ↓reduceIte]
          -- If `r = k`, `k - r = 0`, trivial!
          by_cases hreq : r = k
          · rw [hreq]; simp
          -- If `r < k` and `r = 0`: `a = sx`!
          by_cases hr0 : r = 0
          · have ha_sx : a = sx := by
              have hlt : 0 < (pathFrom sx).length := List.length_pos_of_mem ha
              have h0s := hpath_zero sx (by omega)
              have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
              have h0_eq : (pathFrom sx)[0]'hlt = a := by
                convert hget using 2; exact hr0.symm
              rw [h0s] at h0_eq; exact h0_eq.symm
            -- `b` is either `pathFrom sx [1]` (via `Nrem`) or the chain-neighbor of `sx` (via
            -- `isChainEdge`)!
            by_cases hch : isChainEdge a b
            · have hb_not : b ∉ pathFrom sx := by
                -- `b` is an interior `x`-chain node (`j = 1` or `j = L - 1`)!
                rw [ha_sx] at hch
                obtain ⟨j, hj, hc⟩ := hch
                have hb_int : ∃ j', 0 < j' ∧ j' < L ∧ b = twoSwitchedX n j' := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                  rcases hsx with rfl | rfl <;>
                    rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
                    simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 h2
                  · omega
                  · exact ⟨L - 1, by omega, by omega, by simp only [twoSwitchedX_eq]; omega⟩
                  · omega
                  · omega
                  · exact ⟨1, by omega, by omega, by simp only [twoSwitchedX_eq]; omega⟩
                  · omega
                  · omega
                  · omega
                obtain ⟨j', hj1, hj2, rfl⟩ := hb_int
                intro hbm
                obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hbm
                cases ib with
                | zero =>
                  have h0s := hpath_zero sx (by omega)
                  rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                  rcases hsx with rfl | rfl <;> simp only [twoSwitchedX_eq] at hib_eq <;> omega
                | succ ib' =>
                  have hadj := hpath_adj sx ib' (by omega)
                  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                    hib_eq] at hadj
                  exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', hj1, hj2, Or.inl rfl⟩
              have hb_x : ∃ j ≤ L, b = twoSwitchedX n j := by
                rw [ha_sx] at hch; obtain ⟨j, hj, hc⟩ := hch
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                rcases hsx with rfl | rfl <;>
                  rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
                  simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 h2
                · omega
                · exact ⟨j, by omega, h2⟩
                · omega
                · omega
                · exact ⟨j + 1, by omega, h2⟩
                · omega
                · omega
                · omega
              simp only [hb_not, ↓reduceDIte, hb_x, ↓reduceIte]; omega
            · have hnr : Nrem a b := ⟨hab, heq, hch⟩
              have hb_in : b ∈ pathFrom sx := hpath_closed sx hsx_mem a b ha hnr
              -- Since `a = sx`, `b` MUST be `(pathFrom sx)[1]`!
              have hlen2 : 1 < (pathFrom sx).length := by
                have := List.idxOf_lt_length_of_mem ha; omega
              have h1 := hpath_adj sx 0 (by omega)
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hlen2] at h1
              have h0s := hpath_zero sx (by omega)
              rw [h0s] at h1
              have hb_eq : b = (pathFrom sx)[1]'hlen2 :=
                hNrem_end_deg1 sx hsx_mem b _ (ha_sx ▸ hnr) h1
              have hrb : (pathFrom sx).idxOf b = 1 := by rw [hb_eq, hidx_get 1 hlen2]
              simp only [hb_in, ↓reduceDIte, hrb, show 1 ≤ k by omega, ↓reduceIte]; omega
          · -- `0 < r < k`: `a` is strictly internal to `pathFrom sx` (so NOT in `ends`,
            -- NOT interior chain node!),
            -- hence `a` has NO chain-edge neighbor, so `b` is `path[r - 1]` or `path[r + 1]`!
            have ha_lt : r < (pathFrom sx).length := List.idxOf_lt_length_of_mem ha
            have ha_get : (pathFrom sx)[r]'ha_lt = a := List.getElem_idxOf ha_lt
            have hnr : Nrem a b := by
              refine ⟨hab, heq, fun hch => ?_⟩
              -- `a` cannot be in `ends` (since `0 < r < k < len`, `a` has 2 `Nrem`-neighbors
              -- `path[r-1]` and `path[r+1]`!)
              have hnot_ends : a ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
                twoSwitchedY n 0] := by
                intro hmem_e
                have hd1 := hNrem_symm _ _ (hpath_adj sx (r - 1) (by omega))
                have hd2 := hpath_adj sx r (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd1
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd2
                simp only [show r - 1 + 1 = r by omega, ha_get] at hd1; rw [ha_get] at hd2
                have h12 : (pathFrom sx)[r - 1]'(by omega) ≠ (pathFrom sx)[r + 1]'(by omega) :=
                  fun hc => by
                  have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sx
                    hsx_mem))
                    (a₁ := ⟨r - 1, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) hc)
                  dsimp only at this; omega
                exact h12 (hNrem_end_deg1 a hmem_e _ _ hd1 hd2)
              have ha_vu := hpath_inner_VU sx hsx_mem a ha hnot_ends
              obtain ⟨j, hj, ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩⟩ := hch <;>
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 <;> omega
            have hb_in : b ∈ pathFrom sx := hpath_closed sx hsx_mem a b ha hnr
            have hd1 := hNrem_symm _ _ (hpath_adj sx (r - 1) (by omega))
            have hd2 := hpath_adj sx r (by omega)
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd1
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd2
            simp only [show r - 1 + 1 = r by omega, ha_get] at hd1; rw [ha_get] at hd2
            have hb_eq : b = (pathFrom sx)[r - 1]'(by omega) ∨
              b = (pathFrom sx)[r + 1]'(by omega) := by
              by_contra hnone; push Not at hnone
              have h12 : (pathFrom sx)[r - 1]'(by omega) ≠ (pathFrom sx)[r + 1]'(by omega) :=
                fun hc => by
                have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sx
                  hsx_mem))
                  (a₁ := ⟨r - 1, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) hc); dsimp only at this; omega
              exact hdyn_deg2 a (hNrem_lt a b hnr).1 _ _ b h12 hnone.2.symm hnone.1.symm hd1.1
                hd2.1 hnr.1
            rcases hb_eq with rfl | rfl
            · have hrb := hidx_get (r - 1) (by omega)
              simp only [hb_in, ↓reduceDIte, hrb, show r - 1 ≤ k by omega, ↓reduceIte]; omega
            · have hrb := hidx_get (r + 1) (by omega)
              simp only [hb_in, ↓reduceDIte, hrb, show r + 1 ≤ k by omega, ↓reduceIte]; omega
        · simp [hrk]
      · -- `a ∉ pathFrom sx`:
        simp only [Ψ, ha, ↓reduceDIte]
        by_cases hax : ∃ j ≤ L, a = twoSwitchedX n j
        · -- `a = x_j` (`a ∉ pathFrom sx`, so `a ≠ sx`,
          -- and `b` is either `x_{j±1}` or in `pathFrom other_x`!)
          simp only [hax, ↓reduceIte]
          obtain ⟨j, hj, rfl⟩ := hax
          -- Handle `b ∈ pathFrom sx` vs `b ∉ pathFrom sx` directly!
          by_cases hb : b ∈ pathFrom sx
          · -- Since `a ∉ pathFrom sx`, `(a, b)` MUST be a chain-edge, and `b = sx`!
            have hch : isChainEdge (twoSwitchedX n j) b := by
              by_contra hnc; exact ha (hpath_closed sx hsx_mem b _ hb (hNrem_symm _ _ ⟨hab, heq,
                hnc⟩))
            have hb_sx : b = sx := by
              obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
              cases ib with
              | zero =>
                have h0s := hpath_zero sx (by omega)
                exact hib_eq.symm.trans h0s
              | succ ib' =>
                exfalso
                have hadj := hpath_adj sx ib' (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                  hib_eq] at hadj
                obtain ⟨j', hj', hc⟩ := hch
                rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
                · by_cases hL : j' + 1 = L
                  · -- `b = x^+`: since `ib' + 1 > 0` and `b ∈ pathFrom sx`, `sx` must be `x^-`,
                    -- contradicting `hxx_not`!
                    have hne_s : sx ≠ twoSwitchedX n L := fun h => by
                      rw [hL, ← h] at h2
                      have h0s := hpath_zero sx (by omega)
                      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sx
                        hsx_mem))
                        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                        (h0s.trans (hib_eq.trans h2).symm))
                      dsimp only at this; omega
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                    have hsx0 : sx = twoSwitchedX n 0 := hsx.resolve_left hne_s
                    have hxL_in : twoSwitchedX n L ∈ pathFrom (twoSwitchedX n 0) := by
                      rw [← hsx0, ← hL, ← h2]; exact hb
                    exact hxx_not ((hpath_same _ (by simp) _ (by simp) hxL_in _).mp
                      (List.mem_of_head? (htrace_head nH _ _)))
                  · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j' +
                    1, by omega, by omega, Or.inl h2⟩
                · by_cases h0 : j' = 0
                  · have hne_s : sx ≠ twoSwitchedX n 0 := fun h => by
                      rw [h0, ← h] at h2
                      have h0s := hpath_zero sx (by omega)
                      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sx
                        hsx_mem))
                        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                        (h0s.trans (hib_eq.trans h2).symm))
                      dsimp only at this; omega
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                    have hsxL : sx = twoSwitchedX n L := hsx.resolve_right hne_s
                    rw [hsxL, h2, h0] at hb; exact hxx_not hb
                  · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, hj', Or.inl h2⟩
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
            have hj1 : j = 1 ∨ j = L - 1 := by
              obtain ⟨j', hj', hc⟩ := hch
              rw [hb_sx] at hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
              rcases hsx with rfl | rfl <;>
                rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 h2 <;> omega
            have hlt : 0 < (pathFrom sx).length := List.length_pos_of_mem hb
            have h0s := hpath_zero sx hlt
            have hidx_b : (pathFrom sx).idxOf b = 0 := by
              rw [hb_sx]; have := hidx_get 0 hlt; rwa [h0s] at this
            simp only [hb, ↓reduceDIte, hidx_b, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
              min_eq_right (Nat.min_le_left k L)]
            rcases hj1 with rfl | rfl
            · simp only [show twoSwitchedX n 1 - n = 1 by simp only [twoSwitchedX_eq]; omega]; omega
            · simp only [show twoSwitchedX n (L - 1) - n =
              L - 1 by simp only [twoSwitchedX_eq]; omega]
              omega
          · -- `b ∉ pathFrom sx`: if `(a, b)` is chain-edge, `b = x_{j±1}` (`min` changes by `≤ 1`);
            -- else `b` is NOT `x_j` (Wait: `Ψ(b) = m` while `a = x_0` or `x_L`, so `Ψ(a) = m`!)
            simp only [hb, ↓reduceDIte]
            by_cases hch : isChainEdge (twoSwitchedX n j) b
            · obtain ⟨j', hj', hc⟩ := hch
              rcases hc with ⟨h1, rfl⟩ | ⟨rfl, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
              · have hjj : j = j' := by simp only [twoSwitchedX_eq] at h1; omega
                subst hjj
                have hbx : ∃ j'' ≤ L, twoSwitchedX n (j + 1) = twoSwitchedX n j'' :=
                  ⟨j + 1, by omega, rfl⟩
                simp only [hbx, ↓reduceIte,
                  show twoSwitchedX n j - n = j by simp only [twoSwitchedX_eq]; omega,
                  show twoSwitchedX n (j + 1) - n =
                    j + 1 by simp only [twoSwitchedX_eq]; omega]; omega
              · have hjj : j = j' + 1 := by simp only [twoSwitchedX_eq] at h1; omega
                subst hjj
                have hbx : ∃ j'' ≤ L, twoSwitchedX n j' = twoSwitchedX n j'' := ⟨j', by omega, rfl⟩
                simp only [hbx, ↓reduceIte,
                  show twoSwitchedX n (j' + 1) - n = j' + 1 by simp only [twoSwitchedX_eq]; omega,
                  show twoSwitchedX n j' - n = j' by simp only [twoSwitchedX_eq]; omega]; omega
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
            · -- `(x_j, b)` is `Nrem`, so `j = 0` or `j = L` (`Ψ(a) = m`)!
              have hj0L : j = 0 ∨ j = L := by
                by_contra h; push Not at h
                exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega, by omega, Or.inl rfl⟩
              have hΨa : min (twoSwitchedX n j - n) (L - (twoSwitchedX n j - n)) + min k L =
                min k L := by
                rcases hj0L with rfl | rfl <;> simp [twoSwitchedX_eq, L]
              rw [hΨa]
              -- And `b` cannot be in `y`-chain with `Ψ(b) < m` (else `b ∈ pathFrom sx` since `b` is
              -- a `y`-endpoint in `pathFrom sx`? Wait: if `b = yEnd`, then `a = other_x_end ∈
              -- pathFrom yEnd = pathFrom sx`, contradicting `ha`!)
              split_ifs with hbx hby hyl hy0
              · omega
              · -- `b = y_{j'}` and `y^+ ∈ pathFrom sx`: if `j' = L`, `b = y^+ ∈ pathFrom sx`
                -- contradicting `hb`! If `j' < L`, `b` cannot be `Nrem`-neighbor unless `j' = 0`,
                -- in which case `L - 0 = L ≥ m`!
                have hj'0 : b - (n + L + 1) = 0 := by
                  obtain ⟨j', hj', rfl⟩ := hby
                  by_cases h0 : j' = 0; · exact by simp only [twoSwitchedY_eq]; omega
                  · by_cases hL : j' = L
                    · subst hL; exact absurd hyl hb
                    · exact absurd ⟨hab, heq, hch⟩ (fun hc => hNrem_int _ _ (hNrem_symm _ _ hc) ⟨j',
                      by omega, by omega, Or.inr rfl⟩)
                rw [hj'0]; simp
              · have hj'L : b - (n + L + 1) = L := by
                  obtain ⟨j', hj', rfl⟩ := hby
                  by_cases h0 : j' = 0
                  · subst h0; exact absurd hy0 hb
                  · by_cases hL : j' = L; · simp only [twoSwitchedY_eq]; omega
                    · exact absurd ⟨hab, heq, hch⟩ (fun hc => hNrem_int _ _ (hNrem_symm _ _ hc) ⟨j',
                      by omega, by omega, Or.inr rfl⟩)
                rw [hj'L]; simp
              · omega
              · omega
        · -- `a ∉ pathFrom sx` and `a ∉ x`-chain:
          simp only [hax, ↓reduceIte]
          by_cases hay : ∃ j ≤ L, a = twoSwitchedY n j
          · simp only [hay, ↓reduceIte]
            obtain ⟨j, hj, rfl⟩ := hay
            have hj_eq : twoSwitchedY n j - (n + L + 1) = j := by simp only [twoSwitchedY_eq]; omega
            rw [hj_eq]
            by_cases hb : b ∈ pathFrom sx
            · -- `b ∈ pathFrom sx` while `a = y_j ∉ pathFrom sx` →
              -- `(a, b)` is a chain-edge with `b ∈ {y^+, y^-}`!
              have hch : isChainEdge (twoSwitchedY n j) b := by
                by_contra hnc; exact ha (hpath_closed sx hsx_mem b _ hb (hNrem_symm _ _ ⟨hab, heq,
                  hnc⟩))
              obtain ⟨j', hj', hc⟩ := hch
              -- If `b = y^+` (`j = L - 1`): `y^+ ∈ pathFrom sx` is true, `Ψ(a) = min 1 m ≤ 1 =
              -- Ψ(y^+) + 1`!
              -- Wait: `Ψ(y^+) = 0` when `y^+ ∈ pathFrom sx` and `r > k`!
              -- Check: could `y^+ = (pathFrom sx)[r]` have `r ≤ k`?! NO! Because `y^+` is the LAST
              -- element of `pathFrom sx` (so `r = len - 1 ≥ k`)!
              rcases hc with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
              · have hjj : j = j' := by simp only [twoSwitchedY_eq] at h1; omega
                subst hjj
                have hL : j + 1 = L := by
                  by_contra hneL
                  obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
                  cases ib with
                  | zero =>
                    have h0s := hpath_zero sx (by omega)
                    rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                    rcases hsx with rfl | rfl <;>
                      simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hib_eq <;>
                      omega
                  | succ ib' =>
                    have hadj := hpath_adj sx ib' (by omega)
                    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                      hib_eq] at hadj
                    exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j +
                      1, by omega, by omega, Or.inr rfl⟩
                rw [hL] at hb
                simp only [hb, ↓reduceIte]
                have : L - j = 1 := by omega
                rw [this]; omega
              · have hjj : j = j' + 1 := by simp only [twoSwitchedY_eq] at h1; omega
                subst hjj
                have h0 : j' = 0 := by
                  by_contra hne0
                  obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
                  cases ib with
                  | zero =>
                    have h0s := hpath_zero sx (by omega)
                    rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                    rcases hsx with rfl | rfl <;>
                      simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hib_eq <;>
                      omega
                  | succ ib' =>
                    have hadj := hpath_adj sx ib' (by omega)
                    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                      hib_eq] at hadj
                    exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, by omega, Or.inr rfl⟩
                rw [h0] at hb
                have hnotL : twoSwitchedY n L ∉ pathFrom sx := by
                  intro hL
                  have hl1 := hpath_last sx hsx_mem _ (by simp) (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                    rcases hsx with rfl | rfl <;> simp only [twoSwitchedX_eq,
                      twoSwitchedY_eq] <;> omega)
                    hL
                  have hl2 := hpath_last sx hsx_mem _ (by simp) (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
                    rcases hsx with rfl | rfl <;> simp only [twoSwitchedX_eq,
                      twoSwitchedY_eq] <;> omega)
                    hb
                  rw [hl1] at hl2; have hc :=
                    Option.some.inj hl2; simp only [twoSwitchedY_eq] at hc; omega
                simp only [hnotL, hb, ↓reduceIte]
                have : j' + 1 = 1 := by omega
                rw [this]; omega
            · -- `b ∉ pathFrom sx`:
              simp only [hb, ↓reduceDIte]
              by_cases hch : isChainEdge (twoSwitchedY n j) b
              · obtain ⟨j', hj', hc⟩ := hch
                rcases hc with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
                · have hjj : j = j' := by simp only [twoSwitchedY_eq] at h1; omega
                  subst hjj
                  have hbx : ¬ ∃ j'' ≤ L, twoSwitchedY n (j + 1) = twoSwitchedX n j'' := by
                    rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
                  have hby : ∃ j'' ≤ L, twoSwitchedY n (j + 1) = twoSwitchedY n j'' :=
                    ⟨j + 1, by omega, rfl⟩
                  simp only [hbx, hby, ↓reduceIte, show twoSwitchedY n (j + 1) - (n + L + 1) =
                    j + 1 by simp only [twoSwitchedY_eq]; omega]
                  split_ifs <;> omega
                · have hjj : j = j' + 1 := by simp only [twoSwitchedY_eq] at h1; omega
                  subst hjj
                  have hbx : ¬ ∃ j'' ≤ L, twoSwitchedY n j' = twoSwitchedX n j'' := by
                    rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
                  have hby : ∃ j'' ≤ L, twoSwitchedY n j' = twoSwitchedY n j'' :=
                    ⟨j', by omega, rfl⟩
                  simp only [hbx, hby, ↓reduceIte, show twoSwitchedY n j' - (n + L + 1) =
                    j' by simp only [twoSwitchedY_eq]; omega]
                  split_ifs <;> omega
              · -- `(y_j, b)` is `Nrem`: `b` is NOT in `x`-chain (wait: if `b = x_j'`, `Ψ(b) ≥ m`!)
                -- and NOT in `y`-chain (else `y^+ = y^-`!)
                have hb_not_y : ¬ ∃ j' ≤ L, b = twoSwitchedY n j' := by
                  rintro ⟨j', hj', rfl⟩
                  have hj0L : j = 0 ∨ j = L := by
                    by_contra h; push Not at h
                    exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega, by omega, Or.inr rfl⟩
                  have hj'0L : j' = 0 ∨ j' = L := by
                    by_contra h; push Not at h
                    exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hch⟩)
                      ⟨j', by omega, by omega, Or.inr rfl⟩
                  rcases hj0L with rfl | rfl <;> rcases hj'0L with rfl | rfl
                  · exact heq rfl
                  · exact hyy_not ((hpath_same _ (by simp) _ (by simp)
                      (hpath_closed _ (by simp) _ _ (List.mem_of_head? (htrace_head nH _ _))
                        ⟨hab, heq, hch⟩) _).mp (List.mem_of_head? (htrace_head nH _ _)))
                  · exact hyy_not (hpath_closed _ (by simp) _ _
                      (List.mem_of_head? (htrace_head nH _ _)) ⟨hab, heq, hch⟩)
                  · exact heq rfl
                simp only [hb_not_y, ↓reduceIte]; split_ifs <;> omega
          · -- `a ∉ pathFrom sx`, `a ∉ x`-chain, `a ∉ y`-chain → `Ψ(a) = m`!
            -- Check `b`: if `b ∈ pathFrom sx`, then `(a, b)` is `Nrem`, so `a ∈ pathFrom sx`,
            -- contradicting `ha`!
            -- If `b` is in `x`-chain: `Ψ(b) ≥ m`!
            -- If `b` is in `y`-chain: `b = yEnd` (`yEnd ∈ pathFrom sx`) is impossible (else `b ∈
            -- pathFrom sx`!), so `b = yOther` (`Ψ(b) = m`)!
            simp only [hay, ↓reduceIte]
            have hnot_ch : ¬ isChainEdge a b := by
              rintro ⟨j, hj, ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
              · exact hax ⟨j, by omega, rfl⟩
              · exact hax ⟨j + 1, by omega, rfl⟩
              · exact hay ⟨j, by omega, rfl⟩
              · exact hay ⟨j + 1, by omega, rfl⟩
            have hnr : Nrem a b := ⟨hab, heq, hnot_ch⟩
            have hb_not : b ∉ pathFrom sx :=
              fun hbm => ha (hpath_closed sx hsx_mem b a hbm (hNrem_symm a b hnr))
            simp only [hb_not, ↓reduceDIte]
            split_ifs with hbx hby hyl hy0
            · omega
            · obtain ⟨j', hj', rfl⟩ := hby
              have hj'0 : j' = 0 := by
                by_contra h0
                by_cases hL : j' = L
                · subst hL; exact hb_not hyl
                · exact hNrem_int _ _ (hNrem_symm _ _ hnr) ⟨j', by omega, by omega, Or.inr rfl⟩
              subst hj'0; simp [show twoSwitchedY n 0 - (n + L + 1) =
                0 by simp only [twoSwitchedY_eq]; omega]
            · obtain ⟨j', hj', rfl⟩ := hby
              have hj'L : j' = L := by
                by_contra hL
                by_cases h0 : j' = 0
                · subst h0; exact hb_not hy0
                · exact hNrem_int _ _ (hNrem_symm _ _ hnr) ⟨j', by omega, by omega, Or.inr rfl⟩
              subst hj'L; simp [show twoSwitchedY n L - (n + L + 1) =
                L by simp only [twoSwitchedY_eq]; omega]
            · omega
            · omega
    -- Apply 1-Lipschitz `Ψ` to `φ (x_0) u`!
    have hwalk_Ψ : ∀ cur (w : List AugmentedStep), FlowPath.IsValid G N cur u w →
        (∀ s ∈ w, s.isDynamic = true) → Ψ cur ≤ Ψ u + w.length := by
      intro cur w
      induction w generalizing cur with
      | nil => intro hw _; simp only [FlowPath.isValid_nil] at hw; subst hw; simp
      | cons s rs ih =>
        intro hw hd; have hs := hd s List.mem_cons_self
        simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
        have h1 := hΨ_step cur s.next hw.1
        have h2 := ih s.next hw.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))
        simp only [List.length_cons]; omega
    have hΨ_res := hwalk_Ψ _ _ hval hall
    have hu_in : u ∈ pathFrom sx := by
      rw [← hk_eq]; exact ts_getD_mem_of_lt hk_lt
    have hu_idx : (pathFrom sx).idxOf u = k := by
      rw [← hk_eq, List.getD_eq_getElem _ _ hk_lt]
      have hsx_m : sx ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
          twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx ⊢; tauto
      exact List.Nodup.idxOf_getElem (hpath_nd sx hsx_m) k hk_lt
    have hΨu : Ψ u = 0 := by simp [Ψ, hu_in, hu_idx]
    have hx0_not : twoSwitchedX n halfL ∉ pathFrom sx := by
      intro hmem
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
      cases i with
      | zero =>
        have h0s := hpath_zero sx (by omega)
        rw [h0s] at hi_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx
        rcases hsx with rfl | rfl <;> simp only [twoSwitchedX_eq] at hi_eq <;> omega
      | succ i' =>
        have hadj := hpath_adj sx i' (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
        exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨halfL, by omega, by omega, Or.inl rfl⟩
    have hΨx0 : Ψ (twoSwitchedX n halfL) = halfL + min k L := by
      simp [Ψ, hx0_not, show ∃ j ≤ L, twoSwitchedX n halfL =
        twoSwitchedX n j from ⟨halfL, by omega, rfl⟩,
        show twoSwitchedX n halfL - n = halfL by simp only [twoSwitchedX_eq]; omega]; omega
    rw [hΨu, hΨx0, zero_add] at hΨ_res; exact hΨ_res
  -- Symmetric distance lower bound from `y_0`!
  exact hdist_x

/-- Distance lower bound from `y_0` to any `u < n` at index `k` of `twoSwitchedPathFrom sy`. -/
theorem twoSwitched_dist_y {H : PolyGraphFamily} {σ : WithTop ℕ} {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let halfL := L / 2
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
    let pathFrom := twoSwitchedPathFrom G N n nH
    ∀ sy ∈ [twoSwitchedY n L, twoSwitchedY n 0], ∀ u < n,
      ∀ k, (pathFrom sy).getD k 0 = u → k < (pathFrom sy).length →
      halfL + min k L ≤ (φ (twoSwitchedY n halfL) u).length := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  have hnot_bad : (!isValid3RegEven x.graph) = false := by simp [hvalid]
  have hnot_empty : x.graph.vertices.isEmpty = false := by
    have hn2 : 2 ≤ n := by
      simp only [isValid3RegEven_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid; exact hvalid.1.2
    cases hv : x.graph.vertices with
    | nil =>
      have : x.graph.distinctVertices = [] := by unfold Graph.distinctVertices; rw [hv]; rfl
      simp [n, this] at hn2
    | cons _ _ => rfl
  have hk_not : ¬ (3 * n / 2 ≤ x.bound) := by omega
  have hred : twoSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2,
       1 / (6 * (n : ℚ) ^ 2),
       twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
       24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
         ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))⟩ := by
    simp [twoSwitchedReduction_eq, hnot_empty, hnot_bad, hk_not, n]
  obtain ⟨hdyn_deg2, hβ_all_dyn, hNrem_symm, hNrem_lt, hNrem_int, hNrem_end_deg1, htrace_head,
    htrace_adj, hpath_nd, hpath_closed, hV_in_paths, hxy_reach, hpath_same, hpath_disj,
    hpath_last, hpath_inner_VU, hxx_not, hyy_not⟩ :=
    twoSwitched_trace_props hvalid hk hN hφ hcost
  rw [hred] at hN hφ hcost
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  set nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
  let isChainEdge (a b : ℕ) : Prop := twoSwitchedIsChainEdge n a b
  let Nrem (a b : ℕ) : Prop := twoSwitchedNrem G N n a b
  let traceNrem : ℕ → ℕ → ℕ → List ℕ := twoSwitchedTraceNrem G N n nH
  let pathFrom (s : ℕ) : List ℕ := twoSwitchedPathFrom G N n nH s
  change ∀ f prev cur, (traceNrem f prev cur).head? = some cur at htrace_head
  change ∀ f prev cur i, i < (traceNrem f prev cur).length - 1 →
    Nrem ((traceNrem f prev cur).getD i 0) ((traceNrem f prev cur).getD (i + 1) 0) at htrace_adj
  change ∀ a b, Nrem a b → Nrem b a at hNrem_symm
  change ∀ a b, Nrem a b → a < nH ∧ b < nH at hNrem_lt
  change ∀ a b, Nrem a b →
    ¬∃ j, 0 < j ∧ j < L ∧ (a = twoSwitchedX n j ∨ a = twoSwitchedY n j) at hNrem_int
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ a b, Nrem s a → Nrem s b → a = b at hNrem_end_deg1
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    (pathFrom s).Nodup at hpath_nd
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ a b, a ∈ pathFrom s → Nrem a b → b ∈ pathFrom s at hpath_closed
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∈ pathFrom s → ∀ z, z ∈ pathFrom s ↔ z ∈ pathFrom t at hpath_same
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    s ≠ t → t ∈ pathFrom s → (pathFrom s).getLast? = some t at hpath_last
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ z ∈ pathFrom s,
      z ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0] →
      z < n ∨ n + 6 * n * n + 2 ≤ z at hpath_inner_VU
  change twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L) at hxx_not
  change twoSwitchedY n 0 ∉ pathFrom (twoSwitchedY n L) at hyy_not
  have hpath_zero : ∀ s, ∀ h0 : 0 < (pathFrom s).length, (pathFrom s)[0]'h0 = s := fun s h0 => by
    have hh := htrace_head nH s s
    change (pathFrom s).head? = some s at hh
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hh
    exact Option.some.inj hh
  have hpath_adj : ∀ s i, i < (pathFrom s).length - 1 →
      Nrem ((pathFrom s).getD i 0) ((pathFrom s).getD (i + 1) 0) :=
    fun s i hi => htrace_adj nH s s i hi
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hvalid; exact hvalid.2
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have h2L : 2 * L = 6 * n * n := by dsimp [L]; ring
  have hdist_y : ∀ sy ∈ [twoSwitchedY n L, twoSwitchedY n 0], ∀ u < n,
      ∀ k, (pathFrom sy).getD k 0 = u → k < (pathFrom sy).length →
      halfL + min k L ≤ (φ (twoSwitchedY n halfL) u).length := by
    intro sy hsy u hu k hk_eq hk_lt
    -- Exact symmetric `Ψ_y` (swapping `x` and `y`)!
    have hmem : ⟨twoSwitchedY n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨u, hu, Or.inr rfl⟩
    have hval := (hφ _ (List.mem_append_left _ (List.mem_append_right _ hmem))).1
    have hall := hβ_all_dyn _ hmem
    let Ψy (z : ℕ) : ℕ :=
      let m := min k L
      if h : z ∈ pathFrom sy then
        let r := (pathFrom sy).idxOf z
        if r ≤ k then min (k - r) m else 0
      else if ∃ j ≤ L, z = twoSwitchedY n j then
        let j := z - (n + L + 1)
        min j (L - j) + m
      else if ∃ j ≤ L, z = twoSwitchedX n j then
        let j := z - n
        if twoSwitchedX n L ∈ pathFrom sy then min (L - j) m
        else if twoSwitchedX n 0 ∈ pathFrom sy then min j m
        else m
      else m
    -- Since `Ψy` is symmetric to `Ψ`, verify 1-Lipschitz identically:
    have hΨy_step : ∀ a b, G.HasDynamicLink N a b → Ψy a ≤ Ψy b + 1 := by
      intro a b hab
      by_cases heq : a = b
      · rw [heq]; omega
      have hsy_mem : sy ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy ⊢; tauto
      have hidx_get : ∀ (r : ℕ) (hr : r < (pathFrom sy).length),
          (pathFrom sy).idxOf ((pathFrom sy)[r]'hr) = r :=
        fun r hr => List.Nodup.idxOf_getElem (hpath_nd sy hsy_mem) r hr
      by_cases ha : a ∈ pathFrom sy
      · simp only [Ψy, ha, ↓reduceDIte]
        set r := (pathFrom sy).idxOf a
        by_cases hrk : r ≤ k
        · simp only [hrk, ↓reduceIte]
          by_cases hreq : r = k
          · rw [hreq]; simp
          by_cases hr0 : r = 0
          · have ha_sy : a = sy := by
              have hlt : 0 < (pathFrom sy).length := List.length_pos_of_mem ha
              have h0s := hpath_zero sy (by omega)
              have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
              have h0_eq : (pathFrom sy)[0]'hlt = a := by
                convert hget using 2; exact hr0.symm
              rw [h0s] at h0_eq; exact h0_eq.symm
            by_cases hch : isChainEdge a b
            · have hb_not : b ∉ pathFrom sy := by
                rw [ha_sy] at hch; obtain ⟨j, hj, hc⟩ := hch
                have hb_int : ∃ j', 0 < j' ∧ j' < L ∧ b = twoSwitchedY n j' := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                  rcases hsy with rfl | rfl <;>
                    rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
                    simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 h2
                  · omega
                  · omega
                  · omega
                  · exact ⟨L - 1, by omega, by omega, by simp only [twoSwitchedY_eq]; omega⟩
                  · omega
                  · omega
                  · exact ⟨1, by omega, by omega, by simp only [twoSwitchedY_eq]; omega⟩
                  · omega
                obtain ⟨j', hj1, hj2, rfl⟩ := hb_int
                intro hbm; obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hbm
                cases ib with
                | zero =>
                  have h0s := hpath_zero sy (by omega)
                  rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                  rcases hsy with rfl | rfl <;> simp only [twoSwitchedY_eq] at hib_eq <;> omega
                | succ ib' =>
                  have hadj := hpath_adj sy ib' (by omega)
                  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                    hib_eq] at hadj
                  exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', hj1, hj2, Or.inr rfl⟩
              have hb_y : ∃ j ≤ L, b = twoSwitchedY n j := by
                rw [ha_sy] at hch; obtain ⟨j, hj, hc⟩ := hch
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                rcases hsy with rfl | rfl <;>
                  rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
                  simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 h2
                · omega
                · omega
                · omega
                · exact ⟨j, by omega, h2⟩
                · omega
                · omega
                · exact ⟨j + 1, by omega, h2⟩
                · omega
              simp only [hb_not, ↓reduceDIte, hb_y, ↓reduceIte]; omega
            · have hnr : Nrem a b := ⟨hab, heq, hch⟩
              have hb_in : b ∈ pathFrom sy := hpath_closed sy hsy_mem a b ha hnr
              have hlen2 : 1 < (pathFrom sy).length := by
                have := List.idxOf_lt_length_of_mem ha; omega
              have h1 := hpath_adj sy 0 (by omega)
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hlen2] at h1
              have h0s := hpath_zero sy (by omega)
              rw [h0s] at h1
              have hb_eq : b = (pathFrom sy)[1]'hlen2 :=
                hNrem_end_deg1 sy hsy_mem b _ (ha_sy ▸ hnr) h1
              have hrb : (pathFrom sy).idxOf b = 1 := by rw [hb_eq, hidx_get 1 hlen2]
              simp only [hb_in, ↓reduceDIte, hrb, show 1 ≤ k by omega, ↓reduceIte]; omega
          · have ha_lt : r < (pathFrom sy).length := List.idxOf_lt_length_of_mem ha
            have ha_get : (pathFrom sy)[r]'ha_lt = a := List.getElem_idxOf ha_lt
            have hnr : Nrem a b := by
              refine ⟨hab, heq, fun hch => ?_⟩
              have hnot_ends : a ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
                twoSwitchedY n 0] := by
                intro hmem_e
                have hd1 := hNrem_symm _ _ (hpath_adj sy (r - 1) (by omega))
                have hd2 := hpath_adj sy r (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd1
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd2
                simp only [show r - 1 + 1 = r by omega, ha_get] at hd1; rw [ha_get] at hd2
                have h12 : (pathFrom sy)[r - 1]'(by omega) ≠ (pathFrom sy)[r + 1]'(by omega) :=
                  fun hc => by
                  have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sy
                    hsy_mem))
                    (a₁ := ⟨r - 1, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) hc)
                  dsimp only at this; omega
                exact h12 (hNrem_end_deg1 a hmem_e _ _ hd1 hd2)
              have ha_vu := hpath_inner_VU sy hsy_mem a ha hnot_ends
              obtain ⟨j, hj, ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩⟩ := hch <;>
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 <;> omega
            have hb_in : b ∈ pathFrom sy := hpath_closed sy hsy_mem a b ha hnr
            have hd1 := hNrem_symm _ _ (hpath_adj sy (r - 1) (by omega))
            have hd2 := hpath_adj sy r (by omega)
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd1
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd2
            simp only [show r - 1 + 1 = r by omega, ha_get] at hd1; rw [ha_get] at hd2
            have hb_eq : b = (pathFrom sy)[r - 1]'(by omega) ∨
              b = (pathFrom sy)[r + 1]'(by omega) := by
              by_contra hnone; push Not at hnone
              have h12 : (pathFrom sy)[r - 1]'(by omega) ≠ (pathFrom sy)[r + 1]'(by omega) :=
                fun hc => by
                have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sy
                  hsy_mem))
                  (a₁ := ⟨r - 1, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) hc); dsimp only at this; omega
              exact hdyn_deg2 a (hNrem_lt a b hnr).1 _ _ b h12 hnone.2.symm hnone.1.symm hd1.1
                hd2.1 hnr.1
            rcases hb_eq with rfl | rfl
            · have hrb := hidx_get (r - 1) (by omega)
              simp only [hb_in, ↓reduceDIte, hrb, show r - 1 ≤ k by omega, ↓reduceIte]; omega
            · have hrb := hidx_get (r + 1) (by omega)
              simp only [hb_in, ↓reduceDIte, hrb, show r + 1 ≤ k by omega, ↓reduceIte]; omega
        · simp [hrk]
      · simp only [Ψy, ha, ↓reduceDIte]
        by_cases hay : ∃ j ≤ L, a = twoSwitchedY n j
        · simp only [hay, ↓reduceIte]
          obtain ⟨j, hj, rfl⟩ := hay
          by_cases hb : b ∈ pathFrom sy
          · have hch : isChainEdge (twoSwitchedY n j) b := by
              by_contra hnc; exact ha (hpath_closed sy hsy_mem b _ hb (hNrem_symm _ _ ⟨hab, heq,
                hnc⟩))
            have hb_sy : b = sy := by
              obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
              cases ib with
              | zero =>
                have h0s := hpath_zero sy (by omega)
                exact hib_eq.symm.trans h0s
              | succ ib' =>
                exfalso
                have hadj := hpath_adj sy ib' (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                  hib_eq] at hadj
                obtain ⟨j', hj', hc⟩ := hch
                rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
                · by_cases hL : j' + 1 = L
                  · have hne_s : sy ≠ twoSwitchedY n L := fun h => by
                      rw [hL, ← h] at h2
                      have h0s := hpath_zero sy (by omega)
                      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sy
                        hsy_mem))
                        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                        (h0s.trans (hib_eq.trans h2).symm))
                      dsimp only at this; omega
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                    have hsy0 : sy = twoSwitchedY n 0 := hsy.resolve_left hne_s
                    have hyL_in : twoSwitchedY n L ∈ pathFrom (twoSwitchedY n 0) := by
                      rw [← hsy0, ← hL, ← h2]; exact hb
                    exact hyy_not ((hpath_same _ (by simp) _ (by simp) hyL_in _).mp
                      (List.mem_of_head? (htrace_head nH _ _)))
                  · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j' +
                    1, by omega, by omega, Or.inr h2⟩
                · by_cases h0 : j' = 0
                  · have hne_s : sy ≠ twoSwitchedY n 0 := fun h => by
                      rw [h0, ← h] at h2
                      have h0s := hpath_zero sy (by omega)
                      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sy
                        hsy_mem))
                        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                        (h0s.trans (hib_eq.trans h2).symm))
                      dsimp only at this; omega
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                    have hsyL : sy = twoSwitchedY n L := hsy.resolve_right hne_s
                    rw [hsyL, h2, h0] at hb; exact hyy_not hb
                  · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, hj', Or.inr h2⟩
            have hj1 : j = 1 ∨ j = L - 1 := by
              obtain ⟨j', hj', hc⟩ := hch; rw [hb_sy] at hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
              rcases hsy with rfl | rfl <;>
                rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1 h2 <;> omega
            have hlt : 0 < (pathFrom sy).length := List.length_pos_of_mem hb
            have h0s := hpath_zero sy hlt
            have hidx_b : (pathFrom sy).idxOf b = 0 := by
              rw [hb_sy]; have := hidx_get 0 hlt; rwa [h0s] at this
            simp only [hb, ↓reduceDIte, hidx_b, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
              min_eq_right (Nat.min_le_left k L)]
            rcases hj1 with rfl | rfl
            · simp only [show twoSwitchedY n 1 - (n + L + 1) =
              1 by simp only [twoSwitchedY_eq]; omega]
              omega
            · simp only [show twoSwitchedY n (L - 1) - (n + L + 1) = L - 1 by
                simp only [twoSwitchedY_eq]; omega]
              omega
          · simp only [hb, ↓reduceDIte]
            by_cases hch : isChainEdge (twoSwitchedY n j) b
            · obtain ⟨j', hj', hc⟩ := hch
              rcases hc with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
              · have hjj : j = j' := by simp only [twoSwitchedY_eq] at h1; omega
                subst hjj
                have hby : ∃ j'' ≤ L, twoSwitchedY n (j + 1) = twoSwitchedY n j'' :=
                  ⟨j + 1, by omega, rfl⟩
                simp only [hby, ↓reduceIte,
                  show twoSwitchedY n j - (n + L + 1) = j by simp only [twoSwitchedY_eq]; omega,
                  show twoSwitchedY n (j + 1) - (n + L + 1) =
                    j + 1 by simp only [twoSwitchedY_eq]; omega]
                omega
              · have hjj : j = j' + 1 := by simp only [twoSwitchedY_eq] at h1; omega
                subst hjj
                have hby : ∃ j'' ≤ L, twoSwitchedY n j' = twoSwitchedY n j'' := ⟨j', by omega, rfl⟩
                simp only [hby, ↓reduceIte,
                  show twoSwitchedY n (j' + 1) - (n + L + 1) =
                    j' + 1 by simp only [twoSwitchedY_eq]; omega,
                  show twoSwitchedY n j' - (n + L + 1) = j' by simp only [twoSwitchedY_eq]; omega]
                omega
            · have hj0L : j = 0 ∨ j = L := by
                by_contra h; push Not at h; exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega,
                  by omega, Or.inr rfl⟩
              have hΨa : min (twoSwitchedY n j - (n + L + 1)) (L - (twoSwitchedY n j - (n + L +
                1))) + min k L = min k L := by
                rcases hj0L with rfl | rfl <;> (simp only [twoSwitchedY_eq, L]; omega)
              rw [hΨa]
              split_ifs with hby hbx hxl hx0
              · omega
              · have hj'0 : b - n = 0 := by
                  obtain ⟨j', hj', rfl⟩ := hbx
                  by_cases h0 : j' = 0; · simp only [twoSwitchedX_eq]; omega
                  · by_cases hL : j' = L
                    · subst hL; exact absurd hxl hb
                    · exact absurd ⟨hab, heq, hch⟩ (fun hc => hNrem_int _ _ (hNrem_symm _ _ hc) ⟨j',
                      by omega, by omega, Or.inl rfl⟩)
                rw [hj'0]; simp
              · have hj'L : b - n = L := by
                  obtain ⟨j', hj', rfl⟩ := hbx
                  by_cases h0 : j' = 0
                  · subst h0; exact absurd hx0 hb
                  · by_cases hL : j' = L; · simp only [twoSwitchedX_eq]; omega
                    · exact absurd ⟨hab, heq, hch⟩ (fun hc => hNrem_int _ _ (hNrem_symm _ _ hc) ⟨j',
                      by omega, by omega, Or.inl rfl⟩)
                rw [hj'L]; simp
              · omega
              · omega
        · simp only [hay, ↓reduceIte]
          by_cases hax : ∃ j ≤ L, a = twoSwitchedX n j
          · simp only [hax, ↓reduceIte]
            obtain ⟨j, hj, rfl⟩ := hax
            have hj_eq : twoSwitchedX n j - n = j := by simp only [twoSwitchedX_eq]; omega
            rw [hj_eq]
            by_cases hb : b ∈ pathFrom sy
            · have hch : isChainEdge (twoSwitchedX n j) b := by
                by_contra hnc; exact ha (hpath_closed sy hsy_mem b _ hb (hNrem_symm _ _ ⟨hab, heq,
                  hnc⟩))
              obtain ⟨j', hj', hc⟩ := hch
              rcases hc with ⟨h1, rfl⟩ | ⟨rfl, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
              · have hjj : j = j' := by simp only [twoSwitchedX_eq] at h1; omega
                subst hjj
                have hL : j + 1 = L := by
                  by_contra hneL
                  obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
                  cases ib with
                  | zero =>
                    have h0s := hpath_zero sy (by omega)
                    rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                    rcases hsy with rfl | rfl <;>
                      simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hib_eq <;>
                      omega
                  | succ ib' =>
                    have hadj := hpath_adj sy ib' (by omega)
                    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                      hib_eq] at hadj
                    exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j +
                      1, by omega, by omega, Or.inl rfl⟩
                rw [hL] at hb; simp only [hb, ↓reduceIte]; have : L - j = 1 := by omega
                rw [this]; omega
              · have hjj : j = j' + 1 := by simp only [twoSwitchedX_eq] at h1; omega
                subst hjj
                have h0 : j' = 0 := by
                  by_contra hne0
                  obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
                  cases ib with
                  | zero =>
                    have h0s := hpath_zero sy (by omega)
                    rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                    rcases hsy with rfl | rfl <;>
                      simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hib_eq <;>
                      omega
                  | succ ib' =>
                    have hadj := hpath_adj sy ib' (by omega)
                    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                      hib_eq] at hadj
                    exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, by omega, Or.inl rfl⟩
                rw [h0] at hb
                have hnotL : twoSwitchedX n L ∉ pathFrom sy := by
                  intro hL
                  have hl1 := hpath_last sy hsy_mem _ (by simp) (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                    rcases hsy with rfl | rfl <;> simp only [twoSwitchedX_eq,
                      twoSwitchedY_eq] <;> omega)
                    hL
                  have hl2 := hpath_last sy hsy_mem _ (by simp) (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
                    rcases hsy with rfl | rfl <;> simp only [twoSwitchedX_eq,
                      twoSwitchedY_eq] <;> omega)
                    hb
                  rw [hl1] at hl2; have hc :=
                    Option.some.inj hl2; simp only [twoSwitchedX_eq] at hc; omega
                simp only [hnotL, hb, ↓reduceIte]; have : j' + 1 = 1 := by omega
                rw [this]; omega
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
              · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
            · simp only [hb, ↓reduceDIte]
              by_cases hch : isChainEdge (twoSwitchedX n j) b
              · obtain ⟨j', hj', hc⟩ := hch
                rcases hc with ⟨h1, rfl⟩ | ⟨rfl, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
                · have hjj : j = j' := by simp only [twoSwitchedX_eq] at h1; omega
                  subst hjj
                  have hby : ¬ ∃ j'' ≤ L, twoSwitchedX n (j + 1) = twoSwitchedY n j'' := by
                    rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
                  have hbx : ∃ j'' ≤ L, twoSwitchedX n (j + 1) = twoSwitchedX n j'' :=
                    ⟨j + 1, by omega, rfl⟩
                  simp only [hby, hbx, ↓reduceIte, show twoSwitchedX n (j + 1) - n =
                    j + 1 by simp only [twoSwitchedX_eq]; omega]
                  split_ifs <;> omega
                · have hjj : j = j' + 1 := by simp only [twoSwitchedX_eq] at h1; omega
                  subst hjj
                  have hby : ¬ ∃ j'' ≤ L, twoSwitchedX n j' = twoSwitchedY n j'' := by
                    rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
                  have hbx : ∃ j'' ≤ L, twoSwitchedX n j' = twoSwitchedX n j'' :=
                    ⟨j', by omega, rfl⟩
                  simp only [hby, hbx, ↓reduceIte, show twoSwitchedX n j' - n =
                    j' by simp only [twoSwitchedX_eq]; omega]
                  split_ifs <;> omega
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
                · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
              · have hb_not_x : ¬ ∃ j' ≤ L, b = twoSwitchedX n j' := by
                  rintro ⟨j', hj', rfl⟩
                  have hj0L : j = 0 ∨ j = L := by
                    by_contra h; push Not at h
                    exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega, by omega, Or.inl rfl⟩
                  have hj'0L : j' = 0 ∨ j' = L := by
                    by_contra h; push Not at h
                    exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hch⟩)
                      ⟨j', by omega, by omega, Or.inl rfl⟩
                  rcases hj0L with rfl | rfl <;> rcases hj'0L with rfl | rfl
                  · exact heq rfl
                  · exact hxx_not ((hpath_same _ (by simp) _ (by simp)
                      (hpath_closed _ (by simp) _ _ (List.mem_of_head? (htrace_head nH _ _))
                        ⟨hab, heq, hch⟩) _).mp (List.mem_of_head? (htrace_head nH _ _)))
                  · exact hxx_not (hpath_closed _ (by simp) _ _
                      (List.mem_of_head? (htrace_head nH _ _)) ⟨hab, heq, hch⟩)
                  · exact heq rfl
                simp only [hb_not_x, ↓reduceIte]; split_ifs <;> omega
          · simp only [hax, ↓reduceIte]
            have hnot_ch : ¬ isChainEdge a b := by
              rintro ⟨j, hj, ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
              · exact hax ⟨j, by omega, rfl⟩
              · exact hax ⟨j + 1, by omega, rfl⟩
              · exact hay ⟨j, by omega, rfl⟩
              · exact hay ⟨j + 1, by omega, rfl⟩
            have hnr : Nrem a b := ⟨hab, heq, hnot_ch⟩
            have hb_not : b ∉ pathFrom sy :=
              fun hbm => ha (hpath_closed sy hsy_mem b a hbm (hNrem_symm a b hnr))
            simp only [hb_not, ↓reduceDIte]
            split_ifs with hby hbx hxl hx0
            · omega
            · obtain ⟨j', hj', rfl⟩ := hbx
              have hj'0 : j' = 0 := by
                by_contra h0
                by_cases hL : j' = L
                · subst hL; exact hb_not hxl
                exact hNrem_int _ _ (hNrem_symm _ _ hnr) ⟨j', by omega, by omega, Or.inl rfl⟩
              subst hj'0; simp [show twoSwitchedX n 0 - n = 0 by simp only [twoSwitchedX_eq]; omega]
            · obtain ⟨j', hj', rfl⟩ := hbx
              have hj'L : j' = L := by
                by_contra hL
                by_cases h0 : j' = 0
                · subst h0; exact hb_not hx0
                exact hNrem_int _ _ (hNrem_symm _ _ hnr) ⟨j', by omega, by omega, Or.inl rfl⟩
              subst hj'L; simp [show twoSwitchedX n L - n = L by simp only [twoSwitchedX_eq]; omega]
            · omega
            · omega
    have hwalk_Ψy : ∀ cur (w : List AugmentedStep), FlowPath.IsValid G N cur u w →
        (∀ s ∈ w, s.isDynamic = true) → Ψy cur ≤ Ψy u + w.length := by
      intro cur w; induction w generalizing cur with
      | nil => intro hw _; simp only [FlowPath.isValid_nil] at hw; subst hw; simp
      | cons s rs ih =>
        intro hw hd; have hs := hd s List.mem_cons_self
        simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
        have h1 := hΨy_step cur s.next hw.1
        have h2 := ih s.next hw.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))
        simp only [List.length_cons]; omega
    have hΨy_res := hwalk_Ψy _ _ hval hall
    have hu_in : u ∈ pathFrom sy := by rw [← hk_eq]; exact ts_getD_mem_of_lt hk_lt
    have hu_idx : (pathFrom sy).idxOf u = k := by
      rw [← hk_eq, List.getD_eq_getElem _ _ hk_lt]
      have hsy_m : sy ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
          twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy ⊢; tauto
      exact List.Nodup.idxOf_getElem (hpath_nd sy hsy_m) k hk_lt
    have hΨyu : Ψy u = 0 := by simp [Ψy, hu_in, hu_idx]
    have hy0_not : twoSwitchedY n halfL ∉ pathFrom sy := by
      intro hmem; obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
      cases i with
      | zero =>
        have h0s := hpath_zero sy (by omega)
        rw [h0s] at hi_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
        rcases hsy with rfl | rfl <;> simp only [twoSwitchedY_eq] at hi_eq <;> omega
      | succ i' =>
        have hadj := hpath_adj sy i' (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
        exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨halfL, by omega, by omega, Or.inr rfl⟩
    have hΨyy0 : Ψy (twoSwitchedY n halfL) = halfL + min k L := by
      simp [Ψy, hy0_not, show ∃ j ≤ L, twoSwitchedY n halfL =
        twoSwitchedY n j from ⟨halfL, by omega, rfl⟩,
        show twoSwitchedY n halfL - (n + L + 1) =
          halfL by simp only [twoSwitchedY_eq]; omega]; omega
    rw [hΨyu, hΨyy0, zero_add] at hΨy_res; exact hΨy_res
  -- Now prove BOTH `x^+` and `x^-` connect to `{y^+, y^-}` (by ruling out the 1-bridge case via
  exact hdist_y

end Papers.arxiv_2401_13359
