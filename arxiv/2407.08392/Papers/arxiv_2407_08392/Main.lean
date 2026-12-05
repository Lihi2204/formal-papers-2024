module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.ShortCut
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 and Main Theorems 1 & 2 (`arXiv:2407.08392`)

Assembles Algorithm 1 (`fptTSPAlgo`) and proves the two main theorems of Bampis, Escoffier, and
Xefteris (`arXiv:2407.08392`):

* **Theorem 1 (`fptTSPAlgo_time_le`)**: Algorithm 1 runs in
  `O((3k)! · 8^k · n^4)` time (`≤ 135 * ((3k)! * 8^k * (n^4 + 1))` ticks in `TimeM ℕ`), where
  `k = numViolatingTriangles c` is the number of triangles violating the triangle inequality.
* **Theorem 2 (`fptTSPAlgo_isTour`, `fptTSPAlgo_approx_ratio`, `fptTSPAlgo_approx_optTourCost`)**:
  Algorithm 1 outputs a valid Hamiltonian tour of cost at most `2.5 · c(OPT)` for every symmetric,
  nonnegative, zero-diagonal TSP instance on `n` vertices.
* **Non-degenerate witness (`witness_nonmetric_5`)**: concrete 5-vertex non-metric instance with
  `k = 1` violating triangle, `|V^b| = 3` bad vertices, and `|V^g| = 2` good vertices jointly
  satisfying all hypotheses of Theorems 1 and 2.

## Main definitions

* `Papers.arxiv_2407_08392.fptTSPAlgo`: Algorithm 1 of `arXiv:2407.08392` in `TimeM ℕ`.

## Main results

* `fptTSPAlgo_time_le_badVertices`: time bound `O(|V^b|! · 2^|V^b| · n^4)`.
* `fptTSPAlgo_time_le`: Theorem 1 (`arXiv:2407.08392`, Section 3.1), `O((3k)! · 8^k · n^4)`.
* `fptTSPAlgo_isTour`: Algorithm 1 always returns a valid TSP tour (`IsTour n`).
* `fptTSPAlgo_approx_ratio`: Theorem 2 (`arXiv:2407.08392`, Section 3.2),
  `tourCost c (fptTSPAlgo c).ret ≤ (5 / 2 : ℝ) * tourCost c opt`.
* `fptTSPAlgo_approx_optTourCost`: `tourCost c (fptTSPAlgo c).ret ≤ (5 / 2 : ℝ) * optTourCost c`.
* `main_fpt_approx_tsp`: combined statement of Theorems 1 and 2.
* `witness_nonmetric_5`: concrete non-degenerate 5-vertex witness (`k = 1`, `|V^b| = 3`,
  `|V^g| = 2`).
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.VertexCover

/-! ### Generic timed minimum-cost search over a candidate list -/

/-- Evaluate a timed candidate generator `f` on every element of a list, keeping the minimum-cost
result and charging `1` comparison tick per candidate. -/
private noncomputable def evalBestOf {α β : Type*} (cost : β → ℝ) (f : α → TimeM ℕ β) :
    List α → Option β → TimeM ℕ (Option β)
  | [], best => pure best
  | a :: rest, best => do
      let x ← f a
      let _ ← TimeM.tick 1
      let best' := match best with
        | none => some x
        | some b => if cost x ≤ cost b then some x else some b
      evalBestOf cost f rest best'

private theorem evalBestOf_time_le {α β : Type*} (cost : β → ℝ) (f : α → TimeM ℕ β)
    (B : ℕ) :
    ∀ (L : List α) (best : Option β),
      (∀ a ∈ L, (f a).time ≤ B) →
      (evalBestOf cost f L best).time ≤ L.length * (B + 1)
  | [], _, _ => by simp [evalBestOf]
  | a :: rest, best, hB => by
    simp only [evalBestOf, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := hB a List.mem_cons_self
    have h2 := evalBestOf_time_le cost f B rest
      (match best with
        | none => some (f a).ret
        | some b => if cost (f a).ret ≤ cost b then some (f a).ret else some b)
      (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    nlinarith

private theorem evalBestOf_spec {α β : Type*} (cost : β → ℝ) (f : α → TimeM ℕ β)
    (P : β → Prop) :
    ∀ (L : List α) (best : Option β),
      (∀ a ∈ L, P (f a).ret) →
      (∀ b, best = some b → P b) →
      (L ≠ [] ∨ best ≠ none) →
      ∃ res, (evalBestOf cost f L best).ret = some res ∧ P res ∧
        (∀ b, best = some b → cost res ≤ cost b) ∧
        (∀ a ∈ L, cost res ≤ cost (f a).ret)
  | [], best, _, hPbest, hne => by
    cases best with
    | none => simp at hne
    | some b =>
      exact ⟨b, rfl, hPbest b rfl, fun b' hb' => by cases hb'; exact le_rfl,
        fun _ ha => by simp at ha⟩
  | a :: rest, best, hPL, hPbest, _ => by
    let x := (f a).ret
    let best' := match best with
      | none => some x
      | some b => if cost x ≤ cost b then some x else some b
    have hPbest' : ∀ b, best' = some b → P b := by
      intro b hb
      cases best with
      | none =>
        simp only [best', Option.some.injEq] at hb
        exact hb ▸ hPL a List.mem_cons_self
      | some b0 =>
        simp only [best'] at hb
        split_ifs at hb
        · simp only [Option.some.injEq] at hb; exact hb ▸ hPL a List.mem_cons_self
        · simp only [Option.some.injEq] at hb; exact hb ▸ hPbest b0 rfl
    have hne' : best' ≠ none := by
      cases best with
      | none => simp [best']
      | some b0 => simp only [best']; split_ifs <;> simp
    obtain ⟨res, hret, hPres, hle_best', hle_rest⟩ := evalBestOf_spec cost f P rest best'
      (fun y hy => hPL y (List.mem_cons_of_mem _ hy)) hPbest' (Or.inr hne')
    refine ⟨res, by simpa [evalBestOf, x, best'] using hret, hPres, ?_, ?_⟩
    · intro b hb
      subst hb
      simp only [best'] at hle_best'
      split_ifs at hle_best' with hle
      · exact (hle_best' x rfl).trans hle
      · exact hle_best' b rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · cases best with
        | none => exact hle_best' x rfl
        | some b0 =>
          simp only [best'] at hle_best'
          split_ifs at hle_best' with hle
          · exact hle_best' x rfl
          · exact (hle_best' b0 rfl).trans (le_of_not_ge hle)
      · exact hle_rest y hrest

/-! ### Step 2(a)–(f) single-partition subroutine and Algorithm 1 (`fptTSPAlgo`) -/

/-- Steps 2(a)–2(f) of Algorithm 1 for a single ordered partition `Q` of `V^b`. -/
private noncomputable def runPartition {n : ℕ} (c : Fin n → Fin n → ℝ)
    (isBad : Fin n → Bool) (Vg : List (Fin n)) (g0 : Fin n) (Q : List (List (Fin n))) :
    TimeM ℕ (List (Fin n)) := do
  let C := badCycleEdges Q
  let R := chainRoots Q
  let _ ← TimeM.tick (C.length + R.length)
  let F ← primRootedMSF c (Vg ++ R) R
  let O ← computeOddDegreeVerts (C ++ F)
  let M ← edmondsMinWeightPerfectMatching c O
  shortCut isBad g0 C F M

/-- **Algorithm 1 (`arXiv:2407.08392`, Section 3.1)**: FPT `2.5`-approximation algorithm for
non-metric TSP parameterized by the number `k` of violating triangles, implemented in `TimeM ℕ`. -/
noncomputable def fptTSPAlgo {n : ℕ} (c : Fin n → Fin n → ℝ) : TimeM ℕ (List (Fin n)) :=
  if hn : 0 < n then do
    let isBad ← computeBadVertices c
    let _ ← TimeM.tick n
    let Vb := (List.finRange n).filter isBad
    let Vg := (List.finRange n).filter fun v => !isBad v
    match Vb, Vg with
    | [], _ => metricChristofides hn c
    | b0 :: bs, [] => do
        let tours := allPerms (b0 :: bs)
        let best ← evalBestOf (tourCost c) (fun t => do let _ ← TimeM.tick n; pure t) tours none
        pure (best.getD (List.finRange n))
    | b0 :: bs, g0 :: gs => do
        let parts := (allPerms (b0 :: bs)).flatMap orderedPartitions
        let best ← evalBestOf (tourCost c) (runPartition c isBad (g0 :: gs) g0) parts none
        pure (best.getD (List.finRange n))
  else
    pure []

/-! ### Specification of `runPartition` -/

private theorem runPartition_spec_and_time {n : ℕ} (hn : 0 < n) {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {isBad : Fin n → Bool} (hisBad : ∀ v, isBad v = decide (v ∈ badVertices c))
    {Vg : List (Fin n)} (hVg_nd : Vg.Nodup)
    (hVg_mem : ∀ v, v ∈ Vg ↔ v ∈ goodVertices c)
    {g0 : Fin n} (hg0 : g0 ∈ goodVertices c)
    (hVb_ne : (badVertices c).Nonempty)
    {Q : List (List (Fin n))} (hQne : Q ≠ []) (hqne : ∀ q ∈ Q, q ≠ [])
    (hQflat : Q.flatten.Perm (badVertices c).toList) :
    let T := (runPartition c isBad Vg g0 Q).ret
    IsTour n T ∧
    (∀ opt : List (Fin n), IsTour n opt →
      ∀ D : TourDecomp c opt, D.badChains = Q →
        tourCost c T ≤ (5 / 2 : ℝ) * tourCost c opt) ∧
    (runPartition c isBad Vg g0 Q).time ≤ 130 * (n ^ 4 + 1) := by
  let C := badCycleEdges Q
  let R := chainRoots Q
  have hndQ : Q.flatten.Nodup := hQflat.nodup_iff.mpr (Finset.nodup_toList _)
  have hRnd : R.Nodup := nodup_chainRoots hndQ
  have hRne : R ≠ [] := by
    intro h0
    have hlen : R.length = Q.length := (chainRoots_eq_map_getLast hqne).1
    rw [h0] at hlen
    exact hQne (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
  have hR_sub : R.toFinset ⊆ badVertices c := by
    intro v hv
    have hm := mem_flatten_of_mem_chainRoots (List.mem_toFinset.mp hv)
    exact Finset.mem_toList.mp (hQflat.subset hm)
  have hdisj : ∀ x ∈ Vg, ∀ y ∈ R, x ≠ y := by
    intro x hx y hy hEq
    subst hEq
    exact (mem_goodVertices_iff c x).mp ((hVg_mem x).mp hx) (hR_sub (List.mem_toFinset.mpr hy))
  have hVgR_nd : (Vg ++ R).Nodup := List.nodup_append.mpr ⟨hVg_nd, hRnd, hdisj⟩
  have hVgR_fin : (Vg ++ R).toFinset = goodVertices c ∪ R.toFinset := by
    ext x
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, hVg_mem]
  have hVgR_len : (Vg ++ R).length ≤ n := by
    have h1 := List.toFinset_card_of_nodup hVgR_nd
    have h2 : (Vg ++ R).toFinset.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hClen : C.length ≤ n := by
    rw [show C = badCycleEdges Q from rfl, length_badCycleEdges, hQflat.length_eq,
      Finset.length_toList]
    have := Finset.card_le_card (Finset.subset_univ (badVertices c))
    simpa using this
  have hRlen : R.length ≤ (Vg ++ R).length := by simp
  have hF_min : IsMinRootedSpanningForest c (goodVertices c ∪ R.toFinset) R.toFinset
      (primRootedMSF c (Vg ++ R) R).ret := by
    rw [← hVgR_fin]
    exact primRootedMSF_isMinRootedSpanningForest hsymm hVgR_nd hRnd hRne
      (fun r hr => List.mem_append_right _ hr)
  let F := (primRootedMSF c (Vg ++ R) R).ret
  have hFlen : F.length ≤ n := by
    have h1 : F.length + R.toFinset.card = (goodVertices c ∪ R.toFinset).card :=
      hF_min.1.length_add_card
    have h2 : (goodVertices c ∪ R.toFinset).card ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ (goodVertices c ∪ R.toFinset))
      simpa using this
    omega
  let O := (computeOddDegreeVerts (C ++ F)).ret
  have hOeq : O = oddDegreeVerts (C ++ F) := computeOddDegreeVerts_ret (C ++ F)
  have hOnd : O.Nodup := hOeq ▸ nodup_oddDegreeVerts (C ++ F)
  have hOev : Even O.length := hOeq ▸ even_length_oddDegreeVerts (C ++ F)
  have hOlen : O.length ≤ n := hOeq ▸ length_oddDegreeVerts_le (C ++ F)
  have hMspec := edmondsMinWeightPerfectMatching_spec hnonneg hsymm hOnd hOev
  let M := (edmondsMinWeightPerfectMatching c O).ret
  have hMperm : (endpoints M).Perm (oddDegreeVerts (C ++ F)) := by
    rw [← hOeq]; exact hMspec.1
  have hMlen : M.length ≤ n := by
    have h1 : (endpoints M).length = O.length := hMspec.1.length_eq
    rw [length_endpoints] at h1; omega
  have hSC := shortCut_spec_and_time hsymm hnonneg hdiag hisBad hg0 hQflat hVb_ne hR_sub hF_min.1
    hMperm
  simp only [runPartition, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  change IsTour n (shortCut isBad g0 C F M).ret ∧
    (∀ opt : List (Fin n), IsTour n opt →
      ∀ D : TourDecomp c opt, D.badChains = Q →
        tourCost c (shortCut isBad g0 C F M).ret ≤ (5 / 2 : ℝ) * tourCost c opt) ∧
    (C.length + R.length) +
      ((primRootedMSF c (Vg ++ R) R).time +
        ((computeOddDegreeVerts (C ++ F)).time +
          ((edmondsMinWeightPerfectMatching c O).time + (shortCut isBad g0 C F M).time))) ≤
    130 * (n ^ 4 + 1)
  refine ⟨hSC.1, ?_, ?_⟩
  · intro opt hopt D hDQ
    have hcostH : edgeListCost c (C ++ F ++ M) ≤ (5 / 2 : ℝ) * tourCost c opt := by
      subst hDQ
      exact cost_multigraph_H_le hnonneg hdiag hopt D hF_min
        (fun M' hM' => hMspec.2.1 M' (hOeq.symm ▸ hM'))
    exact hSC.2.1.trans hcostH
  · have ht1 : (primRootedMSF c (Vg ++ R) R).time ≤ 4 * n ^ 2 := by
      have h1 := primRootedMSF_time_le c (Vg ++ R) R hRlen
      have h2 : (Vg ++ R).length ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hVgR_len 2
      nlinarith
    have ht2 : (computeOddDegreeVerts (C ++ F)).time = (C ++ F).length + n :=
      computeOddDegreeVerts_time (C ++ F)
    have ht3 : (edmondsMinWeightPerfectMatching c O).time ≤ 65 * (O.length ^ 4 + 1) :=
      hMspec.2.2
    have hO4 : O.length ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hOlen 4
    have ht4 : (shortCut isBad g0 C F M).time ≤ 18 * (C ++ F ++ M).length + 12 := hSC.2.2
    have hCFlen : (C ++ F).length ≤ 2 * n := by simp only [List.length_append]; omega
    have hCFMlen : (C ++ F ++ M).length ≤ 3 * n := by simp only [List.length_append]; omega
    have hn_le_n2 : n ≤ n ^ 2 := by
      have hpow : n ^ 2 = n * n := by ring
      rw [hpow]; nlinarith
    have hn2_le_n4 : n ^ 2 ≤ n ^ 4 := by
      have hpow : n ^ 4 = n ^ 2 * n ^ 2 := by ring
      rw [hpow]; nlinarith
    have hn_le_n4 : n ≤ n ^ 4 := hn_le_n2.trans hn2_le_n4
    omega

/-! ### Main Theorems 1 & 2 (`arXiv:2407.08392`) -/

/-- Combined internal specification proving tour validity, `2.5`-approximation ratio, and
`O(|V^b|! · 2^|V^b| · n^4)` running time for `fptTSPAlgo`. -/
private theorem fptTSPAlgo_master {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    IsTour n (fptTSPAlgo c).ret ∧
    (∀ opt : List (Fin n), IsTour n opt →
      tourCost c (fptTSPAlgo c).ret ≤ (5 / 2 : ℝ) * tourCost c opt) ∧
    (fptTSPAlgo c).time ≤
      135 * ((badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1)) := by
  by_cases hn : 0 < n
  · let isBad := (computeBadVertices c).ret
    have hisBad : ∀ v : Fin n, isBad v = decide (v ∈ badVertices c) := by
      intro v
      have hspec := computeBadVertices_spec hsymm v
      by_cases hv : v ∈ badVertices c
      · simp only [hv, decide_true]; exact hspec.mpr hv
      · simp only [hv, decide_false]
        exact Bool.eq_false_iff.mpr fun ht => hv (hspec.mp ht)
    let Vb := (List.finRange n).filter isBad
    let Vg := (List.finRange n).filter fun v => !isBad v
    have hVb_nd : Vb.Nodup := (List.nodup_finRange n).filter _
    have hVg_nd : Vg.Nodup := (List.nodup_finRange n).filter _
    have hVb_mem : ∀ v, v ∈ Vb ↔ v ∈ badVertices c := by
      intro v; simp [Vb, hisBad]
    have hVg_mem : ∀ v, v ∈ Vg ↔ v ∈ goodVertices c := by
      intro v; simp [Vg, hisBad, mem_goodVertices_iff]
    have hVb_perm : Vb.Perm (badVertices c).toList := by
      apply List.perm_of_nodup_nodup_toFinset_eq hVb_nd (Finset.nodup_toList _)
      ext v; simp [hVb_mem]
    have hVb_len : Vb.length = (badVertices c).card := by
      rw [hVb_perm.length_eq, Finset.length_toList]
    have hStep1_time : (computeBadVertices c).time = n ^ 3 := computeBadVertices_time c
    have hn_le_n2 : n ≤ n ^ 2 := by
      have hpow : n ^ 2 = n * n := by ring
      rw [hpow]; nlinarith
    have hn2_le_n4 : n ^ 2 ≤ n ^ 4 := by
      have hpow : n ^ 4 = n ^ 2 * n ^ 2 := by ring
      rw [hpow]; nlinarith
    have hn3_le_n4 : n ^ 3 ≤ n ^ 4 := by
      have hpow : n ^ 4 = n ^ 3 * n := by ring
      rw [hpow]; nlinarith
    have hn_le_n4 : n ≤ n ^ 4 := hn_le_n2.trans hn2_le_n4
    have hfac_pos : 1 ≤ (badVertices c).card.factorial * 2 ^ (badVertices c).card :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero (by positivity))
    simp only [fptTSPAlgo, hn, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    change IsTour n (match Vb, Vg with
        | [], _ => metricChristofides hn c
        | b0 :: bs, [] => do
            let tours := allPerms (b0 :: bs)
            let best ← evalBestOf (tourCost c)
              (fun t => do let _ ← TimeM.tick n; pure t) tours none
            pure (best.getD (List.finRange n))
        | b0 :: bs, g0 :: gs => do
            let parts := (allPerms (b0 :: bs)).flatMap orderedPartitions
            let best ← evalBestOf (tourCost c) (runPartition c isBad (g0 :: gs) g0) parts none
            pure (best.getD (List.finRange n))).ret ∧
      (∀ opt : List (Fin n), IsTour n opt →
        tourCost c (match Vb, Vg with
          | [], _ => metricChristofides hn c
          | b0 :: bs, [] => do
              let tours := allPerms (b0 :: bs)
              let best ← evalBestOf (tourCost c)
                (fun t => do let _ ← TimeM.tick n; pure t) tours none
              pure (best.getD (List.finRange n))
          | b0 :: bs, g0 :: gs => do
              let parts := (allPerms (b0 :: bs)).flatMap orderedPartitions
              let best ← evalBestOf (tourCost c) (runPartition c isBad (g0 :: gs) g0) parts none
              pure (best.getD (List.finRange n))).ret ≤ (5 / 2 : ℝ) * tourCost c opt) ∧
      (computeBadVertices c).time + (n + (match Vb, Vg with
        | [], _ => metricChristofides hn c
        | b0 :: bs, [] => do
            let tours := allPerms (b0 :: bs)
            let best ← evalBestOf (tourCost c)
              (fun t => do let _ ← TimeM.tick n; pure t) tours none
            pure (best.getD (List.finRange n))
        | b0 :: bs, g0 :: gs => do
            let parts := (allPerms (b0 :: bs)).flatMap orderedPartitions
            let best ← evalBestOf (tourCost c) (runPartition c isBad (g0 :: gs) g0) parts none
            pure (best.getD (List.finRange n))).time) ≤
      135 * ((badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1))
    cases hVb_eq : Vb with
    | nil =>
      dsimp only
      -- Case A: `V^b = ∅` (metric TSP) -> Christofides `3/2`-approximation
      have hmetric : badVertices c = ∅ := by
        ext v; simp [← hVb_mem v, hVb_eq]
      have hC := metricChristofides_spec_and_time hn hsymm hnonneg hdiag hmetric
      refine ⟨hC.1, fun opt hopt => ?_, ?_⟩
      · have h32 := hC.2.1 opt hopt
        have hnn := tourCost_nonneg hnonneg opt
        linarith
      · have htC := hC.2.2
        have hbase : 102 * (n ^ 4 + 1) ≤
            135 * ((badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1)) := by
          have h1 : n ^ 4 + 1 ≤
              (badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1) :=
            Nat.le_mul_of_pos_left _ hfac_pos
          omega
        omega
    | cons b0 bs =>
      have hVb_ne : (badVertices c).Nonempty := ⟨b0, (hVb_mem b0).mp (hVb_eq ▸ List.mem_cons_self)⟩
      cases hVg_eq : Vg with
      | nil =>
        dsimp only
        -- Case B: `V^g = ∅` (all vertices are bad, `|V^b| = n`): exact enumeration over `allPerms`
        have hVb_all : (b0 :: bs).Perm (List.finRange n) := by
          apply List.perm_of_nodup_nodup_toFinset_eq (hVb_eq ▸ hVb_nd) (List.nodup_finRange n)
          ext v
          simp only [List.mem_toFinset, List.mem_finRange, iff_true]
          have hnotg : v ∉ goodVertices c := by
            rw [← hVg_mem, hVg_eq]; simp
          rw [mem_goodVertices_iff, not_not] at hnotg
          exact hVb_eq ▸ (hVb_mem v).mpr hnotg
        let tours := allPerms (b0 :: bs)
        have htours_ne : tours ≠ [] := by
          intro h0
          have hm : (b0 :: bs) ∈ tours := mem_allPerms_iff.mpr (List.Perm.refl _)
          rw [h0] at hm; simp at hm
        have hbest := evalBestOf_spec (tourCost c)
          (fun t => do let _ ← TimeM.tick n; pure t) (IsTour n) tours none
          (fun t ht => (mem_allPerms_iff.mp ht).trans hVb_all)
          (fun _ h => by cases h) (Or.inl htours_ne)
        obtain ⟨res, hret, hres_tour, _, hres_le⟩ := hbest
        dsimp only [tours] at hret
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero,
          hret, Option.getD_some]
        refine ⟨hres_tour, fun opt hopt => ?_, ?_⟩
        · have hopt_mem : opt ∈ tours := mem_allPerms_iff.mpr (hopt.trans hVb_all.symm)
          have h1 := hres_le opt hopt_mem
          simp only [TimeM.ret_bind, TimeM.ret_pure] at h1
          have hnn := tourCost_nonneg hnonneg opt
          linarith
        · have ht_ev : (evalBestOf (tourCost c)
              (fun t => do let _ ← TimeM.tick n; pure t) (allPerms (b0 :: bs)) none).time ≤
              tours.length * (n + 1) :=
            evalBestOf_time_le (tourCost c)
              (fun t => do let _ ← TimeM.tick n; pure t) n tours none (fun _ _ => by simp)
          have htlen : tours.length = (badVertices c).card.factorial := by
            dsimp only [tours]
            rw [length_allPerms, ← hVb_eq, hVb_len]
          rw [htlen] at ht_ev
          have h1 : (badVertices c).card.factorial * (n + 1) ≤
              (badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1) := by
            have ha : 1 ≤ 2 ^ (badVertices c).card := Nat.pos_of_ne_zero (by positivity)
            have hb : (badVertices c).card.factorial ≤
                (badVertices c).card.factorial * 2 ^ (badVertices c).card :=
              Nat.le_mul_of_pos_right _ ha
            exact Nat.mul_le_mul hb (by omega)
          have h2 : n ^ 4 + 1 ≤
              (badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1) :=
            Nat.le_mul_of_pos_left _ hfac_pos
          omega
      | cons g0 gs =>
        dsimp only
        -- Case C: `V^b ≠ ∅` and `V^g ≠ ∅` (main case of Algorithm 1)
        have hVg_ne : (goodVertices c).Nonempty :=
          ⟨g0, (hVg_mem g0).mp (hVg_eq ▸ List.mem_cons_self)⟩
        have hg0 : g0 ∈ goodVertices c := (hVg_mem g0).mp (hVg_eq ▸ List.mem_cons_self)
        let parts := (allPerms (b0 :: bs)).flatMap orderedPartitions
        have hparts_mem : ∀ Q ∈ parts, Q ≠ [] ∧ (∀ q ∈ Q, q ≠ []) ∧
            Q.flatten.Perm (badVertices c).toList := by
          intro Q hQ
          obtain ⟨π, hπ, hQπ⟩ := List.mem_flatMap.mp hQ
          have hπ_perm : π.Perm (b0 :: bs) := mem_allPerms_iff.mp hπ
          have hπ_ne : π ≠ [] := by
            intro h0; have := hπ_perm.length_eq; rw [h0] at this; simp at this
          obtain ⟨hQne, hqne, hflat⟩ := (mem_orderedPartitions_iff hπ_ne).mp hQπ
          exact ⟨hQne, hqne, hflat ▸ hπ_perm.trans (hVb_eq ▸ hVb_perm)⟩
        have hparts_ne : parts ≠ [] := by
          intro h0
          have hm1 : (b0 :: bs) ∈ allPerms (b0 :: bs) := mem_allPerms_iff.mpr (List.Perm.refl _)
          have hm2 : [b0 :: bs] ∈ orderedPartitions (b0 :: bs) :=
            (mem_orderedPartitions_iff (List.cons_ne_nil b0 bs)).mpr
              ⟨List.cons_ne_nil _ _, fun q hq => by rw [List.mem_singleton.mp hq]; simp, by simp⟩
          have hm : [b0 :: bs] ∈ parts := List.mem_flatMap.mpr ⟨b0 :: bs, hm1, hm2⟩
          rw [h0] at hm; simp at hm
        have hRP : ∀ Q ∈ parts,
            IsTour n (runPartition c isBad (g0 :: gs) g0 Q).ret ∧
            (∀ opt : List (Fin n), IsTour n opt →
              ∀ D : TourDecomp c opt, D.badChains = Q →
                tourCost c (runPartition c isBad (g0 :: gs) g0 Q).ret ≤
                  (5 / 2 : ℝ) * tourCost c opt) ∧
            (runPartition c isBad (g0 :: gs) g0 Q).time ≤ 130 * (n ^ 4 + 1) := by
          intro Q hQ
          obtain ⟨hQne, hqne, hQflat⟩ := hparts_mem Q hQ
          exact runPartition_spec_and_time hn hsymm hnonneg hdiag hisBad (hVg_eq ▸ hVg_nd)
            (fun v => hVg_eq ▸ hVg_mem v) hg0 hVb_ne hQne hqne hQflat
        obtain ⟨res, hret, hres_tour, _, hres_le⟩ := evalBestOf_spec (tourCost c)
          (runPartition c isBad (g0 :: gs) g0) (IsTour n) parts none
          (fun Q hQ => (hRP Q hQ).1) (fun _ h => by cases h) (Or.inl hparts_ne)
        dsimp only [parts] at hret
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero,
          hret, Option.getD_some]
        refine ⟨hres_tour, fun opt hopt => ?_, ?_⟩
        · obtain ⟨D⟩ := exists_tourDecomp c hopt hVb_ne hVg_ne
          have hD_flat : D.badChains.flatten.Perm (b0 :: bs) :=
            (D.badChains_flatten_perm hopt).trans (hVb_eq ▸ hVb_perm.symm)
          have hD_flat_ne : D.badChains.flatten ≠ [] := by
            intro h0; have := hD_flat.length_eq; rw [h0] at this; simp at this
          have hD_in : D.badChains ∈ parts :=
            List.mem_flatMap.mpr
              ⟨D.badChains.flatten, mem_allPerms_iff.mpr hD_flat, D.badChains_mem_orderedPartitions⟩
          exact (hres_le D.badChains hD_in).trans ((hRP D.badChains hD_in).2.1 opt hopt D rfl)
        · have ht_ev : (evalBestOf (tourCost c) (runPartition c isBad (g0 :: gs) g0)
              ((allPerms (b0 :: bs)).flatMap orderedPartitions) none).time ≤
              parts.length * (130 * (n ^ 4 + 1) + 1) :=
            evalBestOf_time_le (tourCost c) (runPartition c isBad (g0 :: gs) g0)
              (130 * (n ^ 4 + 1)) parts none (fun Q hQ => (hRP Q hQ).2.2)
          have hparts_len : parts.length ≤
              (badVertices c).card.factorial * 2 ^ (badVertices c).card := by
            dsimp only [parts]
            rw [List.length_flatMap]
            have hbound : ∀ π ∈ allPerms (b0 :: bs),
                (orderedPartitions π).length ≤ 2 ^ (badVertices c).card := by
              intro π hπ
              have hπ_perm : π.Perm (b0 :: bs) := mem_allPerms_iff.mp hπ
              have hπ_len : π.length = (badVertices c).card := by
                rw [hπ_perm.length_eq, ← hVb_eq, hVb_len]
              have hπ_ne : π ≠ [] := by
                intro h0; rw [h0] at hπ_perm; have := hπ_perm.length_eq; simp at this
              rw [length_orderedPartitions hπ_ne, hπ_len]
              exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
            have hsum_le : ∀ (L : List (List (Fin n))) (M : ℕ),
                (∀ π ∈ L, (orderedPartitions π).length ≤ M) →
                (L.map fun π => (orderedPartitions π).length).sum ≤ L.length * M := by
              intro L M; induction L with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hM
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                have h1 := hM x List.mem_cons_self
                have h2 := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
                nlinarith
            have h1 := hsum_le (allPerms (b0 :: bs)) (2 ^ (badVertices c).card) hbound
            have hlen_b0 : (b0 :: bs).length = (badVertices c).card := by rw [← hVb_eq, hVb_len]
            rw [length_allPerms, hlen_b0] at h1
            exact h1
          have hprod : parts.length * (130 * (n ^ 4 + 1) + 1) ≤
              131 * ((badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1)) := by
            have h1 : 130 * (n ^ 4 + 1) + 1 ≤ 131 * (n ^ 4 + 1) := by omega
            have h2 := Nat.mul_le_mul hparts_len h1
            linarith
          have h2 : n ^ 4 + 1 ≤
              (badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1) :=
            Nat.le_mul_of_pos_left _ hfac_pos
          omega
  · -- Degenerate case `n = 0`
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [fptTSPAlgo, lt_self_iff_false, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨isTour_zero_nil, fun opt hopt => ?_, Nat.zero_le _⟩
    have hnil : opt = [] := by
      have := hopt.length_eq; simpa using this
    subst hnil
    simp

/-- Running time bound of Algorithm 1 in terms of `|V^b|`:
`O(|V^b|! · 2^|V^b| · n^4)`. -/
theorem fptTSPAlgo_time_le_badVertices {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    (fptTSPAlgo c).time ≤
      135 * ((badVertices c).card.factorial * 2 ^ (badVertices c).card * (n ^ 4 + 1)) :=
  (fptTSPAlgo_master hsymm hnonneg hdiag).2.2

/-- **Theorem 1 (`arXiv:2407.08392`, Section 3.1)**: Algorithm 1 runs in `O((3k)! · 8^k · n^4)`
time, where `k = numViolatingTriangles c` is the number of violating triangles. -/
theorem fptTSPAlgo_time_le {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    (fptTSPAlgo c).time ≤
      135 * ((3 * numViolatingTriangles c).factorial *
        8 ^ numViolatingTriangles c * (n ^ 4 + 1)) := by
  have hbase := fptTSPAlgo_time_le_badVertices hsymm hnonneg hdiag
  have hle : (badVertices c).card ≤ 3 * numViolatingTriangles c := card_badVertices_le_three_mul c
  have hfac : (badVertices c).card.factorial ≤ (3 * numViolatingTriangles c).factorial :=
    Nat.factorial_le hle
  have hpow : 2 ^ (badVertices c).card ≤ 8 ^ numViolatingTriangles c := by
    calc 2 ^ (badVertices c).card
        ≤ 2 ^ (3 * numViolatingTriangles c) := Nat.pow_le_pow_right (by omega) hle
      _ = (2 ^ 3) ^ numViolatingTriangles c := by rw [Nat.pow_mul]
      _ = 8 ^ numViolatingTriangles c := by norm_num
  have hprod : (badVertices c).card.factorial * 2 ^ (badVertices c).card ≤
      (3 * numViolatingTriangles c).factorial * 8 ^ numViolatingTriangles c :=
    Nat.mul_le_mul hfac hpow
  exact hbase.trans (Nat.mul_le_mul_left 135 (Nat.mul_le_mul_right _ hprod))

/-- Algorithm 1 always returns a valid Hamiltonian tour on `Fin n`. -/
theorem fptTSPAlgo_isTour {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    IsTour n (fptTSPAlgo c).ret :=
  (fptTSPAlgo_master hsymm hnonneg hdiag).1

/-- **Theorem 2 (`arXiv:2407.08392`, Section 3.2)**: Algorithm 1 achieves an approximation ratio
of `2.5` against every valid TSP tour `opt`. -/
theorem fptTSPAlgo_approx_ratio {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {opt : List (Fin n)} (hopt : IsTour n opt) :
    tourCost c (fptTSPAlgo c).ret ≤ (5 / 2 : ℝ) * tourCost c opt :=
  (fptTSPAlgo_master hsymm hnonneg hdiag).2.1 opt hopt

/-- **Theorem 2 (`arXiv:2407.08392`, Section 3.2)** stated directly against `optTourCost c`. -/
theorem fptTSPAlgo_approx_optTourCost {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    tourCost c (fptTSPAlgo c).ret ≤ (5 / 2 : ℝ) * optTourCost c := by
  obtain ⟨opt, hopt, hopt_eq⟩ := exists_optTour c
  rw [← hopt_eq]
  exact fptTSPAlgo_approx_ratio hsymm hnonneg hdiag hopt

/-- Combined headline theorem of `arXiv:2407.08392` (Theorems 1 & 2): Algorithm 1 computes a valid
TSP tour within a factor of `2.5` of optimal in `O((3k)! · 8^k · n^4)` time. -/
theorem main_fpt_approx_tsp {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    IsTour n (fptTSPAlgo c).ret ∧
    tourCost c (fptTSPAlgo c).ret ≤ (5 / 2 : ℝ) * optTourCost c ∧
    (fptTSPAlgo c).time ≤
      135 * ((3 * numViolatingTriangles c).factorial *
        8 ^ numViolatingTriangles c * (n ^ 4 + 1)) :=
  ⟨fptTSPAlgo_isTour hsymm hnonneg hdiag,
   fptTSPAlgo_approx_optTourCost hsymm hnonneg hdiag,
   fptTSPAlgo_time_le hsymm hnonneg hdiag⟩

/-! ### Concrete non-degenerate joint-hypothesis witness (`n = 5`, `k = 1`) -/

/-- A concrete symmetric, nonnegative, zero-diagonal non-metric cost matrix on `Fin 5` whose unique
violating triangle is `{0, 1, 2}` (edge `(0, 1)` has weight `4`, edges `(0, 2)` and `(1, 2)` have
weight `1`, and all edges incident to good vertices `3, 4` have weight `2`). -/
private def witnessCost5 (u v : Fin 5) : ℝ :=
  if u = v then 0
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 4
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1
  else 2

/-- Non-degenerate joint-hypothesis witness on `Fin 5` (`k = 1` violating triangle, `|V^b| = 3`
bad vertices, `|V^g| = 2` good vertices) simultaneously verifying all hypotheses and conclusions of
Theorems 1 and 2 (`main_fpt_approx_tsp`). -/
theorem witness_nonmetric_5 :
    ∃ c : Fin 5 → Fin 5 → ℝ,
      (∀ u v, c u v = c v u) ∧
      (∀ u v, 0 ≤ c u v) ∧
      (∀ v, c v v = 0) ∧
      numViolatingTriangles c = 1 ∧
      (badVertices c).card = 3 ∧
      (goodVertices c).card = 2 ∧
      IsTour 5 (fptTSPAlgo c).ret ∧
      tourCost c (fptTSPAlgo c).ret ≤ (5 / 2 : ℝ) * optTourCost c ∧
      (fptTSPAlgo c).time ≤
        135 * ((3 * numViolatingTriangles c).factorial *
          8 ^ numViolatingTriangles c * (5 ^ 4 + 1)) := by
  have hsymm : ∀ u v, witnessCost5 u v = witnessCost5 v u := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [witnessCost5]
  have hnonneg : ∀ u v, 0 ≤ witnessCost5 u v := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [witnessCost5]
  have hdiag : ∀ v, witnessCost5 v v = 0 := by
    intro v; simp [witnessCost5]
  have hviol_eq : violatingTriangles witnessCost5 = {({0, 1, 2} : Finset (Fin 5))} := by
    ext t
    rw [mem_violatingTriangles_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, u, hu, v, hv, w, hw, huv, huw, hvw, hlt⟩
      have hmem012 : u ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ v ∈ ({0, 1, 2} : Finset (Fin 5)) ∧
          w ∈ ({0, 1, 2} : Finset (Fin 5)) := by
        fin_cases u <;> fin_cases v <;> fin_cases w <;>
          simp [witnessCost5] at hlt huv huw hvw ⊢ <;> norm_num at hlt
      have hsub : ({u, v, w} : Finset (Fin 5)) ⊆ t := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hsub2 : ({u, v, w} : Finset (Fin 5)) ⊆ {0, 1, 2} := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hmem012.1
        · exact hmem012.2.1
        · exact hmem012.2.2
      have hcard_uvw : ({u, v, w} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvw]
        · simp [huv, huw]
      have hcard_012 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
      have heq1 : ({u, v, w} : Finset (Fin 5)) = t :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have heq2 : ({u, v, w} : Finset (Fin 5)) = {0, 1, 2} :=
        Finset.eq_of_subset_of_card_le hsub2 (by omega)
      exact heq1.symm.trans heq2
    · rintro rfl
      refine ⟨by decide, 0, by simp, 1, by simp, 2, by simp, by decide, by decide, by decide, ?_⟩
      simp [witnessCost5]; norm_num
  have hk : numViolatingTriangles witnessCost5 = 1 := by
    rw [numViolatingTriangles_eq_card, hviol_eq]; simp
  have hbad_eq : badVertices witnessCost5 = {0, 1, 2} := by
    ext x
    rw [mem_badVertices_iff, hviol_eq]
    simp
  have hbad_card : (badVertices witnessCost5).card = 3 := by
    rw [hbad_eq]; decide
  have hgood_card : (goodVertices witnessCost5).card = 2 := by
    have hunion := badVertices_union_goodVertices witnessCost5
    have hdisj := disjoint_badVertices_goodVertices witnessCost5
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hbad_card] at hsum
    omega
  obtain ⟨hT, hA, hTime⟩ := main_fpt_approx_tsp hsymm hnonneg hdiag
  exact ⟨witnessCost5, hsymm, hnonneg, hdiag, hk, hbad_card, hgood_card, hT, hA, hTime⟩

end Papers.arxiv_2407_08392
