module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_11874.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries (§2 of `arXiv:2410.11874`)

This module proves all mathematical results of Section 2 (*Preliminaries*) of `arXiv:2410.11874`
under standard Lean axioms:

* **§2.1–2.2.1 Algorithm 1 verification and space bound**: soundness and completeness of the
  depth-first traversal `dfsHelper` and `insertStep` for Moore site percolation (`main.tex:95–148`),
  monotonicity of percolation (`main.tex:184`), extremal occupancy thresholds `1 / n` and
  `1 - 2 / n` (`main.tex:186`), spanning-cluster merging at the terminal insertion
  (`main.tex:199`), and the `3 n^2 - 2 n = Θ(n^2)` space bound (`main.tex:218`).
* **§2.2.3–2.2.6 State/sequence spaces, log-linear model, and branching bounds**: state space
  cardinality `∑_{k=0}^{n^2} binom(n^2, k) = 2^(n^2)` (`main.tex:254`), sequence space product
  `∏_{k=0}^L n^2 = n^(2 L + 2)` with counterexample `prod_range_succ_sq_ne_two_mul_add_one` to
  `n^(2 L + 1)` (`main.tex:263`), cardinal
  comparison limit `lim_{n → ∞} n^(2 n) / 2^(n^2) = 0` (`main.tex:270–289`), terminal-state mean
  simplification (`main.tex:322`), log-linear regression algebra (`main.tex:397–502`), exact
  insertion cost linearity (`main.tex:627–639`), and branching-factor geometric sum and recurrence
  (`main.tex:642, 715–719`).
* **§2.2.8–2.2.9 Hyperbolic cluster ansatz, curvature invariance, Cesàro mean, harmonic insertion
  mean, and Gamma/Normal CDFs**: exact bounds `1 ≤ c(n, k) ≤ k` and boundary values
  `c(n, 0) = 0`, `c(n, 1) = 1`, `c(n, n^2) = n^2` (`main.tex:735`), first/second derivatives and
  signed curvature of `1 / (b - k)` and `a / (a - k + b)` (`main.tex:751–770`), horizontal shift
  invariance and complete real root set of `κ(k + α, a, b) = κ(k, a, b + β)` (`main.tex:773–943`),
  non-invariance of the curvature curve under changes in `a` together with a pointwise
  counterexample (`main.tex:948–988`), boundary fitting `b = 1, a = n^2` (`main.tex:994–1015`),
  worst-case quadratic roots (`main.tex:1030–1052`), Cesàro average of `c(n, k, ξ)` over
  `ξ ∈ [1, ∞)` including the boundary behavior at `k = n^2` (`main.tex:1069–1127`), harmonic
  insertion runtime `n^2 H_{n^2 + 1} / (n^2 + 1) = Θ(log n)` (`main.tex:1136–1141`), and exact
  Gamma and Gaussian CDF identities via `TauCeti` (`main.tex:1200–1229`).
-/

public section

namespace Papers.arxiv_2410_11874

open Asymptotics Filter Finset MeasureTheory PaperLib Topology

/-! ### §2.1–2.2.1 Algorithm 1 Soundness, Spanning Clusters, and Space Complexity -/

/-- Auxiliary invariant for `dfsHelper`: visited cells grow within `grid`, returning `true` implies
an occupied Moore path from `cur` to row `up`, and returning `false` marks every Moore neighbor of
every newly visited cell as visited (`main.tex:126–142`). -/
private lemma dfsHelper_spec {n : ℕ} (grid : Finset (Fin n × Fin n)) (up : ℕ) :
    ∀ (fuel : ℕ) (cur : Fin n × Fin n) (visited : Finset (Fin n × Fin n))
      (hcur : cur ∈ grid), cur ∉ visited → visited ⊆ grid → grid.card ≤ fuel + visited.card →
      let res := dfsHelper n grid up fuel cur visited
      visited ⊆ res.2 ∧ res.2 ⊆ grid ∧
        (res.1 = true → reachesRow n n grid ⟨cur, hcur⟩ up) ∧
        (res.1 = false → cur ∈ res.2 ∧
          ∀ u ∈ res.2 \ visited, ∀ w ∈ grid, (mooreGridGraph n n).Adj u w → w ∈ res.2)
  | 0, cur, visited, hcur, hnotv, hvsub, hfuel => by
    exfalso
    have hlt : visited.card < grid.card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hvsub, fun heq ↦ hnotv (heq ▸ hcur)⟩)
    omega
  | fuel + 1, cur, visited, hcur, hnotv, hvsub, hfuel => by
    simp only [dfsHelper_succ]
    split_ifs with hrow
    · exact ⟨Subset.rfl, hvsub, fun _ ↦ ⟨⟨cur, hcur⟩, hrow, SimpleGraph.Reachable.refl _⟩,
        fun hf ↦ by simp at hf⟩
    · set visited0 := insert cur visited
      have hv0_sub : visited0 ⊆ grid := insert_subset_iff.mpr ⟨hcur, hvsub⟩
      have hv0_card : visited0.card = visited.card + 1 := card_insert_of_notMem hnotv
      let stepFn (acc : Bool × Finset (Fin n × Fin n)) (d : ℤ × ℤ) :
          Bool × Finset (Fin n × Fin n) :=
        if acc.1 then acc
        else
          match stepMooreCell n cur d with
          | none => acc
          | some nxt =>
            if nxt ∈ grid ∧ nxt ∉ acc.2 then dfsHelper n grid up fuel nxt acc.2 else acc
      have hfold : ∀ (ds : List (ℤ × ℤ)) (_hds : ∀ d ∈ ds, d ∈ mooreOffsets)
          (acc : Bool × Finset (Fin n × Fin n)),
          visited0 ⊆ acc.2 → acc.2 ⊆ grid →
          (acc.1 = true → reachesRow n n grid ⟨cur, hcur⟩ up) →
          (acc.1 = false →
            (∀ u ∈ acc.2 \ visited0, ∀ w ∈ grid, (mooreGridGraph n n).Adj u w → w ∈ acc.2) ∧
            (∀ d, d ∉ ds → d ∈ mooreOffsets → ∀ w ∈ grid,
              stepMooreCell n cur d = some w → w ∈ acc.2)) →
          let out := ds.foldl stepFn acc
          visited0 ⊆ out.2 ∧ out.2 ⊆ grid ∧
            (out.1 = true → reachesRow n n grid ⟨cur, hcur⟩ up) ∧
            (out.1 = false →
              (∀ u ∈ out.2 \ visited0, ∀ w ∈ grid, (mooreGridGraph n n).Adj u w → w ∈ out.2) ∧
              (∀ d ∈ mooreOffsets, ∀ w ∈ grid, stepMooreCell n cur d = some w → w ∈ out.2)) := by
        intro ds
        induction ds with
        | nil =>
          intro _ acc h1 h2 h3 h4
          exact ⟨h1, h2, h3, fun hf ↦ ⟨(h4 hf).1, fun d hd ↦ (h4 hf).2 d (by simp) hd⟩⟩
        | cons d rest ih =>
          intro hds acc h1 h2 h3 h4
          have hd_in_mo : d ∈ mooreOffsets := hds d List.mem_cons_self
          have hrest_mo : ∀ d' ∈ rest, d' ∈ mooreOffsets :=
            fun d' hd' ↦ hds d' (List.mem_cons_of_mem d hd')
          simp only [List.foldl_cons]
          by_cases hacc : acc.1 = true
          · have hstep : stepFn acc d = acc := by simp [stepFn, hacc]
            rw [hstep]
            exact ih hrest_mo acc h1 h2 h3 fun hf ↦ by simp [hacc] at hf
          · have hf : acc.1 = false := Bool.eq_false_iff.mpr hacc
            rcases hopt : stepMooreCell n cur d with _ | nxt
            · have hstep : stepFn acc d = acc := by simp [stepFn, hf, hopt]
              rw [hstep]
              refine ih hrest_mo acc h1 h2 h3 fun _ ↦ ⟨(h4 hf).1, fun d' hd' hmo w hw hsw ↦ ?_⟩
              by_cases hdd : d' = d
              · subst hdd; rw [hopt] at hsw; simp at hsw
              · exact (h4 hf).2 d' (by simp [hdd, hd']) hmo w hw hsw
            · by_cases hcond : nxt ∈ grid ∧ nxt ∉ acc.2
              · have hstep : stepFn acc d = dfsHelper n grid up fuel nxt acc.2 := by
                  simp [stepFn, hf, hopt, hcond]
                rw [hstep]
                have hcard_ge : visited0.card ≤ acc.2.card := card_le_card h1
                have hrec := dfsHelper_spec grid up fuel nxt acc.2 hcond.1 hcond.2 h2 (by omega)
                have hadj : (mooreGridGraph n n).Adj cur nxt :=
                  (mooreGridGraph_adj_iff_mem_offsets cur nxt).mpr
                    (((stepMooreCell_eq_some_iff cur nxt d).mp hopt) ▸ hd_in_mo)
                refine ih hrest_mo _ (h1.trans hrec.1) hrec.2.1 (fun ht ↦ ?_) fun hrf ↦ ?_
                · rcases hrec.2.2.1 ht with ⟨v, hvrow, hreach⟩
                  have hedge : ((mooreGridGraph n n).induce (grid : Set _)).Adj
                      ⟨cur, hcur⟩ ⟨nxt, hcond.1⟩ := hadj
                  exact ⟨v, hvrow, hedge.reachable.trans hreach⟩
                · rcases hrec.2.2.2 hrf with ⟨hnxt_in, hclosed⟩
                  refine ⟨fun u hu w hw huw ↦ ?_, fun d' hd' hmo w hw hsw ↦ ?_⟩
                  · by_cases hua : u ∈ acc.2
                    · exact hrec.1 ((h4 hf).1 u (mem_sdiff.mpr ⟨hua, (mem_sdiff.mp hu).2⟩)
                        w hw huw)
                    · exact hclosed u (mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, hua⟩) w hw huw
                  · by_cases hdd : d' = d
                    · subst hdd; rw [hopt] at hsw; cases hsw; exact hnxt_in
                    · exact hrec.1 ((h4 hf).2 d' (by simp [hdd, hd']) hmo w hw hsw)
              · have hstep : stepFn acc d = acc := by simp [stepFn, hf, hopt, hcond]
                rw [hstep]
                refine ih hrest_mo acc h1 h2 h3 fun _ ↦ ⟨(h4 hf).1, fun d' hd' hmo w hw hsw ↦ ?_⟩
                by_cases hdd : d' = d
                · subst hdd; rw [hopt] at hsw; cases hsw
                  exact of_not_not fun hn ↦ hcond ⟨hw, hn⟩
                · exact (h4 hf).2 d' (by simp [hdd, hd']) hmo w hw hsw
      have hres := hfold mooreOffsets (fun _ h ↦ h) (false, visited0) Subset.rfl hv0_sub
        (by simp) fun _ ↦ ⟨fun u hu ↦ by simp at hu, fun d hnot hmem ↦ absurd hmem hnot⟩
      refine ⟨(subset_insert cur visited).trans hres.1, hres.2.1, hres.2.2.1, fun hf ↦ ?_⟩
      rcases hres.2.2.2 hf with ⟨hcl, hcur_nb⟩
      refine ⟨hres.1 (mem_insert_self cur visited), fun u hu w hw huw ↦ ?_⟩
      by_cases huc : u = cur
      · subst huc
        have hmo := (mooreGridGraph_adj_iff_mem_offsets u w).mp huw
        exact hcur_nb _ hmo w hw ((stepMooreCell_eq_some_iff u w _).mpr rfl)
      · have hu0 : u ∉ visited0 := by
          simp only [visited0, mem_insert, not_or]
          exact ⟨huc, (mem_sdiff.mp hu).2⟩
        exact hcl u (mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, hu0⟩) w hw huw

/-- Exact soundness and completeness of `helper(i, j, up)` (Algorithm 1, `main.tex:126–142`): on
any occupied cell `cur ∈ grid` with fresh `visited = ∅` and fuel `n * n`, `dfsHelper` returns
`true` if and only if `cur` is Moore-connected in `grid` to a cell in row `up`. -/
theorem dfsHelper_eq_true_iff_reachesRow {n : ℕ} (grid : Finset (Fin n × Fin n)) (up : ℕ)
    (cur : Fin n × Fin n) (hcur : cur ∈ grid) :
    (dfsHelper n grid up (n * n) cur ∅).1 = true ↔ reachesRow n n grid ⟨cur, hcur⟩ up := by
  have hcard : grid.card ≤ n * n + (∅ : Finset (Fin n × Fin n)).card := by
    simpa using (card_le_univ grid).trans (by simp)
  have hspec := dfsHelper_spec grid up (n * n) cur ∅ hcur (notMem_empty cur) (empty_subset _) hcard
  refine ⟨hspec.2.2.1, fun ⟨v, hvrow, hreach⟩ ↦ ?_⟩
  by_contra hne
  have hf : (dfsHelper n grid up (n * n) cur ∅).1 = false := Bool.eq_false_iff.mpr hne
  rcases hspec.2.2.2 hf with ⟨hcur_vis, hclosed⟩
  set vis := (dfsHelper n grid up (n * n) cur ∅).2
  have hv_vis : v.1 ∈ vis := by
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : {x // x ∈ grid}},
        ((mooreGridGraph n n).induce (grid : Set _)).Walk a b → a.1 ∈ vis → b.1 ∈ vis := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        exact ih (hclosed x.1 (by simpa using ha) y.1 y.2 hxy)
    exact hwalk p hcur_vis
  -- No cell in `vis` can lie in row `up`: verify by induction on fuel
  have hno_up : ∀ (fuel : ℕ) (c : Fin n × Fin n) (vs : Finset (Fin n × Fin n)),
      (∀ x ∈ vs, (x.1 : ℕ) ≠ up) →
      (dfsHelper n grid up fuel c vs).1 = false →
      ∀ x ∈ (dfsHelper n grid up fuel c vs).2, (x.1 : ℕ) ≠ up := by
    intro fuel
    induction fuel with
    | zero => intro c vs hvs _; exact hvs
    | succ f ihf =>
      intro c vs hvs hfalse
      simp only [dfsHelper_succ] at hfalse ⊢
      by_cases hc : (c.1 : ℕ) = up
      · simp [hc] at hfalse
      · simp only [hc, ↓reduceIte] at hfalse ⊢
        have hvs' : ∀ x ∈ insert c vs, (x.1 : ℕ) ≠ up := by
          intro x hx; rcases mem_insert.mp hx with rfl | h
          · exact hc
          · exact hvs x h
        have hfold_no : ∀ (ds : List (ℤ × ℤ)) (acc : Bool × Finset (Fin n × Fin n)),
            (∀ x ∈ acc.2, (x.1 : ℕ) ≠ up) →
            (ds.foldl (fun a d ↦ if a.1 then a else match stepMooreCell n c d with
              | none => a
              | some nxt => if nxt ∈ grid ∧ nxt ∉ a.2 then dfsHelper n grid up f nxt a.2 else a)
              acc).1 = false →
            ∀ x ∈ (ds.foldl (fun a d ↦ if a.1 then a else match stepMooreCell n c d with
              | none => a
              | some nxt => if nxt ∈ grid ∧ nxt ∉ a.2 then dfsHelper n grid up f nxt a.2 else a)
              acc).2, (x.1 : ℕ) ≠ up := by
          intro ds
          induction ds with
          | nil => intro acc hacc _; exact hacc
          | cons d rest ihr =>
            intro acc hacc hff
            simp only [List.foldl_cons] at hff ⊢
            by_cases ha : acc.1 = true
            · simp only [ha, ↓reduceIte] at hff ⊢
              exact ihr acc hacc hff
            · have haf : acc.1 = false := Bool.eq_false_iff.mpr ha
              simp only [haf, Bool.false_eq_true, ↓reduceIte] at hff ⊢
              rcases hopt : stepMooreCell n c d with _ | nxt
              · simp only [hopt] at hff ⊢
                exact ihr acc hacc hff
              · simp only [hopt] at hff ⊢
                by_cases hcond : nxt ∈ grid ∧ nxt ∉ acc.2
                · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hff ⊢
                  by_cases hsub : (dfsHelper n grid up f nxt acc.2).1 = true
                  · exfalso
                    have hstay : ∀ (l : List (ℤ × ℤ)) (q : Bool × Finset (Fin n × Fin n)),
                        q.1 = true →
                        (l.foldl (fun a d ↦ if a.1 then a else match stepMooreCell n c d with
                          | none => a
                          | some nxt =>
                            if nxt ∈ grid ∧ nxt ∉ a.2 then dfsHelper n grid up f nxt a.2 else a)
                          q).1 = true := by
                      intro l; induction l with
                      | nil => intro q hq; exact hq
                      | cons _ _ ihl =>
                        intro q hq
                        simp only [List.foldl_cons, hq, ↓reduceIte]
                        exact ihl q hq
                    have htr := hstay rest _ hsub
                    rw [htr] at hff; simp at hff
                  · exact ihr _ (ihf nxt acc.2 hacc (Bool.eq_false_iff.mpr hsub)) hff
                · simp only [hcond, ↓reduceIte] at hff ⊢
                  exact ihr acc hacc hff
        exact hfold_no mooreOffsets (false, insert c vs) hvs' hfalse
  exact hno_up (n * n) cur ∅ (by simp) hf v.1 hv_vis hvrow

/-- Monotonicity of site percolation under inserting additional elements (`main.tex:184`). -/
theorem percolates_mono {n m : ℕ} {S T : Finset (Fin n × Fin m)} (hST : S ⊆ T)
    (hS : percolates n m S) : percolates n m T := by
  rcases hS with ⟨u, v, hu, hv, hreach⟩
  refine ⟨⟨u.1, hST u.2⟩, ⟨v.1, hST v.2⟩, hu, hv, ?_⟩
  obtain ⟨p⟩ := hreach
  have hlift : ∀ {a b : {x // x ∈ S}},
      ((mooreGridGraph n m).induce (S : Set _)).Walk a b →
      ((mooreGridGraph n m).induce (T : Set _)).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hedge : ((mooreGridGraph n m).induce (T : Set _)).Adj
          ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩ := hxy
      exact hedge.reachable.trans ih
  exact hlift p

/-- **Algorithm 1 Insertion Correctness** (`main.tex:112–124, 161–164`): starting from any
consistent non-percolating state (`st.percolate = false` and `¬ percolates n n st.occupied`),
`insertStep n st cell` sets `percolate = true` if and only if the updated grid percolates. -/
theorem insertStep_percolate_iff {n : ℕ} (st : PercolationState n)
    (hflag : st.percolate = false) (hnot : ¬ percolates n n st.occupied)
    (cell : Fin n × Fin n) :
    (insertStep n st cell).percolate = true ↔
      percolates n n (insertStep n st cell).occupied := by
  simp only [insertStep_eq_ite]
  split_ifs with hmem
  · simp [hflag, hnot]
  · simp only [Bool.and_eq_true, dfsHelper_eq_true_iff_reachesRow _ _ cell (mem_insert_self _ _)]
    set G' := insert cell st.occupied
    constructor
    · rintro ⟨⟨u, hu, hru⟩, ⟨v, hv, hrv⟩⟩
      exact ⟨u, v, hu, hv, hru.symm.trans hrv⟩
    · rintro ⟨u, v, hu, hv, ⟨p⟩⟩
      -- Since `st.occupied` does not percolate, the walk `p` must visit `cell`
      have hhit : ⟨cell, mem_insert_self cell st.occupied⟩ ∈ p.support := by
        by_contra hmiss
        apply hnot
        have hall : ∀ w ∈ p.support, w.1 ∈ st.occupied := by
          intro w hw
          rcases mem_insert.mp w.2 with heq | hin
          · exfalso; apply hmiss
            have : w = ⟨cell, mem_insert_self cell st.occupied⟩ := Subtype.ext heq
            rwa [← this]
          · exact hin
        have hlift : ∀ {a b : {x // x ∈ G'}}
            (q : ((mooreGridGraph n n).induce (G' : Set _)).Walk a b),
            (∀ w ∈ q.support, w.1 ∈ st.occupied) →
            ∃ (ha : a.1 ∈ st.occupied) (hb : b.1 ∈ st.occupied),
              ((mooreGridGraph n n).induce (st.occupied : Set _)).Reachable
                ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q hq
          induction q with
          | nil =>
            have ha := hq _ (SimpleGraph.Walk.start_mem_support _)
            exact ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
          | @cons x y z hxy rest ih =>
            have hx := hq x (by simp)
            rcases ih (fun w hw ↦ hq w (by simp [hw])) with ⟨hy, hz, hrz⟩
            have hedge : ((mooreGridGraph n n).induce (st.occupied : Set _)).Adj
                ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hxy
            exact ⟨hx, hz, hedge.reachable.trans hrz⟩
        rcases hlift p hall with ⟨hu', hv', hr'⟩
        exact ⟨⟨u.1, hu'⟩, ⟨v.1, hv'⟩, hu, hv, hr'⟩
      have hcu : ((mooreGridGraph n n).induce (G' : Set _)).Reachable
          ⟨cell, mem_insert_self _ _⟩ u := (p.takeUntil _ hhit).reachable.symm
      have hcv : ((mooreGridGraph n n).induce (G' : Set _)).Reachable
          ⟨cell, mem_insert_self _ _⟩ v := (p.dropUntil _ hhit).reachable
      exact ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩

/-- Minimum-path terminal occupancy ratio `p_c = n / n^2 = 1 / n` (`main.tex:186`). -/
theorem occupancyRatio_of_card_eq_side {n : ℕ} (hn : 0 < n) {S : Finset (Fin n × Fin n)}
    (hS : S.card = n) :
    occupancyRatio n S = 1 / (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [occupancyRatio_eq_div, hS]
  field_simp

/-- Interior-filled occupancy ratio `p_c = (n^2 - 2 n) / n^2 = 1 - 2 / n` (`main.tex:186`). -/
theorem occupancyRatio_of_card_eq_interior {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : S.card = n ^ 2 - 2 * n) :
    occupancyRatio n S = 1 - 2 / (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := by positivity
  have hle : 2 * n ≤ n ^ 2 := by nlinarith
  rw [occupancyRatio_eq_div, hS, Nat.cast_sub hle]
  push_cast
  field_simp

/-- **Spanning-Cluster Merging Property** (`main.tex:199`): when an interior cell `cell` (not in
row `0` or row `n - 1`, with `n ≥ 3`) triggers percolation upon insertion into a non-percolating
grid `S`, `cell` has at least two distinct Moore neighbors `u₁, u₂ ∈ S` lying in distinct clusters
of `S` that reach row `0` and row `n - 1`, respectively. -/
theorem spanning_cluster_merge {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hnot : ¬ percolates n n S) {cell : Fin n × Fin n} (hnew : cell ∉ S)
    (hrow0 : (cell.1 : ℕ) ≠ 0) (hrown : (cell.1 : ℕ) ≠ n - 1)
    (hperc : percolates n n (insert cell S)) :
    ∃ (u₁ u₂ : {x // x ∈ S}), u₁ ≠ u₂ ∧
      (mooreGridGraph n n).Adj cell u₁.1 ∧ (mooreGridGraph n n).Adj cell u₂.1 ∧
      reachesRow n n S u₁ 0 ∧ reachesRow n n S u₂ (n - 1) ∧
      ¬ ((mooreGridGraph n n).induce (S : Set _)).Reachable u₁ u₂ := by
  set G' := insert cell S
  have hiff := insertStep_percolate_iff ⟨S, false⟩ rfl hnot cell
  simp only [insertStep_eq_ite, hnew, ↓reduceIte, Bool.and_eq_true,
    dfsHelper_eq_true_iff_reachesRow _ _ cell (mem_insert_self _ _)] at hiff
  rcases (hiff.mpr hperc) with ⟨⟨t, ht0, hrt⟩, ⟨b, hbn, hrb⟩⟩
  -- Extract a simple path (avoiding revisiting `cell`) from `cell` to any target `w ≠ cell`
  have hex_nb : ∀ (w : {x // x ∈ G'}) (hr : (w.1.1 : ℕ) ≠ (cell.1 : ℕ)),
      ((mooreGridGraph n n).induce (G' : Set _)).Reachable ⟨cell, mem_insert_self _ _⟩ w →
      ∃ u : {x // x ∈ S}, (mooreGridGraph n n).Adj cell u.1 ∧
        reachesRow n n S u (w.1.1 : ℕ) := by
    intro w hr hreach
    classical
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    cases p with
    | nil => exact absurd rfl hr
    | @cons _ y _ hcy rest =>
      have hy_ne : y.1 ≠ cell := hcy.1.symm
      have hyS : y.1 ∈ S := by
        rcases mem_insert.mp y.2 with h | h
        · exact absurd h hy_ne
        · exact h
      have hnodup := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
      have hall : ∀ z ∈ rest.support, z.1 ∈ S := by
        intro z hz
        rcases mem_insert.mp z.2 with heq | hin
        · exfalso; apply hnodup.2
          have : z = ⟨cell, mem_insert_self cell S⟩ := Subtype.ext heq
          rwa [← this]
        · exact hin
      have hlift : ∀ {a c : {x // x ∈ G'}}
          (q : ((mooreGridGraph n n).induce (G' : Set _)).Walk a c),
          (∀ z ∈ q.support, z.1 ∈ S) →
          ∀ (ha : a.1 ∈ S) (hc : c.1 ∈ S),
            ((mooreGridGraph n n).induce (S : Set _)).Reachable ⟨a.1, ha⟩ ⟨c.1, hc⟩ := by
        intro a c q hq ha hc
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x₁ x₂ x₃ h12 q' ih =>
          have hx2 : x₂.1 ∈ S := hq x₂ (by simp)
          have hedge : ((mooreGridGraph n n).induce (S : Set _)).Adj
              ⟨x₁.1, ha⟩ ⟨x₂.1, hx2⟩ := h12
          exact hedge.reachable.trans (ih (fun z hz ↦ hq z (by simp [hz])) hx2 hc)
      have hwS : w.1 ∈ S := hall w rest.end_mem_support
      exact ⟨⟨y.1, hyS⟩, hcy, ⟨w.1, hwS⟩, rfl, hlift rest hall hyS hwS⟩
  obtain ⟨u₁, hadj₁, hr₁⟩ := hex_nb t (by omega) hrt
  obtain ⟨u₂, hadj₂, hr₂⟩ := hex_nb b (by omega) hrb
  rw [ht0] at hr₁
  rw [hbn] at hr₂
  have hdisj : ¬ ((mooreGridGraph n n).induce (S : Set _)).Reachable u₁ u₂ := by
    intro h12
    rcases hr₁ with ⟨v₁, hv₁, hrv₁⟩
    rcases hr₂ with ⟨v₂, hv₂, hrv₂⟩
    exact hnot ⟨v₁, v₂, hv₁, hv₂, hrv₁.symm.trans (h12.trans hrv₂)⟩
  have hne : u₁ ≠ u₂ := fun heq ↦ hdisj (heq ▸ SimpleGraph.Reachable.refl u₁)
  exact ⟨u₁, u₂, hne, hadj₁, hadj₂, hr₁, hr₂, hdisj⟩

/-- **Space Complexity Bound** (`main.tex:218`): any occupancy set `S` disjoint from the top and
bottom rows has at most `n^2 - 2 n` cells (`n ≥ 2`), so grid + visited register + recursion stack
uses at most `3 n^2 - 2 n` memory units, which satisfies `algSpaceUnits n = Θ(n^2)`. -/
theorem space_complexity_bound {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n × Fin n))
    (htop : ∀ p ∈ S, (p.1 : ℕ) ≠ 0) (hbot : ∀ p ∈ S, (p.1 : ℕ) ≠ n - 1) :
    S.card ≤ n ^ 2 - 2 * n ∧ n ^ 2 + n ^ 2 + S.card ≤ algSpaceUnits n := by
  let topRow : Finset (Fin n × Fin n) := univ.image fun j : Fin n ↦ (⟨0, by omega⟩, j)
  let botRow : Finset (Fin n × Fin n) := univ.image fun j : Fin n ↦ (⟨n - 1, by omega⟩, j)
  have htop_card : topRow.card = n := by
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_fin]
  have hbot_card : botRow.card = n := by
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_fin]
  have htb_disj : Disjoint topRow botRow := by
    rw [disjoint_left]
    intro p h1 h2
    rcases mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases mem_image.mp h2 with ⟨_, _, heq⟩
    have := congrArg (fun q : Fin n × Fin n ↦ (q.1 : ℕ)) heq
    dsimp at this; omega
  have hS_disj : Disjoint S (topRow ∪ botRow) := by
    rw [disjoint_left]
    intro p hp htb
    rcases mem_union.mp htb with h1 | h2
    · rcases mem_image.mp h1 with ⟨_, _, rfl⟩; exact htop _ hp rfl
    · rcases mem_image.mp h2 with ⟨_, _, rfl⟩; exact hbot _ hp rfl
  have htot : (S ∪ (topRow ∪ botRow)).card ≤ n ^ 2 := by
    calc (S ∪ (topRow ∪ botRow)).card ≤ (univ : Finset (Fin n × Fin n)).card := card_le_univ _
      _ = n ^ 2 := by simp [sq]
  rw [card_union_of_disjoint hS_disj, card_union_of_disjoint htb_disj, htop_card, hbot_card] at htot
  have h1 : S.card ≤ n ^ 2 - 2 * n := by omega
  have h2n : 2 * n ≤ n ^ 2 := by nlinarith
  exact ⟨h1, by rw [algSpaceUnits_eq_sub]; omega⟩

/-- Asymptotic space complexity `algSpaceUnits n = 3 n^2 - 2 n = Θ(n^2)` (hence `O(n^2)`,
`main.tex:218`). -/
theorem algSpaceUnits_isTheta_sq :
    (fun n : ℕ ↦ (algSpaceUnits n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨IsBigO.of_bound 3 (Eventually.of_forall fun n ↦ ?_), IsBigO.of_bound 1 ?_⟩
  · have hle : algSpaceUnits n ≤ 3 * n ^ 2 := _root_.Nat.sub_le _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    exact_mod_cast hle
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : 2 * n ≤ 2 * n ^ 2 := by nlinarith
    have hle : n ^ 2 ≤ algSpaceUnits n := by rw [algSpaceUnits]; omega
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast hle

/-! ### §2.2.3 State Space and Sequence Space (`main.tex:254–291`) -/

/-- **State Space Cardinality** (`main.tex:254`):
`|S_n| = ∑_{k=0}^{n^2} binom(n^2, k) = 2^(n^2)`. -/
theorem card_squareStateSpace (n : ℕ) :
    (stateSpace n n).card = ∑ k ∈ range (n ^ 2 + 1), (n ^ 2).choose k ∧
      ∑ k ∈ range (n ^ 2 + 1), (n ^ 2).choose k = 2 ^ (n ^ 2) := by
  refine ⟨?_, _root_.Nat.sum_range_choose (n ^ 2)⟩
  rw [_root_.Nat.sum_range_choose, stateSpace_eq_univ, card_univ, Fintype.card_finset,
    Fintype.card_prod,
    Fintype.card_fin, sq]

/-- **Counterexample to literal Eq. (2)** (`main.tex:263`,
  see `README.md` `## Formalization Notes`):
for `n = 3` and `I(n) = 2`, `∏_{k=0}^2 n^2 = 729 ≠ 243 = n^(2 * 2 + 1)`. -/
theorem prod_range_succ_sq_ne_two_mul_add_one :
    ∏ _k ∈ range (2 + 1), (3 : ℕ) ^ 2 ≠ 3 ^ (2 * 2 + 1) := by
  decide

/-- **Repaired Sequence Space Cardinality** (`main.tex:263`):
`|S'_n(L)| = ∏_{k=0}^L n^2 = n^(2 * L + 2)`. -/
theorem card_boundedSeqSpace_eq (n L : ℕ) :
    (boundedSeqSpace n L).card = ∏ _k ∈ range (L + 1), n ^ 2 ∧
      ∏ _k ∈ range (L + 1), n ^ 2 = n ^ (2 * L + 2) := by
  refine ⟨?_, ?_⟩
  · simp only [boundedSeqSpace_eq_univ, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_prod,
      prod_const, card_range, sq]
  · rw [prod_const, card_range, ← pow_mul, show 2 * (L + 1) = 2 * L + 2 by ring]

/-- Logarithm-to-linear ratio limit `lim_{n → ∞} ln(n) / n = 0` (`main.tex:282`). -/
theorem tendsto_log_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- Log-difference divergence `lim_{n → ∞} (2 n ln n - n^2 ln 2) = -∞` (`main.tex:278–282`). -/
theorem tendsto_log_seq_sub_log_state_atBot :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ^ 2 * Real.log 2)
      atTop atBot := by
  have hfactor : Tendsto
      (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ)) - Real.log 2)
      atTop (𝓝 (-Real.log 2)) := by
    simpa using (tendsto_log_div_nat.const_mul 2).sub tendsto_const_nhds
  have hneg : -Real.log 2 < 0 := neg_lt_zero.mpr (Real.log_pos one_lt_two)
  have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine (Tendsto.atTop_mul_neg hneg hsq hfactor).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Cardinal Comparison Limit** (`main.tex:270, 288`):
`lim_{n → ∞} n^(2 n) / 2^(n^2) = 0`. -/
theorem tendsto_seq_card_div_state_card :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (2 * n)) / ((2 : ℝ) ^ (n ^ 2))) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp tendsto_log_seq_sub_log_state_atBot).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Function.comp_apply, Real.exp_sub]
  congr 1
  · rw [show 2 * (n : ℝ) * Real.log (n : ℝ) =
      Real.log (n : ℝ) * ((2 * n : ℕ) : ℝ) by push_cast; ring,
      ← Real.rpow_def_of_pos hnp, Real.rpow_natCast]
  · rw [show (n : ℝ) ^ 2 * Real.log 2 = Real.log 2 * ((n ^ 2 : ℕ) : ℝ) by push_cast; ring,
      ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]

/-! ### §2.2.4–2.2.6 Average Runtime Identity, Log-Linear Model,
  and Branching (`main.tex:322–719`) -/

/-- Terminal-state state-space average cancellation (`main.tex:322`). -/
theorem terminal_state_average_simplification {n m : ℕ}
    (T : Finset (Fin n × Fin m) → ℝ) :
    (∑ S ∈ stateSpace n m, terminalIndicator n m S * T S) /
        (((stateSpace n m).card : ℝ) *
          ((∑ S ∈ stateSpace n m, terminalIndicator n m S) / ((stateSpace n m).card : ℝ))) =
      (∑ S ∈ stateSpace n m, terminalIndicator n m S * T S) /
        (∑ S ∈ stateSpace n m, terminalIndicator n m S) := by
  have hne : ((stateSpace n m).card : ℝ) ≠ 0 := by
    simp only [stateSpace_eq_univ, card_univ, Fintype.card_finset]
    positivity
  rw [mul_div_cancel₀ _ hne]

/-- Log-linear power-law transformation `ln(b * n^x) = ln b + x * ln n` and inverse identity
`exp(x * ln n + ln b) = b * n^x` (`main.tex:397, 403`). -/
theorem log_linear_model_identities {b n x : ℝ} (hb : 0 < b) (hn : 0 < n) :
    Real.log (b * n ^ x) = Real.log b + x * Real.log n ∧
      Real.exp (x * Real.log n + Real.log b) = b * n ^ x := by
  refine ⟨?_, ?_⟩
  · rw [Real.log_mul hb.ne' (Real.rpow_pos_of_pos hn x).ne', Real.log_rpow hn]
  · rw [Real.exp_add, Real.exp_log hb, mul_comm x (Real.log n), ← Real.rpow_def_of_pos hn,
      mul_comm]

/-- Asymptotic scale invariance of the inverse-transformed linear fit:
`exp(x * ln n + ln b) = Θ(n^x)` for `b > 0` (`main.tex:495, 501`). -/
theorem exp_log_linear_isTheta_rpow {b x : ℝ} (hb : 0 < b) :
    (fun n : ℕ ↦ Real.exp (x * Real.log (n : ℝ) + Real.log b)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ x) := by
  have hcongr : (fun n : ℕ ↦ Real.exp (x * Real.log (n : ℝ) + Real.log b)) =ᶠ[atTop]
      (fun n : ℕ ↦ b * (n : ℝ) ^ x) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (log_linear_model_identities hb (by positivity)).2
  exact hcongr.trans_isTheta (IsTheta.const_mul_left hb.ne' isTheta_rfl)

/-- Exact linear-reset insertion cost identity `4 t c + 2 t' c = (4 t + 2 t') c = Θ(c)` for
positive elementary-operation times `t, t' > 0` (`main.tex:627, 632, 638`). -/
theorem linear_reset_insertion_isTheta {α : Type*} {l : Filter α} (c : α → ℝ)
    {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    (fun x ↦ 4 * t * c x + 2 * t' * c x) =Θ[l] c := by
  have heq : (fun x ↦ 4 * t * c x + 2 * t' * c x) = fun x ↦ (4 * t + 2 * t') * c x := by
    ext x; ring
  rw [heq]
  exact IsTheta.const_mul_left (by linarith) isTheta_rfl

/-- **Counterexample to literal branching geometric sum** (`main.tex:642`, see `README.md`
`## Formalization Notes`): for `b = 2, m = 2`, `1 + b + b^2 = 7 ≠ 3 = (b^2 - 1) / (b - 1)`. -/
theorem branching_geom_sum_ne_pow_m :
    (∑ j ∈ range (2 + 1), (2 : ℝ) ^ j) ≠ ((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) - 1) := by
  norm_num [sum_range_succ]

/-- **Repaired branching geometric sum and asymptotic bound** (`main.tex:642`): for `b > 1`,
`∑_{j=0}^m b^j = (b^(m + 1) - 1) / (b - 1)` and `(fun m ↦ ∑_{j=0}^m b^j) =Θ[atTop] (b ^ ·)`. -/
theorem branching_geom_sum_and_isTheta {b : ℝ} (hb : 1 < b) :
    (∀ m : ℕ, ∑ j ∈ range (m + 1), b ^ j = (b ^ (m + 1) - 1) / (b - 1)) ∧
      (fun m : ℕ ↦ ∑ j ∈ range (m + 1), b ^ j) =Θ[atTop] (fun m : ℕ ↦ b ^ m) := by
  have hform : ∀ m : ℕ, ∑ j ∈ range (m + 1), b ^ j = (b ^ (m + 1) - 1) / (b - 1) :=
    fun m ↦ geom_sum_eq hb.ne' (m + 1)
  refine ⟨hform, ?_, ?_⟩
  · refine IsBigO.of_bound (b / (b - 1)) (Eventually.of_forall fun m ↦ ?_)
    have hbp : 0 < b ^ m := by positivity
    have hsp : 0 ≤ (b ^ (m + 1) - 1) / (b - 1) :=
      div_nonneg (sub_nonneg.mpr (one_le_pow₀ hb.le)) (by linarith)
    rw [hform m, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsp, abs_of_pos hbp,
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith), pow_succ']
    linarith
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun m ↦ ?_)
    have hbp : 0 < b ^ m := by positivity
    have hle : b ^ m ≤ ∑ j ∈ range (m + 1), b ^ j :=
      single_le_sum (fun j _ ↦ by positivity) (mem_range.mpr (_root_.Nat.lt_succ_self m))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hbp,
      abs_of_nonneg (le_trans hbp.le hle), one_mul]
    exact hle

/-- Branching-factor recurrence solution `T(b, 1) = b`, `T(b, d + 1) = b + b * T(b, d)` implies
`T(b, d) = ∑_{j=1}^d b^j = O(b^d)` (`main.tex:715–718`). -/
theorem branching_recurrence_solution {b : ℝ} (hb : 1 < b) (T : ℕ → ℝ)
    (h1 : T 1 = b) (hrec : ∀ d ≥ 1, T (d + 1) = b + b * T d) :
    (∀ d ≥ 1, T d = ∑ j ∈ Icc 1 d, b ^ j) ∧ T =O[atTop] (fun d : ℕ ↦ b ^ d) := by
  have hsol : ∀ d ≥ 1, T d = ∑ j ∈ Icc 1 d, b ^ j := by
    intro d hd
    induction d, hd using _root_.Nat.le_induction with
    | base => simp [h1]
    | succ m hm ih =>
      rw [hrec m hm, ih, mul_sum]
      have hshift : ∑ j ∈ Icc 1 m, b * b ^ j = ∑ k ∈ Icc 2 (m + 1), b ^ k := by
        refine sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, mem_Icc.mpr ⟨by have := mem_Icc.mp hk; omega,
            by have := mem_Icc.mp hk; omega⟩, by have := mem_Icc.mp hk; omega⟩)
          fun j _ ↦ by rw [pow_succ']
        have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hsplit : Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hshift, hsplit, sum_insert (by simp [mem_Icc]), pow_one]
  refine ⟨hsol, ?_⟩
  have hbig := (branching_geom_sum_and_isTheta hb).2.1
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hbig
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hle : ∑ j ∈ Icc 1 d, b ^ j ≤ ∑ j ∈ range (d + 1), b ^ j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_range.mpr (by have := mem_Icc.mp hj; omega))
      fun j _ _ ↦ by positivity
  have hnn : 0 ≤ ∑ j ∈ Icc 1 d, b ^ j := sum_nonneg fun j _ ↦ by positivity
  rw [hsol d hd, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
    abs_of_nonneg (le_trans hnn hle)]
  exact hle

/-! ### §2.2.8 Exact Cluster Bounds, Hyperbolic Curvature, Cesàro & Harmonic Means -/

/-- Exact cluster count inequalities on any nonempty `S`: `1 ≤ clusterCount n m S ≤ S.card`. -/
theorem one_le_clusterCount_and_le_card {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hS : S.Nonempty) :
    1 ≤ clusterCount n m S ∧ clusterCount n m S ≤ S.card := by
  classical
  rcases hS with ⟨x, hx⟩
  set G := (mooreGridGraph n m).induce (S : Set (Fin n × Fin m))
  have hne : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨x, hx⟩⟩
  have hsurj : Function.Surjective G.connectedComponentMk := Quot.mk_surjective
  have hle : Fintype.card G.ConnectedComponent ≤ Fintype.card {y // y ∈ S} :=
    Fintype.card_le_of_surjective _ hsurj
  simp only [clusterCount_eq_card, Fintype.card_coe] at hle ⊢
  exact ⟨Fintype.card_pos, hle⟩

/-- **Exact 2D Average Cluster Size Constraints** (`main.tex:735`):
`c(n, 0) = 0`, `c(n, 1) = 1` (`n ≥ 1`), `c(n, n^2) = n^2` (`n ≥ 1`), and
`1 ≤ c(n, k) ≤ k` for every `1 ≤ k ≤ n^2`. -/
theorem avgClusterSize_fundamental_constraints {n : ℕ} (hn : 1 ≤ n) :
    avgClusterSize n n 0 = 0 ∧
      avgClusterSize n n 1 = 1 ∧
      avgClusterSize n n (n ^ 2) = (n : ℝ) ^ 2 ∧
      ∀ k, 1 ≤ k → k ≤ n ^ 2 → 1 ≤ avgClusterSize n n k ∧ avgClusterSize n n k ≤ (k : ℝ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [avgClusterSize_eq_div, totalClusterSize_eq]
  · -- `k = 1`: every singleton state has exactly `1` cluster
    have h1 : ∀ S ∈ statesOfCard n n 1, clusterCount n n S = 1 := by
      intro S hS
      have hc : S.card = 1 := (mem_filter.mp hS).2
      have hne : S.Nonempty := card_pos.mp (by omega)
      have hb := one_le_clusterCount_and_le_card hne
      omega
    have hN : totalClusterCount n n 1 = n * n := by
      rw [totalClusterCount_eq_sum, sum_congr rfl h1, sum_const, card_statesOfCard,
        _root_.Nat.choose_one_right, smul_eq_mul, mul_one]
    have hnn : (n : ℝ) * (n : ℝ) ≠ 0 := by positivity
    rw [avgClusterSize_eq_div, totalClusterSize_eq, hN, one_mul, _root_.Nat.choose_one_right,
      div_self (by exact_mod_cast (show n * n ≠ 0 by positivity))]
  · -- `k = n^2`: the unique full state `univ` is connected, so it has `1` cluster
    have hfull : statesOfCard n n (n ^ 2) = {univ} := by
      ext S
      simp only [statesOfCard_eq_filter, mem_filter, mem_univ, true_and, mem_singleton, sq]
      exact ⟨fun h ↦ eq_univ_of_card S (by simpa using h), fun h ↦ by subst h; simp⟩
    have hconn : ((mooreGridGraph n n).induce ((univ : Finset (Fin n × Fin n)) : Set _)).Connected
      := by
      let U : Finset (Fin n × Fin n) := univ
      let c0 : {x : Fin n × Fin n // x ∈ U} :=
        ⟨((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)), mem_univ _⟩
      refine { preconnected := ?_, nonempty := ⟨c0⟩ }
      have hrow : ∀ (i : ℕ) (hi : i < n) (j : Fin n),
          ((mooreGridGraph n n).induce (U : Set _)).Reachable
            ⟨((⟨0, by omega⟩ : Fin n), j), mem_univ _⟩
            ⟨((⟨i, hi⟩ : Fin n), j), mem_univ _⟩ := by
        intro i; induction i with
        | zero => intro _ _; exact SimpleGraph.Reachable.refl _
        | succ r ihr =>
          intro hr j
          have hedge : ((mooreGridGraph n n).induce (U : Set _)).Adj
              ⟨((⟨r, by omega⟩ : Fin n), j), mem_univ _⟩
              ⟨((⟨r + 1, hr⟩ : Fin n), j), mem_univ _⟩ :=
            ⟨fun h ↦ by
                have h1 := congrArg (fun p : Fin n × Fin n ↦ (p.1 : ℕ)) h
                dsimp at h1; omega,
              by dsimp; rw [abs_le]; omega, by simp⟩
          exact (ihr (by omega) j).trans hedge.reachable
      have hcol : ∀ (j : ℕ) (hj : j < n),
          ((mooreGridGraph n n).induce (U : Set _)).Reachable
            c0 ⟨((⟨0, by omega⟩ : Fin n), (⟨j, hj⟩ : Fin n)), mem_univ _⟩ := by
        intro j; induction j with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ r ihr =>
          intro hr
          have hedge : ((mooreGridGraph n n).induce (U : Set _)).Adj
              ⟨((⟨0, by omega⟩ : Fin n), (⟨r, by omega⟩ : Fin n)), mem_univ _⟩
              ⟨((⟨0, by omega⟩ : Fin n), (⟨r + 1, hr⟩ : Fin n)), mem_univ _⟩ :=
            ⟨fun h ↦ by
                have h2 := congrArg (fun p : Fin n × Fin n ↦ (p.2 : ℕ)) h
                dsimp at h2; omega,
              by simp, by dsimp; rw [abs_le]; omega⟩
          exact (ihr (by omega)).trans hedge.reachable
      intro u v
      have hu := (hcol u.1.2.1 u.1.2.2).trans (hrow u.1.1.1 u.1.1.2 u.1.2)
      have hv := (hcol v.1.2.1 v.1.2.2).trans (hrow v.1.1.1 v.1.1.2 v.1.2)
      exact hu.symm.trans hv
    have hcc1 : clusterCount n n univ = 1 := by
      simp only [clusterCount_eq_card]
      set Gu := (mooreGridGraph n n).induce ((univ : Finset (Fin n × Fin n)) : Set _)
      refine Fintype.card_eq_one_iff.mpr
        ⟨Gu.connectedComponentMk ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), mem_univ _⟩, fun a ↦ ?_⟩
      induction a using SimpleGraph.ConnectedComponent.ind with | h u =>
      exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected u _)
    rw [avgClusterSize_eq_div, totalClusterSize_eq, totalClusterCount_eq_sum, hfull, sum_singleton,
      hcc1,
      ← sq, _root_.Nat.choose_self]
    simp
  · intro k hk1 hk2
    have hchoose_pos : 0 < (n * n).choose k :=
      _root_.Nat.choose_pos (by simpa [sq] using hk2)
    have hN_lo : (n * n).choose k ≤ totalClusterCount n n k := by
      calc (n * n).choose k = ∑ _S ∈ statesOfCard n n k, 1 := by simp [card_statesOfCard]
        _ ≤ ∑ S ∈ statesOfCard n n k, clusterCount n n S := sum_le_sum fun S hS ↦
            (one_le_clusterCount_and_le_card (card_pos.mp (by rw [(mem_filter.mp hS).2]; omega))).1
    have hN_hi : totalClusterCount n n k ≤ totalClusterSize n n k := by
      refine sum_le_sum fun S hS ↦
        (one_le_clusterCount_and_le_card (card_pos.mp (by rw [(mem_filter.mp hS).2]; omega))).2
    have hN_pos : (0 : ℝ) < (totalClusterCount n n k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hchoose_pos hN_lo
    refine ⟨(one_le_div hN_pos).mpr (by exact_mod_cast hN_hi), (div_le_iff₀ hN_pos).mpr ?_⟩
    rw [totalClusterSize_eq, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN_lo) (Nat.cast_nonneg k)

/-- First derivative, second derivative, and signed curvature of `c_1(k; a, b) = a / (a - k + b)`
(`main.tex:765, 769`), specializing at `a = 1` to `c_0(k) = 1 / (b - k)` (`main.tex:755, 759`). -/
theorem hyperbolicCluster_deriv_and_curvature {a b k : ℝ} (hden : a - k + b ≠ 0) :
    deriv (hyperbolicCluster a b) k = a / (a - k + b) ^ 2 ∧
      deriv (deriv (hyperbolicCluster a b)) k = 2 * a / (a - k + b) ^ 3 ∧
      graphCurvature (hyperbolicCluster a b) k = hyperbolicCurvature a b k := by
  have hd1 : ∀ x : ℝ, a - x + b ≠ 0 →
      HasDerivAt (hyperbolicCluster a b) (a / (a - x + b) ^ 2) x := by
    intro x hx
    have hg : HasDerivAt (fun t ↦ a - t + b) (-1) x := by
      simpa using ((hasDerivAt_id' x).const_sub a).add_const b
    have hinv := (hg.inv hx).const_mul a
    convert hinv using 1
    · ext t; simp [hyperbolicCluster_eq_div, div_eq_mul_inv]
    · ring
  have h1 : deriv (hyperbolicCluster a b) k = a / (a - k + b) ^ 2 := (hd1 k hden).deriv
  have hev : deriv (hyperbolicCluster a b) =ᶠ[𝓝 k] fun x ↦ a / (a - x + b) ^ 2 := by
    have hopen : IsOpen {x : ℝ | a - x + b ≠ 0} :=
      isOpen_ne.preimage ((continuous_const.sub continuous_id).add continuous_const)
    filter_upwards [hopen.mem_nhds hden] with x hx
    exact (hd1 x hx).deriv
  have hd2 : HasDerivAt (fun x ↦ a / (a - x + b) ^ 2) (2 * a / (a - k + b) ^ 3) k := by
    have hg : HasDerivAt (fun t ↦ a - t + b) (-1) k := by
      simpa using ((hasDerivAt_id' k).const_sub a).add_const b
    have hsq : HasDerivAt (fun t ↦ (a - t + b) ^ 2) (2 * (a - k + b) * (-1)) k :=
      (hg.mul hg).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sq (a - t + b))
        |>.congr_deriv (by ring)
    have hinv := (hsq.inv (pow_ne_zero 2 hden)).const_mul a
    convert hinv using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp
  have h2 : deriv (deriv (hyperbolicCluster a b)) k = 2 * a / (a - k + b) ^ 3 :=
    (hd2.congr_of_eventuallyEq hev).deriv
  refine ⟨h1, h2, ?_⟩
  rw [graphCurvature_eq_div, h1, h2, hyperbolicCurvature_eq_div, div_pow, ← pow_mul, div_div]

/-- Derivatives and curvature of `c_0(k) = 1 / (b - k)` (`main.tex:755, 759`). -/
theorem shiftedReciprocal_deriv_and_curvature {b k : ℝ} (hden : b - k ≠ 0) :
    deriv (shiftedReciprocal b) k = 1 / (b - k) ^ 2 ∧
      deriv (deriv (shiftedReciprocal b)) k = 2 / (b - k) ^ 3 ∧
      graphCurvature (shiftedReciprocal b) k =
        2 / ((1 + 1 / (b - k) ^ 4) ^ ((3 : ℝ) / 2) * (b - k) ^ 3) := by
  have heq : shiftedReciprocal b = hyperbolicCluster 1 (b - 1) := by
    ext x; simp only [shiftedReciprocal_eq_div, hyperbolicCluster_eq_div]; congr 1; ring
  have hsub : (1 : ℝ) - k + (b - 1) = b - k := by ring
  have h := hyperbolicCluster_deriv_and_curvature (a := 1) (b := b - 1) (k := k) (by rwa [hsub])
  rw [heq, h.1, h.2.1, h.2.2, hyperbolicCurvature_eq_div, hsub]
  refine ⟨rfl, by ring, by rw [one_pow, mul_one, mul_comm ((b - k) ^ 3)]⟩

/-- Horizontal translation identity `c_1(k; a, b + α) = c_1(k - α; a, b)` (`main.tex:773`). -/
theorem hyperbolicCluster_shift (a b k α : ℝ) :
    hyperbolicCluster a (b + α) k = hyperbolicCluster a b (k - α) := by
  simp only [hyperbolicCluster_eq_div]; congr 1; ring

/-- **Complete Real Solution Classification for Offset Curvature Invariance**
(`main.tex:777–943`): for `a > 0` and nonzero denominators `u₁ = a - (k + α) + b` and
`u₂ = a - k + b + β`, `hyperbolicCurvature a b (k + α) = hyperbolicCurvature a (b + β) k` holds
if and only if `α = -β` or `α = (a - k + b) - a / (a - k + b + β)` (while the two sign-flipped
roots `2(a - k + b) + β` and `(a - k + b) + a / (a - k + b + β)` are excluded by `a > 0`). -/
theorem hyperbolicCurvature_offset_eq_iff {a b k α β : ℝ} (ha : 0 < a)
    (hu₁ : a - (k + α) + b ≠ 0) (hu₂ : a - k + b + β ≠ 0) :
    hyperbolicCurvature a b (k + α) = hyperbolicCurvature a (b + β) k ↔
      α = -β ∨ α = (a - k + b) - a / (a - k + b + β) := by
  set u₁ : ℝ := a - (k + α) + b
  set u₂ : ℝ := a - k + b + β
  have hrpow : ∀ u : ℝ, u ≠ 0 →
      u ^ 3 * (1 + a ^ 2 / u ^ 4) ^ ((3 : ℝ) / 2) =
        (Real.sqrt (u ^ 4 + a ^ 2) / u) ^ 3 := by
    intro u hu
    have hu4 : 0 < u ^ 4 := by positivity
    have hsum : 0 < u ^ 4 + a ^ 2 := by positivity
    have h1 : 1 + a ^ 2 / u ^ 4 = (u ^ 4 + a ^ 2) / u ^ 4 := by field_simp
    have h32 : ∀ y : ℝ, 0 ≤ y → y ^ ((3 : ℝ) / 2) = (Real.sqrt y) ^ 3 := by
      intro y hy
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num
    have hsqrt_u4 : Real.sqrt (u ^ 4) = u ^ 2 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg u)]
    rw [h1, h32 _ (by positivity), Real.sqrt_div hsum.le, hsqrt_u4, div_pow, div_pow]
    field_simp
  have hpos1 : 0 < u₁ ^ 4 + a ^ 2 := by positivity
  have hpos2 : 0 < u₂ ^ 4 + a ^ 2 := by positivity
  have hden1 : (Real.sqrt (u₁ ^ 4 + a ^ 2) / u₁) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (div_ne_zero (Real.sqrt_pos.mpr hpos1).ne' hu₁)
  have hden2 : (Real.sqrt (u₂ ^ 4 + a ^ 2) / u₂) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (div_ne_zero (Real.sqrt_pos.mpr hpos2).ne' hu₂)
  have hcube_inj : ∀ x y : ℝ, x ^ 3 = y ^ 3 ↔ x = y := fun x y ↦
    ⟨fun h ↦ (Odd.strictMono_pow (n := 3) (by decide)).injective h, fun h ↦ h ▸ rfl⟩
  simp only [hyperbolicCurvature_eq_div]
  have hu2_eq : a - k + (b + β) = u₂ := by simp only [u₂]; ring
  have hrew1 : u₁ ^ 3 * (1 + a ^ 2 / u₁ ^ 4) ^ ((3 : ℝ) / 2) =
      (Real.sqrt (u₁ ^ 4 + a ^ 2) / u₁) ^ 3 := hrpow u₁ hu₁
  have hrew2 : u₂ ^ 3 * (1 + a ^ 2 / u₂ ^ 4) ^ ((3 : ℝ) / 2) =
      (Real.sqrt (u₂ ^ 4 + a ^ 2) / u₂) ^ 3 := hrpow u₂ hu₂
  rw [hu2_eq, hrew1, hrew2, div_eq_div_iff hden1 hden2, mul_eq_mul_left_iff,
    or_iff_left (by linarith : 2 * a ≠ 0), hcube_inj]
  constructor
  · intro heq
    have hsame_sign : 0 < u₁ * u₂ := by
      have hs1 : 0 < Real.sqrt (u₁ ^ 4 + a ^ 2) := Real.sqrt_pos.mpr hpos1
      have hs2 : 0 < Real.sqrt (u₂ ^ 4 + a ^ 2) := Real.sqrt_pos.mpr hpos2
      have hmul : Real.sqrt (u₂ ^ 4 + a ^ 2) * u₁ = Real.sqrt (u₁ ^ 4 + a ^ 2) * u₂ :=
        (div_eq_div_iff hu₂ hu₁).mp heq
      rcases lt_or_gt_of_ne hu₂ with hneg | hpos
      · have : u₁ < 0 := by nlinarith
        nlinarith
      · have : 0 < u₁ := by nlinarith
        nlinarith
    have hsq := congrArg (· ^ 2) heq
    rw [div_pow, div_pow, Real.sq_sqrt hpos1.le, Real.sq_sqrt hpos2.le,
      div_eq_div_iff (pow_ne_zero 2 hu₂) (pow_ne_zero 2 hu₁)] at hsq
    have hfact : (u₂ ^ 2 - u₁ ^ 2) * (a ^ 2 - u₂ ^ 2 * u₁ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h1 | h2
    · have hu_eq : u₁ = u₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h1).symm with h | h
        · exact h
        · exfalso
          rw [h, neg_mul] at hsame_sign
          have hnn : 0 ≤ u₂ * u₂ := mul_self_nonneg u₂
          linarith
      left; simp only [u₁, u₂] at hu_eq; linarith
    · have hu_mul : u₁ * u₂ = a := by
        have hsq' : (u₁ * u₂) ^ 2 = a ^ 2 := by
          rw [mul_pow, mul_comm (u₁ ^ 2)]
          exact (sub_eq_zero.mp h2).symm
        exact (sq_eq_sq₀ hsame_sign.le ha.le).mp hsq'
      right
      have hu1_eq : u₁ = a / u₂ := (eq_div_iff hu₂).mpr hu_mul
      simp only [u₁, u₂] at hu1_eq ⊢
      linarith
  · rintro (h1 | h2)
    · have hu_eq : u₁ = u₂ := by simp only [u₁, u₂]; linarith
      rw [hu_eq]
    · have hu_eq : u₁ = a / u₂ := by simp only [u₁, u₂]; linarith
      rw [hu_eq]
      have hrad : (a / u₂) ^ 4 + a ^ 2 = a ^ 2 * (u₂ ^ 4 + a ^ 2) / u₂ ^ 4 := by
        field_simp; ring
      have hsqrt_u4 : Real.sqrt (u₂ ^ 4) = u₂ ^ 2 := by
        rw [show u₂ ^ 4 = (u₂ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg u₂)]
      rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg a),
        Real.sqrt_sq ha.le, hsqrt_u4]
      field_simp

/-- **Pointwise counterexample to literal `α = β = 0` uniqueness in scale curvature equation**
(`main.tex:948, 988`, see `README.md` `## Formalization Notes`): at fixed `a = 4, b = 1, k = 1`,
perturbing `a` by `β = 1 ≠ 0` admits a real shift `α ≠ 0` matching the curvature at `k`. -/
theorem exists_nonzero_pointwise_curvature_scale_match :
    ∃ (a b k α β : ℝ), 0 < a ∧ 0 < a + β ∧ β ≠ 0 ∧ α ≠ 0 ∧
      0 < a - (k + α) + b ∧ 0 < a + β - k + b ∧
      hyperbolicCurvature a b (k + α) = hyperbolicCurvature (a + β) b k := by
  -- Use `a = 4, b = 1, k = 1, β = 1`. On `u ∈ [2, 5]`, `κ(u; 4) = 8 u^3 / (u^4 + 16)^(3/2)` goes
  -- from `1 / √8 > 0.35` at `u = 2` down to `1000 / 641^(3/2) < 0.062` at `u = 5`, while
  -- `κ(5; 5) = 1250 / 650^(3/2) ∈ (0.075, 0.076)`.
  set f : ℝ → ℝ := fun u ↦ hyperbolicCurvature 4 1 (5 - u)
  set target : ℝ := hyperbolicCurvature 5 1 1
  have hf_form : ∀ u > 0, f u = 8 / (u ^ 3 * (1 + 16 / u ^ 4) ^ ((3 : ℝ) / 2)) := by
    intro u _; simp only [f, hyperbolicCurvature_eq_div]; ring_nf
  have hcont : ContinuousOn f (Set.Icc (2 : ℝ) 5) := by
    refine ContinuousOn.congr (f := fun u ↦ 8 / (u ^ 3 * (1 + 16 / u ^ 4) ^ ((3 : ℝ) / 2))) ?_
      fun u hu ↦ hf_form u (by linarith [hu.1])
    refine continuousOn_const.div (ContinuousOn.mul (continuousOn_pow 3)
      (ContinuousOn.rpow_const (continuousOn_const.add
        (continuousOn_const.div (continuousOn_pow 4) fun u hu ↦ by
          have := hu.1; positivity))
        fun u _ ↦ Or.inr (by norm_num))) fun u hu ↦ ?_
    have hu_pos : 0 < u := by linarith [hu.1]
    positivity
  have hrpow_sq : ∀ x y : ℝ, 0 < x → 0 < y → x ^ 2 < y ^ 2 → x < y := fun x y _ hy h ↦
    lt_of_pow_lt_pow_left₀ 2 hy.le h
  have ht_pos : 0 < target := by
    simp only [target, hyperbolicCurvature_eq_div]; norm_num; positivity
  have hf5_lt : f 5 < target := by
    rw [hf_form 5 (by norm_num)]
    simp only [target, hyperbolicCurvature_eq_div]
    have h1 : (1 + (16 : ℝ) / 5 ^ 4) ^ ((3 : ℝ) / 2) > 0 := by positivity
    have h2 : (1 + (25 : ℝ) / 5 ^ 4) ^ ((3 : ℝ) / 2) > 0 := by positivity
    rw [show (5 : ℝ) - 1 + 1 = 5 by norm_num, show (5 : ℝ) ^ 2 = 25 by norm_num,
      show (2 : ℝ) * 5 = 10 by norm_num, div_lt_div_iff₀ (by positivity) (by positivity)]
    refine hrpow_sq _ _ (by positivity) (by positivity) ?_
    have hsq3 : ∀ z : ℝ, 0 ≤ z → (z ^ ((3 : ℝ) / 2)) ^ 2 = z ^ 3 := fun z hz ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz,
        show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq3 _ (by norm_num), hsq3 _ (by norm_num)]
    norm_num
  have ht_lt_f2 : target < f 2 := by
    rw [hf_form 2 (by norm_num)]
    simp only [target, hyperbolicCurvature_eq_div]
    rw [show (5 : ℝ) - 1 + 1 = 5 by norm_num, show (5 : ℝ) ^ 2 = 25 by norm_num,
      show (2 : ℝ) * 5 = 10 by norm_num, div_lt_div_iff₀ (by positivity) (by positivity)]
    refine hrpow_sq _ _ (by positivity) (by positivity) ?_
    have hsq3 : ∀ z : ℝ, 0 ≤ z → (z ^ ((3 : ℝ) / 2)) ^ 2 = z ^ 3 := fun z hz ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz,
        show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq3 _ (by norm_num), hsq3 _ (by norm_num)]
    norm_num
  obtain ⟨u, hu_mem, hfu⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 5) hcont ⟨hf5_lt.le, ht_lt_f2.le⟩
  refine ⟨4, 1, 1, 4 - u, 1, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
  · intro h0
    have hu4 : u = 4 := by linarith
    subst hu4
    -- Check `f 4 ≠ target`: `(f 4)^2 = 64 / (64 * (17/16)^3) = 4096 / 4913 > target^2 = 100 /
    -- (15625 * (26/25)^3) = 1562500 / 274625000`
    have hne : f 4 ≠ target := by
      rw [hf_form 4 (by norm_num)]
      simp only [target, hyperbolicCurvature_eq_div]
      rw [show (5 : ℝ) - 1 + 1 = 5 by norm_num, show (5 : ℝ) ^ 2 = 25 by norm_num,
        show (2 : ℝ) * 5 = 10 by norm_num]
      intro heq
      rw [div_eq_div_iff (by positivity) (by positivity)] at heq
      have hsq := congrArg (· ^ 2) heq
      have hsq3 : ∀ z : ℝ, 0 ≤ z → (z ^ ((3 : ℝ) / 2)) ^ 2 = z ^ 3 := fun z hz ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz,
          show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq3 _ (by norm_num), hsq3 _ (by norm_num)] at hsq
      norm_num at hsq
    exact hne hfu
  · linarith [hu_mem.1]
  · rw [show (1 : ℝ) + (4 - u) = 5 - u by ring, show (4 : ℝ) + 1 = 5 by norm_num]
    exact hfu

/-- **Global Scale Non-Invariance of Curvature** (`main.tex:948–990`, sharp repair): for `a > 0`
and `a + β > 0`, a single horizontal shift `α` equates the curvature profiles
`k ↦ hyperbolicCurvature a b (k + α)` and `k ↦ hyperbolicCurvature (a + β) b k` across all
non-singular points `k` if and only if `α = 0` and `β = 0`. -/
theorem hyperbolicCurvature_global_scale_eq_iff {a b α β : ℝ} (ha : 0 < a) (hab : 0 < a + β) :
    (∀ k : ℝ, 0 < a - (k + α) + b → 0 < a + β - k + b →
      hyperbolicCurvature a b (k + α) = hyperbolicCurvature (a + β) b k) ↔
      α = 0 ∧ β = 0 := by
  refine ⟨fun hall ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; intro _ _ _; simp [add_zero]⟩
  -- As `k → -∞`, `(-k)^3 * κ(k + α; a, b) → 2 * a` while `(-k)^3 * κ(k; a + β, b) → 2 * (a + β)`
  have hasymp : ∀ (c s : ℝ), 0 < c →
      Tendsto (fun t : ℝ ↦ t ^ 3 * hyperbolicCurvature c b (-t + s)) atTop (𝓝 (2 * c)) := by
    intro c s _
    have hratio : Tendsto (fun t : ℝ ↦ (c + b - s) / t + 1) atTop (𝓝 1) := by
      simpa using
        ((tendsto_const_nhds (x := c + b - s)).div_atTop tendsto_id).add
          (tendsto_const_nhds (x := (1 : ℝ)))
    have hinner : Tendsto (fun t : ℝ ↦ 1 + c ^ 2 / (c - (-t + s) + b) ^ 4) atTop (𝓝 1) := by
      have hu : Tendsto (fun t : ℝ ↦ c - (-t + s) + b) atTop atTop := by
        have h1 : Tendsto (fun t : ℝ ↦ t + (c + b - s)) atTop atTop :=
          tendsto_id.atTop_add tendsto_const_nhds
        exact h1.congr fun t ↦ by ring
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := c ^ 2)).div_atTop
          ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hu))
    have hden : Tendsto
        (fun t : ℝ ↦ ((c + b - s) / t + 1) ^ 3 *
          (1 + c ^ 2 / (c - (-t + s) + b) ^ 4) ^ ((3 : ℝ) / 2))
        atTop (𝓝 1) := by
      simpa using (hratio.pow 3).mul (hinner.rpow_const (Or.inr (by norm_num)))
    have hq : Tendsto
        (fun t : ℝ ↦ 2 * c / (((c + b - s) / t + 1) ^ 3 *
          (1 + c ^ 2 / (c - (-t + s) + b) ^ 4) ^ ((3 : ℝ) / 2)))
        atTop (𝓝 (2 * c)) := by
      have h0 := (tendsto_const_nhds (x := 2 * c)).div hden one_ne_zero
      rwa [div_one] at h0
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (s - c - b))] with t ht
    have htp : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hup : 0 < c - (-t + s) + b := by linarith [lt_of_le_of_lt (le_max_right _ _) ht]
    have hsub : ((c + b - s) / t + 1) * t = c - (-t + s) + b := by field_simp; ring
    have hrat_p : 0 < (c + b - s) / t + 1 :=
      pos_of_mul_pos_left (by rwa [hsub]) htp.le
    have hcube : ((c + b - s) / t + 1) ^ 3 * t ^ 3 = (c - (-t + s) + b) ^ 3 := by
      rw [← mul_pow, hsub]
    simp only [hyperbolicCurvature_eq_div]
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    calc 2 * c * ((c - (-t + s) + b) ^ 3 *
            (1 + c ^ 2 / (c - (-t + s) + b) ^ 4) ^ ((3 : ℝ) / 2))
        = 2 * c * ((((c + b - s) / t + 1) ^ 3 * t ^ 3) *
            (1 + c ^ 2 / (c - (-t + s) + b) ^ 4) ^ ((3 : ℝ) / 2)) := by rw [hcube]
      _ = t ^ 3 * (2 * c) * (((c + b - s) / t + 1) ^ 3 *
            (1 + c ^ 2 / (c - (-t + s) + b) ^ 4) ^ ((3 : ℝ) / 2)) := by ring
  have hβ0 : β = 0 := by
    have hl := hasymp a α ha
    have hr : Tendsto (fun t : ℝ ↦ t ^ 3 * hyperbolicCurvature (a + β) b (-t))
        atTop (𝓝 (2 * (a + β))) := by simpa using hasymp (a + β) 0 hab
    have hev : (fun t : ℝ ↦ t ^ 3 * hyperbolicCurvature a b (-t + α)) =ᶠ[atTop]
        (fun t : ℝ ↦ t ^ 3 * hyperbolicCurvature (a + β) b (-t)) := by
      filter_upwards [eventually_gt_atTop (max (α - a - b) (-(a + β + b)))] with t ht
      have h1 : 0 < a - (-t + α) + b := by linarith [lt_of_le_of_lt (le_max_left _ _) ht]
      have h2 : 0 < a + β - (-t) + b := by linarith [lt_of_le_of_lt (le_max_right _ _) ht]
      rw [hall (-t) h1 h2]
    have h2eq : 2 * a = 2 * (a + β) := tendsto_nhds_unique (hl.congr' hev) hr
    linarith
  subst hβ0
  -- With `β = 0`, evaluating at `k = a + b - M` and `k - 1` (`M = |α| + a + 2`) forces `α = 0`
  set M := |α| + a + 2
  set k := a + b - M
  have hu1 : 0 < a - (k + α) + b := by
    simp only [k, M]; linarith [neg_abs_le α, le_abs_self α]
  have hu2 : 0 < a - k + b := by
    simp only [k, M]; linarith [abs_nonneg α]
  have heq := hall k hu1 (by simpa using hu2)
  have hiff := (hyperbolicCurvature_offset_eq_iff (b := b) (k := k) (α := α) (β := 0)
    ha hu1.ne' (by simpa using hu2.ne')).mp (by simpa using heq)
  rcases hiff with h0 | hinv
  · exact ⟨by simpa using h0, rfl⟩
  · have heq' := hall (k - 1) (by linarith)
      (by simpa using (show 0 < a - (k - 1) + b by linarith))
    have hiff' := (hyperbolicCurvature_offset_eq_iff (b := b) (k := k - 1) (α := α) (β := 0)
      ha (by linarith) (by simpa using (show a - (k - 1) + b ≠ 0 by linarith))).mp
      (by simpa using heq')
    rcases hiff' with h0 | hinv'
    · exact ⟨by simpa using h0, rfl⟩
    · have hM : a - k + b = M := by simp only [k]; ring
      have hM1 : a - (k - 1) + b = M + 1 := by simp only [k]; ring
      simp only [add_zero, hM] at hinv
      simp only [add_zero, hM1] at hinv'
      have hposM : 1 < M := by simp only [M]; linarith [abs_nonneg α]
      have hlt_div : a / (M + 1) < a / M :=
        div_lt_div_of_pos_left ha (by linarith) (by linarith)
      linarith

/-- Boundary fitting of `c_1(k; a, b) = a / (a - k + b)` at `(1, 1)` and `(n^2, n^2)` uniquely
determines `b = 1` and `a = n^2`, yielding `modelCluster (n^2) k = n^2 / (n^2 - k + 1)`
(`main.tex:994–1015`). -/
theorem hyperbolicCluster_boundary_fit {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (h1_den : a - 1 + b ≠ 0) (hn_den : a - (n : ℝ) ^ 2 + b ≠ 0) :
    (hyperbolicCluster a b 1 = 1 ∧ hyperbolicCluster a b ((n : ℝ) ^ 2) = (n : ℝ) ^ 2) ↔
      (b = 1 ∧ a = (n : ℝ) ^ 2) := by
  simp only [hyperbolicCluster_eq_div]
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_eq_iff h1_den, one_mul] at h1
    have hb : b = 1 := by linarith
    rw [hb, div_eq_iff (hb ▸ hn_den)] at h2
    have hnsq : (n : ℝ) ^ 2 ≠ 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hfact : ((n : ℝ) ^ 2 - 1) * (a - (n : ℝ) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h0 | ha_eq
    · exact absurd (by linarith) hnsq
    · exact ⟨hb, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    have hnsq : (n : ℝ) ^ 2 ≠ 0 := by positivity
    exact ⟨by rw [sub_add_cancel, div_self hnsq], by rw [sub_self, zero_add, div_one]⟩

/-- Worst-case constraint `a / (a - k + 1) = k ↔ k = a ∨ k = 1`, and substituting `a = k` yields
`hyperbolicCluster k 1 k = k` (`main.tex:1030–1052`). -/
theorem hyperbolicCluster_eq_self_iff {a k : ℝ} (hden : a - k + 1 ≠ 0) :
    hyperbolicCluster a 1 k = k ↔ k = a ∨ k = 1 := by
  rw [hyperbolicCluster_eq_div, div_eq_iff hden]
  have : a = k * (a - k + 1) ↔ (k - a) * (k - 1) = 0 := by
    constructor <;> intro h <;> nlinarith
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Boundary counterexample to `k = n^2` in the Cesàro curvature-family limit**
(`main.tex:1123–1127`, see `README.md` `## Formalization Notes`): at `n = 2, k = n^2 = 4`,
`c(2, 4, ξ) = 4` identically for all `ξ`, so `(1 / (U - 1)) ∫_1^U c(2, 4, ξ) dξ` tends to
`4 ≠ 1`. -/
theorem powerClusterFamily_cesaro_boundary_ne_one :
    ¬ Tendsto (fun U : ℝ ↦ (1 / (U - 1)) * ∫ ξ in (1 : ℝ)..U, powerClusterFamily 2 4 ξ)
        atTop (𝓝 1) := by
  have hlim : Tendsto (fun U : ℝ ↦ (1 / (U - 1)) * ∫ ξ in (1 : ℝ)..U, powerClusterFamily 2 4 ξ)
      atTop (𝓝 4) := by
    refine (tendsto_const_nhds (x := (4 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with U hU
    have heq : ∀ ξ : ℝ, powerClusterFamily 2 4 ξ = 4 := fun ξ ↦ by
      simp only [powerClusterFamily_eq_add]; norm_num
    simp_rw [heq]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show 1 / (U - 1) * ((U - 1) * 4) = 4 by field_simp]
  intro h1
  have : (4 : ℝ) = 1 := tendsto_nhds_unique hlim h1
  norm_num at this

/-- **Cesàro Curvature-Family Mean** (`main.tex:1069–1127`, complete regime classification): for
`n ≥ 2`, the average `lim_{U → ∞} (1 / (U - 1)) ∫_1^U c(n, k, ξ) dξ` equals `1` for
`1 ≤ k < n^2`, equals `n^2` at the boundary `k = n^2`, and diverges to `+∞` for `k > n^2`. -/
theorem powerClusterFamily_cesaro_mean {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : ℝ, 1 ≤ k → k < (n : ℝ) ^ 2 →
      Tendsto (fun U : ℝ ↦ (1 / (U - 1)) * ∫ ξ in (1 : ℝ)..U, powerClusterFamily n k ξ)
        atTop (𝓝 1)) ∧
    Tendsto (fun U : ℝ ↦ (1 / (U - 1)) * ∫ ξ in (1 : ℝ)..U, powerClusterFamily n ((n : ℝ) ^ 2) ξ)
      atTop (𝓝 ((n : ℝ) ^ 2)) ∧
    (∀ k : ℝ, (n : ℝ) ^ 2 < k →
      Tendsto (fun U : ℝ ↦ (1 / (U - 1)) * ∫ ξ in (1 : ℝ)..U, powerClusterFamily n k ξ)
        atTop atTop) := by
  set M1 : ℝ := (n : ℝ) ^ 2 - 1
  have hM1_pos : 0 < M1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [M1]; nlinarith
  have hint_rpow : ∀ (r U : ℝ), 0 < r → r ≠ 1 → 1 < U →
      (1 / (U - 1)) * (∫ ξ in (1 : ℝ)..U, (r ^ ξ * M1 + 1)) =
        ((r ^ U - r) / (U - 1)) * (M1 / Real.log r) + 1 := by
    intro r U hr hr1 hU
    have hlog_ne : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
    have hderiv : ∀ ξ ∈ Set.uIcc (1 : ℝ) U,
        HasDerivAt (fun t : ℝ ↦ r ^ t * (M1 / Real.log r) + t) (r ^ ξ * M1 + 1) ξ := by
      intro ξ _
      have hd1 : HasDerivAt (fun t : ℝ ↦ r ^ t * (M1 / Real.log r)) (r ^ ξ * M1) ξ :=
        (((hasDerivAt_id' ξ).const_rpow hr).mul_const (M1 / Real.log r)).congr_deriv
          (by field_simp)
      exact hd1.add (hasDerivAt_id' ξ)
    have hcont : IntervalIntegrable (fun ξ : ℝ ↦ r ^ ξ * M1 + 1) volume 1 U :=
      (((Real.continuous_const_rpow hr.ne').mul continuous_const).add
        continuous_const).intervalIntegrable 1 U
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, Real.rpow_one]
    have hU1 : U - 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨fun k hk1 hk2 ↦ ?_, ?_, fun k hgt ↦ ?_⟩
  · rcases eq_or_lt_of_le hk1 with rfl | hk1'
    · refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with U hU
      have hcongr :
          ∫ ξ in (1 : ℝ)..U, powerClusterFamily n 1 ξ = ∫ _ξ in (1 : ℝ)..U, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le hU.le] at hξ
        simp [powerClusterFamily_eq_add, Real.zero_rpow (by linarith [hξ.1] : ξ ≠ 0)]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        one_div_mul_cancel (by linarith)]
    · set r : ℝ := (k - 1) / M1
      have hr_pos : 0 < r := div_pos (by linarith) hM1_pos
      have hr_lt1 : r < 1 := (div_lt_one hM1_pos).mpr (by simp only [M1]; linarith)
      have hrU : Tendsto (fun U : ℝ ↦ r ^ U) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr_lt1
      have hfrac : Tendsto (fun U : ℝ ↦ (r ^ U - r) / (U - 1)) atTop (𝓝 0) :=
        (hrU.sub tendsto_const_nhds).div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
      have htot : Tendsto (fun U : ℝ ↦ ((r ^ U - r) / (U - 1)) * (M1 / Real.log r) + 1)
          atTop (𝓝 1) := by
        simpa using (hfrac.mul_const (M1 / Real.log r)).add tendsto_const_nhds
      refine htot.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with U hU
      exact (hint_rpow r U hr_pos hr_lt1.ne hU).symm
  · refine (tendsto_const_nhds (x := (n : ℝ) ^ 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with U hU
    have heq : ∀ ξ : ℝ, powerClusterFamily n ((n : ℝ) ^ 2) ξ = (n : ℝ) ^ 2 := fun ξ ↦ by
      simp only [powerClusterFamily_eq_add]
      rw [div_self hM1_pos.ne', Real.one_rpow, one_mul, sub_add_cancel]
    simp_rw [heq]
    have hU1 : U - 1 ≠ 0 := by linarith
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  · set r : ℝ := (k - 1) / M1
    have hr_gt1 : 1 < r := (one_lt_div hM1_pos).mpr (by simp only [M1]; linarith)
    have hlog_pos : 0 < Real.log r := Real.log_pos hr_gt1
    have hcoeff : 0 < M1 / Real.log r := div_pos hM1_pos hlog_pos
    have hexp_div : Tendsto (fun U : ℝ ↦ r ^ U / (U - 1)) atTop atTop := by
      have h1 : Tendsto (fun v : ℝ ↦ Real.exp v / v) atTop atTop := by
        simpa using Real.tendsto_exp_div_pow_atTop 1
      have h2 := h1.comp (tendsto_id.const_mul_atTop' hlog_pos)
      have h3 : Tendsto (fun U : ℝ ↦ Real.log r * (U / (U - 1))) atTop (𝓝 (Real.log r)) := by
        have hu : Tendsto (fun U : ℝ ↦ 1 / (1 - 1 / U)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun U : ℝ ↦ 1 / (1 - 1 / U)) atTop (𝓝 (1 / (1 - 0))) :=
            (tendsto_const_nhds (x := (1 : ℝ))).div
              ((tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)) (by norm_num)
          simpa only [sub_zero, div_one] using h0
        have hu' : Tendsto (fun U : ℝ ↦ U / (U - 1)) atTop (𝓝 1) := by
          refine hu.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with U hU
          have hU0 : U ≠ 0 := by linarith
          have hU1 : U - 1 ≠ 0 := by linarith
          field_simp
        simpa using hu'.const_mul (Real.log r)
      refine (Tendsto.atTop_mul_pos hlog_pos h2 h3).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with U hU
      simp only [Function.comp_apply, id_eq]
      rw [Real.rpow_def_of_pos (by linarith : 0 < r), mul_comm (Real.log r) U]
      have hU0 : U ≠ 0 := by linarith
      have hU1 : U - 1 ≠ 0 := by linarith
      have hlr : Real.log r ≠ 0 := hlog_pos.ne'
      field_simp
    have hsub : Tendsto (fun U : ℝ ↦ (r ^ U - r) / (U - 1)) atTop atTop := by
      have hrem : Tendsto (fun U : ℝ ↦ -(r / (U - 1))) atTop (𝓝 0) := by
        have h0 := ((tendsto_const_nhds (x := r)).div_atTop
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).neg
        rw [neg_zero] at h0
        exact h0.congr fun U ↦ by dsimp; rw [sub_eq_add_neg]
      refine (hexp_div.atTop_add hrem).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with U _; ring
    refine ((hsub.atTop_mul_const hcoeff).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with U hU
    exact (hint_rpow r U (by linarith) hr_gt1.ne' hU).symm

/-- **Mean Insertion Time Identity and Logarithmic Growth** (`main.tex:1136–1141`):
`T_ins(n) = (∑_{k=0}^{n^2} n^2 / (n^2 - k + 1)) / (n^2 + 1) = n^2 * H_{n^2 + 1} / (n^2 + 1)`,
which satisfies `T_ins(n) = Θ(log n)` (and in particular `T_ins(n) = O(log n)`). -/
theorem mean_insertion_time_harmonic_and_isTheta :
    (∀ n : ℕ, (∑ k ∈ range (n ^ 2 + 1), modelCluster (n ^ 2) (k : ℝ)) / ((n : ℝ) ^ 2 + 1) =
      (n : ℝ) ^ 2 * (harmonic (n ^ 2 + 1) : ℝ) / ((n : ℝ) ^ 2 + 1)) ∧
    (fun n : ℕ ↦ (n : ℝ) ^ 2 * (harmonic (n ^ 2 + 1) : ℝ) / ((n : ℝ) ^ 2 + 1)) =Θ[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine ⟨fun n ↦ ?_, IsBigO.of_bound 5 ?_, IsBigO.of_bound 1 ?_⟩
  · congr 1
    simp only [modelCluster_eq_div, div_eq_mul_inv, ← mul_sum, Nat.cast_pow]
    congr 1
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine sum_bij (fun k _ ↦ n ^ 2 + 1 - k) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun j hj ↦ ⟨n ^ 2 + 1 - j, ?_, ?_⟩) fun k hk ↦ ?_
    · have := mem_range.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · have := mem_range.mp ha; have := mem_range.mp hb; omega
    · have := mem_Icc.mp hj; exact mem_range.mpr (by omega)
    · have := mem_Icc.mp hj; omega
    · have hle : k ≤ n ^ 2 := by have := mem_range.mp hk; omega
      rw [Nat.cast_sub (by omega : k ≤ n ^ 2 + 1)]
      push_cast; congr 1; ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn2
    have hh_nn : (0 : ℝ) ≤ (harmonic (n ^ 2 + 1) : ℝ) :=
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n ^ 2 + 1 + 1 by omega))).trans
        (log_add_one_le_harmonic (n ^ 2 + 1))
    have hharm : (harmonic (n ^ 2 + 1) : ℝ) ≤ 1 + Real.log ((n : ℝ) ^ 2 + 1) := by
      have h := harmonic_le_one_add_log (n ^ 2 + 1)
      rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
    have hlog_sq : Real.log ((n : ℝ) ^ 2 + 1) ≤ Real.log (2 * (n : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hsplit : Real.log (2 * (n : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; push_cast; ring
    have hfrac : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have h1_le : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have : (1 : ℝ) / 2 < Real.log 2 := by
        rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2)]
      linarith
    have hval_nn : 0 ≤ (n : ℝ) ^ 2 * (harmonic (n ^ 2 + 1) : ℝ) / ((n : ℝ) ^ 2 + 1) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hh_nn) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hval_nn, abs_of_pos hlog_pos,
      mul_div_right_comm]
    calc ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * (harmonic (n ^ 2 + 1) : ℝ)
        ≤ 1 * (harmonic (n ^ 2 + 1) : ℝ) := mul_le_mul_of_nonneg_right hfrac hh_nn
      _ ≤ 1 + (Real.log 2 + 2 * Real.log (n : ℝ)) := by linarith
      _ ≤ 5 * Real.log (n : ℝ) := by linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hh_nn : (0 : ℝ) ≤ (harmonic (n ^ 2 + 1) : ℝ) :=
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n ^ 2 + 1 + 1 by omega))).trans
        (log_add_one_le_harmonic (n ^ 2 + 1))
    have hharm : Real.log ((n : ℝ) ^ 2 + 2) ≤ (harmonic (n ^ 2 + 1) : ℝ) := by
      refine (Real.log_le_log (by positivity) ?_).trans (log_add_one_le_harmonic (n ^ 2 + 1))
      push_cast; linarith
    have hlog_lb : 2 * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) ^ 2 + 2) := by
      have : 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; rfl
      rw [this]
      exact Real.log_le_log (by positivity) (by linarith)
    have hfrac : (1 : ℝ) / 2 ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hval_nn : 0 ≤ (n : ℝ) ^ 2 * (harmonic (n ^ 2 + 1) : ℝ) / ((n : ℝ) ^ 2 + 1) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hh_nn) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog_pos, abs_of_nonneg hval_nn,
      one_mul, mul_div_right_comm]
    calc Real.log (n : ℝ) = (1 / 2) * (2 * Real.log (n : ℝ)) := by ring
      _ ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * (harmonic (n ^ 2 + 1) : ℝ) :=
          mul_le_mul hfrac (hlog_lb.trans hharm) (by positivity) (by positivity)

/-! ### §2.2.9 Gamma and Normal Cumulative Distribution Functions (`main.tex:1200–1229`) -/

/-- **Gamma Distribution Cumulative Distribution Function** (`main.tex:1200–1205`): for shape
`α > 0`, rate `β > 0`, and `x ≥ 0`,
`∫ t in 0..x, β^α * t^(α - 1) * exp(-β t) / Γ(α) = γ(α, β x) / Γ(α) = P(α, β x)`,
formalized directly via `TauCeti.lowerIncompleteGamma` and `TauCeti.regularizedGamma`. -/
theorem gamma_cdf_eq_lowerIncompleteGamma {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, β ^ α * t ^ (α - 1) * Real.exp (-β * t) / Real.Gamma α) =
      TauCeti.lowerIncompleteGamma α (β * x) / Real.Gamma α ∧
    TauCeti.lowerIncompleteGamma α (β * x) / Real.Gamma α =
      TauCeti.regularizedGamma α (β * x) := by
  refine ⟨?_, (TauCeti.regularizedGamma_eq_div α (β * x)).symm⟩
  rw [TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hβ.le hx),
    intervalIntegral.integral_div,
    div_eq_div_iff (Real.Gamma_pos_of_pos hα).ne' (Real.Gamma_pos_of_pos hα).ne']
  congr 1
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-u)) hβ.ne' (a := 0) (b := x)
  simp only [mul_zero, smul_eq_mul] at hsub
  have hsub' : (∫ u in (0 : ℝ)..β * x, u ^ (α - 1) * Real.exp (-u)) =
      β * ∫ t in (0 : ℝ)..x, (β * t) ^ (α - 1) * Real.exp (-(β * t)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  rw [hsub', ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [Set.uIoc_of_le hx] at ht
  have htp : 0 < t := ht.1
  rw [Real.mul_rpow hβ.le htp.le,
    show β * (β ^ (α - 1) * t ^ (α - 1) * Real.exp (-(β * t))) =
      (β ^ (1 : ℝ) * β ^ (α - 1)) * t ^ (α - 1) * Real.exp (-β * t) by
      rw [Real.rpow_one, neg_mul]; ring,
    ← Real.rpow_add hβ, add_sub_cancel]

/-- **Normal Distribution Cumulative Distribution Function** (`main.tex:1221–1229`): for mean `μ`,
standard deviation `σ > 0`, and threshold `j : ℝ`,
`∫ t in Set.Iic j, (1 / (σ √(2 π))) * exp(-(t - μ)^2 / (2 σ^2))
  = (1 / 2) * (1 + erf((j - μ) / (σ √2)))`,
formalized directly via `TauCeti.Real.erf`. -/
theorem normal_cdf_eq_half_one_add_erf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (j : ℝ) :
    (∫ t in Set.Iic j,
        (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) =
      (1 / 2) * (1 + (2 / Real.sqrt Real.pi) *
        ∫ u in (0 : ℝ)..((j - μ) / (σ * Real.sqrt 2)), Real.exp (-u ^ 2)) ∧
    (1 / 2) * (1 + (2 / Real.sqrt Real.pi) *
        ∫ u in (0 : ℝ)..((j - μ) / (σ * Real.sqrt 2)), Real.exp (-u ^ 2)) =
      (1 / 2) * (1 + TauCeti.Real.erf ((j - μ) / (σ * Real.sqrt 2))) := by
  refine ⟨?_, by rw [TauCeti.Real.erf_def]⟩
  rw [← TauCeti.Real.erf_def]
  set F : ℝ → ℝ := fun t ↦ (1 / 2) * (1 + TauCeti.Real.erf ((t - μ) / (σ * Real.sqrt 2)))
  set f : ℝ → ℝ := fun t ↦
    (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hden_pos : 0 < σ * Real.sqrt 2 := mul_pos hσ hs2
  have hderiv : ∀ t ∈ Set.Ici (-j), HasDerivAt (fun x ↦ -F (-x)) (f (-t)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - μ) / (σ * Real.sqrt 2))
        (1 / (σ * Real.sqrt 2)) (-t) := by
      simpa [one_div] using ((hasDerivAt_id (-t)).sub_const μ).div_const (σ * Real.sqrt 2)
    have hF : HasDerivAt F (f (-t)) (-t) := by
      have hd := ((TauCeti.Real.hasDerivAt_erf _).comp (-t) hlin).const_add 1 |>.const_mul (1 / 2)
      refine hd.congr_deriv ?_
      dsimp only [f]
      have hsq : -((-t - μ) / (σ * Real.sqrt 2)) ^ 2 = -(-t - μ) ^ 2 / (2 * σ ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_lt_two.le]; ring
      have hpi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul zero_lt_two.le Real.pi
      rw [hsq, hpi]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hs2' : Real.sqrt 2 ≠ 0 := hs2.ne'
      have hσ' : σ ≠ 0 := hσ.ne'
      field_simp
    have hcomp : HasDerivAt (fun x ↦ F (-x)) (f (-t) * (-1)) t :=
      hF.comp t (hasDerivAt_neg' t)
    exact hcomp.neg.congr_deriv (by ring)
  have hlim : Tendsto (fun x ↦ -F (-x)) atTop (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ ↦ (-x - μ) / (σ * Real.sqrt 2)) atTop atBot :=
      ((tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := -μ))).atBot_mul_const
        (inv_pos.mpr hden_pos)).congr fun x ↦ by rw [sub_eq_add_neg, div_eq_mul_inv]
    have herf := TauCeti.Real.tendsto_erf_atBot.comp hu
    have hF0 : Tendsto (fun x ↦ F (-x)) atTop (𝓝 ((1 / 2) * (1 + (-1)))) :=
      ((tendsto_const_nhds.add herf).const_mul (1 / 2))
    simpa using hF0.neg
  have hnn : ∀ t ∈ Set.Ioi (-j), 0 ≤ f (-t) := fun t _ ↦ by dsimp only [f]; positivity
  have hioi : ∫ t in Set.Ioi (-j), f (-t) = F j := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
    simpa using h
  have hneg : (∫ t in Set.Ioi (-j), f (-t)) = ∫ t in Set.Iio j, f t := by
    simp [neg_neg, integral_Iic_eq_integral_Iio]
  rw [integral_Iic_eq_integral_Iio]
  exact hneg.symm.trans hioi

end Papers.arxiv_2410_11874
