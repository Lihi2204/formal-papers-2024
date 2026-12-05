module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.PessimisticEstimator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2402_17322.CirculationLP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow Decomposition and Deterministic Pessimistic-Estimator Rounding

This module completes the LP-to-cycle rounding pipeline of Section 3 of Chan, He, and Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322`):

1. **Flow decomposition (`PairedDigraph.DirectedCycle`, `PairedDigraph.exists_flowDecompose`,
   `main.tex:333-336`)**: decomposes any nonnegative circulation `x` on a paired directed graph `G`
   into at most `|E|` vertex-simple directed cycles with positive weights, preserving edge weights,
   total length-weighted cost, and every linear winding functional.
2. **Randomized rounding failure bound (`survival_prod_le_exp_neg`,
   `randomized_rounding_failure_prob_le`, `main.tex:409-415`)**: proves the exponential survival
   bound `∏ (1 - min (c * w i) 1) ≤ Real.exp (-c)` and union bound across all targets `q : Q`.
3. **Deterministic derandomized rounding (`derandomizedRound`, `derandomizedRound_spec`,
   `main.tex:417`)**: applies `Cslib.PessimisticEstimator.greedy_spec` (Raghavan 1988) to obtain a
   deterministic subset covering every `q : Q` with total cost at most
   `2 * Real.log (2 * |Q| + 2) * ∑ i, w i * cost i`.
-/

public section

namespace Papers.arxiv_2402_17322

open Finset

/-! ### Flow decomposition into vertex-simple directed cycles (`main.tex:333-336`) -/

namespace PairedDigraph

section FlowDecompose

variable {V E : Type*}

/-- A nonempty vertex-simple directed cycle in `G`. -/
structure DirectedCycle (G : PairedDigraph V E) where
  /-- Start/end vertex of the closed walk. -/
  start : V
  /-- Sequence of directed edges around the cycle. -/
  edges : List E
  /-- The cycle contains at least one edge. -/
  nonempty : edges ≠ []
  /-- The edges form a closed directed walk starting and ending at `start`. -/
  isWalk : G.IsDirectedWalk start start edges
  /-- All source vertices along the cycle are distinct (vertex-simple). -/
  srcNodup : (edges.map G.src).Nodup

theorem DirectedCycle.nodup {G : PairedDigraph V E} (C : DirectedCycle G) : C.edges.Nodup :=
  List.Nodup.of_map G.src C.srcNodup

private theorem exists_simple_cycle_of_pos [Finite V] [DecidableEq V] [Fintype E]
    (G : PairedDigraph V E) {x : E → ℝ} (hx : G.IsCirculation x)
    {e₀ : E} (he₀ : 0 < x e₀) :
    ∃ C : DirectedCycle G, ∀ e ∈ C.edges, 0 < x e := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let posStep (u v : V) : Prop := ∃ e : E, G.src e = u ∧ G.dst e = v ∧ 0 < x e
  let posReach := Relation.ReflTransGen posStep
  let S : Finset V := Finset.univ.filter fun v ↦ posReach (G.dst e₀) v
  have hdst_mem : G.dst e₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hsrc_mem : G.src e₀ ∈ S := by
    by_contra hnot
    have hcut := G.sum_div_eq_cut x S
    have hzero : ∑ u ∈ S, G.div x u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ (isCirculation_iff.mp hx).2 u
    have hout_zero : ∑ e : E with G.src e ∈ S ∧ G.dst e ∉ S, x e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      by_contra hne
      have hpos : 0 < x e := lt_of_le_of_ne ((isCirculation_iff.mp hx).1 e) (Ne.symm hne)
      have hsS : posReach (G.dst e₀) (G.src e) := (Finset.mem_filter.mp he.1).2
      have hdS : G.dst e ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS.tail ⟨e, rfl, rfl, hpos⟩⟩
      exact he.2 hdS
    have hin_pos : 0 < ∑ e : E with G.src e ∉ S ∧ G.dst e ∈ S, x e := by
      have he_in : e₀ ∈ Finset.univ.filter fun e : E ↦ G.src e ∉ S ∧ G.dst e ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hdst_mem⟩
      exact lt_of_lt_of_le he₀
        (Finset.single_le_sum (fun e _ ↦ (isCirculation_iff.mp hx).1 e) he_in)
    linarith
  have hreach_aux : ∀ {target : V}, posReach (G.dst e₀) target →
      ∃ n : ℕ, ∃ P : List E,
        G.IsDirectedWalk (G.dst e₀) target P ∧ (∀ e ∈ P, 0 < x e) ∧ P.length = n := by
    intro target hr
    induction hr with
    | refl => exact ⟨0, [], IsDirectedWalk.nil _, by simp, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨_, P, hP, hposP, rfl⟩ := ih
      obtain ⟨e, hs, hd, hpe⟩ := hstep
      refine ⟨_, P ++ [e], walk_append hP (IsDirectedWalk.cons hs (hd ▸ IsDirectedWalk.nil _)),
        fun e' he' ↦ ?_, rfl⟩
      rcases List.mem_append.mp he' with h1 | h2
      · exact hposP e' h1
      · rw [List.mem_singleton.mp h2]; exact hpe
  have hex_walk := hreach_aux (Finset.mem_filter.mp hsrc_mem).2
  let n₀ := Nat.find hex_walk
  obtain ⟨P, hP_walk, hP_pos, hP_len⟩ := Nat.find_spec hex_walk
  have hP_src_nd : (P.map G.src).Nodup := by
    by_contra hnot
    have hdup : ∃ L₁ L₂ L₃ e₁ e₂, P = L₁ ++ e₁ :: L₂ ++ e₂ :: L₃ ∧ G.src e₁ = G.src e₂ := by
      have haux : ∀ L : List E, ¬ (L.map G.src).Nodup →
          ∃ L₁ L₂ L₃ e₁ e₂, L = L₁ ++ e₁ :: L₂ ++ e₂ :: L₃ ∧ G.src e₁ = G.src e₂ := by
        intro L
        induction L with
        | nil => intro h; exact absurd List.nodup_nil h
        | cons a t ih =>
          intro h
          rw [List.map_cons, List.nodup_cons] at h
          by_cases hat : G.src a ∈ t.map G.src
          · obtain ⟨b, hbt, hsrc_eq⟩ := List.mem_map.mp hat
            obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hbt
            exact ⟨[], L₂, L₃, a, b, by simp, hsrc_eq.symm⟩
          · obtain ⟨L₁, L₂, L₃, e₁, e₂, rfl, hsrc_eq⟩ := ih fun hnd ↦ h ⟨hat, hnd⟩
            exact ⟨a :: L₁, L₂, L₃, e₁, e₂, by simp, hsrc_eq⟩
      exact haux P hnot
    obtain ⟨L₁, L₂, L₃, e₁, e₂, hPeq, hsrc_eq⟩ := hdup
    rw [hPeq, List.append_assoc] at hP_walk
    obtain ⟨w₁, hw₁, hw_mid⟩ := walk_split hP_walk
    cases hw_mid with
    | cons he₁ hw_after1 =>
      obtain ⟨w₂, _, hw_after2⟩ := walk_split hw_after1
      cases hw_after2 with
      | cons he₂ hw₃ =>
        have hw12 : w₁ = w₂ := by rw [← he₁, hsrc_eq, he₂]
        subst hw12
        have hshort := walk_append hw₁ (IsDirectedWalk.cons he₂ hw₃)
        have hpos_short : ∀ e ∈ L₁ ++ e₂ :: L₃, 0 < x e := by
          intro e he
          apply hP_pos e
          rw [hPeq]
          rcases List.mem_append.mp he with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        have hlt : (L₁ ++ e₂ :: L₃).length < n₀ := by
          dsimp only [n₀]
          rw [← hP_len, hPeq]; simp [List.length_append]
        exact Nat.find_min hex_walk hlt ⟨L₁ ++ e₂ :: L₃, hshort, hpos_short, rfl⟩
  have hsrc_not_in_P : G.src e₀ ∉ P.map G.src := by
    intro hmem
    obtain ⟨e', he'P, hsrc_eq⟩ := List.mem_map.mp hmem
    obtain ⟨L₁, L₂, hPeq⟩ := List.append_of_mem he'P
    rw [hPeq] at hP_walk
    obtain ⟨w, hw₁, hw₂⟩ := walk_split hP_walk
    cases hw₂ with
    | cons he' _ =>
      have hw_eq : w = G.src e₀ := he'.symm.trans hsrc_eq
      subst hw_eq
      have hpos1 : ∀ e ∈ L₁, 0 < x e := fun e he ↦ hP_pos e (hPeq ▸ List.mem_append_left _ he)
      have hlt : L₁.length < n₀ := by
        dsimp only [n₀]
        rw [← hP_len, hPeq]; simp
      exact Nat.find_min hex_walk hlt ⟨L₁, hw₁, hpos1, rfl⟩
  refine ⟨⟨G.src e₀, e₀ :: P, List.cons_ne_nil _ _, IsDirectedWalk.cons rfl hP_walk, ?_⟩, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨hsrc_not_in_P, hP_src_nd⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | heP
    · exact he₀
    · exact hP_pos e heP

/-- Flow decomposition of any nonnegative circulation `x` on `G` into at most `|E|`
vertex-simple directed cycles with positive weights (`main.tex:333-336`). -/
theorem exists_flowDecompose [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) {x : E → ℝ} (hx : G.IsCirculation x) :
    ∃ decomp : List (DirectedCycle G × ℝ),
      decomp.length ≤ Fintype.card E ∧
      (∀ p ∈ decomp, 0 < p.2) ∧
      (∀ e : E, x e = (decomp.map fun p ↦ p.2 * (if e ∈ p.1.edges then 1 else 0)).sum) ∧
      (decomp.map fun p ↦ p.2 * (p.1.edges.length : ℝ)).sum = ∑ e : E, x e ∧
      (∀ f : E → ℝ,
        (decomp.map fun p ↦ p.2 * (p.1.edges.map f).sum).sum = ∑ e : E, f e * x e) := by
  classical
  have haux : ∀ (k : ℕ) (y : E → ℝ),
      G.IsCirculation y →
      (Finset.univ.filter fun e : E ↦ 0 < y e).card ≤ k →
      ∃ decomp : List (DirectedCycle G × ℝ),
        decomp.length ≤ k ∧
        (∀ p ∈ decomp, 0 < p.2) ∧
        ∀ e : E, y e = (decomp.map fun p ↦ p.2 * (if e ∈ p.1.edges then 1 else 0)).sum := by
    intro k
    induction k with
    | zero =>
      intro y hy hcard
      have hzero : ∀ e : E, y e = 0 := by
        intro e
        have hempty : (Finset.univ.filter fun e' : E ↦ 0 < y e') = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        by_contra hne
        have hpos : 0 < y e := lt_of_le_of_ne ((isCirculation_iff.mp hy).1 e) (Ne.symm hne)
        have hmem : e ∈ Finset.univ.filter fun e' : E ↦ 0 < y e' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
      exact ⟨[], by simp, by simp, fun e ↦ by simp [hzero e]⟩
    | succ k ih =>
      intro y hy hcard
      by_cases hpos_ex : ∃ e : E, 0 < y e
      · obtain ⟨e₀, he₀⟩ := hpos_ex
        obtain ⟨C, hC_pos⟩ := G.exists_simple_cycle_of_pos hy he₀
        have hC_ne : C.edges.toFinset.Nonempty := by
          cases hCe : C.edges with
          | nil => exact absurd hCe C.nonempty
          | cons a t => exact ⟨a, by simp⟩
        obtain ⟨eMin, heMin_mem, heMin_le⟩ := Finset.exists_min_image C.edges.toFinset y hC_ne
        let w := y eMin
        have hw_pos : 0 < w := hC_pos eMin (List.mem_toFinset.mp heMin_mem)
        let y' : E → ℝ := fun e ↦ y e - walkFlow C.edges w e
        have hwalk_eq : ∀ e : E, walkFlow C.edges w e =
            w * (if e ∈ C.edges then 1 else 0) := by
          intro e
          rw [walkFlow_apply]
          by_cases hm : e ∈ C.edges
          · have hcnt : C.edges.count e = 1 := by
              have hle := List.nodup_iff_count_le_one.mp C.nodup e
              have hge : 1 ≤ C.edges.count e := List.count_pos_iff.mpr hm
              omega
            simp [hm, hcnt]
          · simp [hm, List.count_eq_zero.mpr hm]
        have hy'_circ : G.IsCirculation y' := by
          rw [isCirculation_iff]
          refine ⟨fun e ↦ ?_, fun u ↦ ?_⟩
          · simp only [y', hwalk_eq]
            by_cases hm : e ∈ C.edges
            · simp only [hm, ↓reduceIte, mul_one]
              have := heMin_le e (List.mem_toFinset.mpr hm)
              linarith
            · simp only [hm, ↓reduceIte, mul_zero, sub_zero]
              exact (isCirculation_iff.mp hy).1 e
          · have hsub : y' = y + (-1 : ℝ) • walkFlow C.edges w := by
              ext e; simp [y', sub_eq_add_neg]
            rw [hsub, G.div_add, G.div_smul, (isCirculation_iff.mp hy).2 u,
              G.div_walkFlow C.isWalk w u]
            ring
        have hsupp_sub : (Finset.univ.filter fun e : E ↦ 0 < y' e) ⊆
            (Finset.univ.filter fun e : E ↦ 0 < y e).erase eMin := by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at he ⊢
          refine ⟨?_, ?_⟩
          · intro heq
            rw [heq] at he
            have h0 : y' eMin = 0 := by
              simp [y', hwalk_eq, List.mem_toFinset.mp heMin_mem, w]
            linarith
          · have hw_nn : 0 ≤ walkFlow C.edges w e := by
              rw [hwalk_eq]; split_ifs <;> linarith
            dsimp [y'] at he
            linarith
        have heMin_supp : eMin ∈ Finset.univ.filter fun e : E ↦ 0 < y e :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_pos⟩
        have hcard' : (Finset.univ.filter fun e : E ↦ 0 < y' e).card ≤ k := by
          have h1 := Finset.card_le_card hsupp_sub
          rw [Finset.card_erase_of_mem heMin_supp] at h1
          omega
        obtain ⟨decomp', hlen', hpos', hsum'⟩ := ih y' hy'_circ hcard'
        refine ⟨(C, w) :: decomp', by simp [hlen'], ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hw_pos
          · exact hpos' p hp'
        · intro e
          simp only [List.map_cons, List.sum_cons, ← hsum' e, y', hwalk_eq]
          ring
      · push Not at hpos_ex
        have hzero : ∀ e : E, y e = 0 := fun e ↦
          le_antisymm (hpos_ex e) ((isCirculation_iff.mp hy).1 e)
        exact ⟨[], by simp, by simp, fun e ↦ by simp [hzero e]⟩
  obtain ⟨decomp, hlen, hpos, hpoint⟩ := haux (Fintype.card E) x hx (Finset.card_le_univ _)
  have hlin : ∀ f : E → ℝ,
      (decomp.map fun p ↦ p.2 * (p.1.edges.map f).sum).sum = ∑ e : E, f e * x e := by
    intro f
    have hstep : ∀ e : E, f e * x e =
        (decomp.map fun p ↦ p.2 * (if e ∈ p.1.edges then f e else 0)).sum := by
      intro e
      rw [hpoint e]
      clear hpoint hlen hpos
      induction decomp with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih]
        split_ifs <;> ring
    simp_rw [hstep]
    have hcomm : ∀ L : List (DirectedCycle G × ℝ),
        ∑ e : E, (L.map fun p ↦ p.2 * (if e ∈ p.1.edges then f e else 0)).sum =
          (L.map fun p ↦ p.2 * (p.1.edges.map f).sum).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        have hlist : ∀ l : List E, l.Nodup →
            (∑ e : E, if e ∈ l then f e else 0) = (l.map f).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a t ihl =>
            intro hnd'
            rw [List.nodup_cons] at hnd'
            have hsplit : ∀ e : E, (if e ∈ a :: t then f e else 0) =
                (if e = a then f a else 0) + if e ∈ t then f e else 0 := by
              intro e
              by_cases hea : e = a
              · subst hea; simp [hnd'.1]
              · simp [hea]
            simp_rw [hsplit, Finset.sum_add_distrib]
            have hsingle : (∑ e : E, if e = a then f a else 0) = f a := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro e _ hne; simp [hne]
              · intro hn; exact absurd (Finset.mem_univ a) hn
            rw [hsingle, ihl hnd'.2, List.map_cons, List.sum_cons]
        exact hlist p.1.edges p.1.nodup
    exact (hcomm decomp).symm
  have hcost : (decomp.map fun p ↦ p.2 * (p.1.edges.length : ℝ)).sum = ∑ e : E, x e := by
    have h1 := hlin (fun _ ↦ 1)
    simp only [one_mul, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h1
    exact h1
  exact ⟨decomp, hlen, hpos, hpoint, hcost, hlin⟩

end FlowDecompose

end PairedDigraph

/-! ### Randomized rounding bound & pessimistic-estimator derandomization (`main.tex:409-417`) -/

section Rounding

variable {ι Q : Type*} [Fintype Q]

/-- Elementary survival-product inequality: if every item `i` is sampled with probability
`p i = min (c * w i) 1`, and the covering items for `q` have total weight at least `1`, then
the probability that `q` is left uncovered is at most `Real.exp (-c)` (`main.tex:409-415`). -/
theorem survival_prod_le_exp_neg (items : List ι) (w : ι → ℝ) (covers : ι → Prop)
    [DecidablePred covers] (hw : ∀ i ∈ items, 0 ≤ w i) {c : ℝ} (hc : 0 ≤ c)
    (hcov : (1 : ℝ) ≤ (items.map fun i ↦ if covers i then w i else 0).sum) :
    (items.map fun i ↦ if covers i then 1 - min (c * w i) 1 else 1).prod ≤ Real.exp (-c) := by
  by_cases hhit : ∃ i ∈ items, covers i ∧ 1 ≤ c * w i
  · obtain ⟨i₀, hi₀, hc₀, hge1⟩ := hhit
    have hzero : (0 : ℝ) ∈ items.map fun i ↦ if covers i then 1 - min (c * w i) 1 else 1 := by
      refine List.mem_map.mpr ⟨i₀, hi₀, ?_⟩
      simp [hc₀, min_eq_right hge1]
    have hprod0 : (items.map fun i ↦ if covers i then 1 - min (c * w i) 1 else 1).prod = 0 :=
      List.prod_eq_zero hzero
    rw [hprod0]
    exact (Real.exp_pos _).le
  · push Not at hhit
    have hstep : ∀ L : List ι,
        (∀ i ∈ L, 0 ≤ w i) →
        (∀ i ∈ L, covers i → c * w i < 1) →
        (L.map fun i ↦ if covers i then 1 - min (c * w i) 1 else 1).prod ≤
          Real.exp (-c * (L.map fun i ↦ if covers i then w i else 0).sum) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons a t ih =>
        intro hwa hlt
        have hprod_nn :
            0 ≤ (t.map fun i ↦ if covers i then 1 - min (c * w i) 1 else 1).prod := by
          apply List.prod_nonneg
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          split_ifs with hci
          · linarith [min_le_right (c * w i) 1]
          · norm_num
        have iht := ih (fun i hi ↦ hwa i (List.mem_cons_of_mem a hi))
          (fun i hi ↦ hlt i (List.mem_cons_of_mem a hi))
        simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, Real.exp_add]
        by_cases hca : covers a
        · simp only [hca, ↓reduceIte]
          have ha_lt : c * w a < 1 := hlt a List.mem_cons_self hca
          rw [min_eq_left ha_lt.le]
          have h2 : 1 - c * w a ≤ Real.exp (-(c * w a)) := by
            have := Real.add_one_le_exp (-(c * w a))
            linarith
          have h3 : -(c * w a) = -c * w a := by ring
          rw [← h3]
          exact mul_le_mul h2 iht hprod_nn (Real.exp_pos _).le
        · simp only [hca, ↓reduceIte, mul_zero, Real.exp_zero, one_mul]
          exact iht
    refine (hstep items hw hhit).trans ?_
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- Union-bound failure probability for independent randomized rounding (`main.tex:409-415`):
sampling each item with probability `min (c * w i) 1` leaves at least one target `q : Q` uncovered
with probability at most `|Q| * Real.exp (-c)`. -/
theorem randomized_rounding_failure_prob_le (items : List ι) (w : ι → ℝ)
    (covers : Q → ι → Prop) [∀ q, DecidablePred (covers q)]
    (hw : ∀ i ∈ items, 0 ≤ w i) {c : ℝ} (hc : 0 ≤ c)
    (hcov : ∀ q : Q, (1 : ℝ) ≤ (items.map fun i ↦ if covers q i then w i else 0).sum) :
    ∑ q : Q, (items.map fun i ↦ if covers q i then 1 - min (c * w i) 1 else 1).prod ≤
      (Fintype.card Q : ℝ) * Real.exp (-c) := by
  calc ∑ q : Q, (items.map fun i ↦ if covers q i then 1 - min (c * w i) 1 else 1).prod
      ≤ ∑ _q : Q, Real.exp (-c) :=
        Finset.sum_le_sum fun q _ ↦ survival_prod_le_exp_neg items w (covers q) hw hc (hcov q)
    _ = (Fintype.card Q : ℝ) * Real.exp (-c) := by simp

private noncomputable def pessimisticPotential (covers : Q → ι → Prop)
    [∀ q, DecidablePred (covers q)] (p cost : ι → ℝ) (E₀ : ℝ)
    (st : List ι × List ι) : ℝ :=
  ((st.1.map cost).sum + (st.2.map fun i ↦ p i * cost i).sum) / (2 * E₀) +
    ∑ q : Q, if ∃ i ∈ st.1, covers q i then 0
      else (st.2.map fun i ↦ if covers q i then 1 - p i else 1).prod

/-- Deterministic derandomized rounding via Raghavan's method of conditional expectations
(`Cslib.PessimisticEstimator.greedy`, `main.tex:417`). Given a list of items with nonnegative
weights `w` and costs `cost` such that every target `q : Q` has covering weight `≥ 1`, returns a
sublist `chosen` covering every `q : Q` with total cost at most
`2 * Real.log (2 * |Q| + 2) * ∑ i, w i * cost i`. -/
noncomputable def derandomizedRound (items : List ι) (w cost : ι → ℝ)
    (covers : Q → ι → Prop) [∀ q, DecidablePred (covers q)] : List ι := by
  classical
  let c : ℝ := Real.log (2 * (Fintype.card Q : ℝ) + 2)
  let p : ι → ℝ := fun i ↦ min (c * w i) 1
  let E₀ : ℝ := (items.map fun i ↦ p i * cost i).sum
  exact if E₀ = 0 then
    items.filter fun i ↦ decide (0 < p i)
  else
    let branch : ι → Bool → List ι × List ι → List ι × List ι := fun r b st ↦
      match st.2 with
      | [] => st
      | _ :: rs => if b then (r :: st.1, rs) else (st.1, rs)
    (Cslib.PessimisticEstimator.greedy branch
      (pessimisticPotential covers p cost E₀) items ([], items)).1

theorem derandomizedRound_spec (items : List ι) (w cost : ι → ℝ)
    (covers : Q → ι → Prop) [∀ q, DecidablePred (covers q)]
    (hw : ∀ i ∈ items, 0 ≤ w i) (hcost : ∀ i ∈ items, 0 ≤ cost i)
    (hcov : ∀ q : Q, (1 : ℝ) ≤ (items.map fun i ↦ if covers q i then w i else 0).sum) :
    let chosen := derandomizedRound items w cost covers
    (∀ i ∈ chosen, i ∈ items) ∧
    (∀ q : Q, ∃ i ∈ chosen, covers q i) ∧
    (chosen.map cost).sum ≤
      2 * Real.log (2 * (Fintype.card Q : ℝ) + 2) *
        (items.map fun i ↦ w i * cost i).sum := by
  classical
  set c : ℝ := Real.log (2 * (Fintype.card Q : ℝ) + 2)
  have hc_pos : 0 < c := Real.log_pos
    (by have : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _; linarith)
  set p : ι → ℝ := fun i ↦ min (c * w i) 1
  have hp_range : ∀ i ∈ items, 0 ≤ p i ∧ p i ≤ 1 := fun i hi ↦
    ⟨le_min (mul_nonneg hc_pos.le (hw i hi)) (by norm_num), min_le_right _ _⟩
  set E₀ : ℝ := (items.map fun i ↦ p i * cost i).sum
  have hE₀_nn : 0 ≤ E₀ := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hp_range i hi).1 (hcost i hi)
  have hE₀_le : E₀ ≤ c * (items.map fun i ↦ w i * cost i).sum := by
    have haux : ∀ L : List ι, (∀ i ∈ L, 0 ≤ cost i) →
        (L.map fun i ↦ p i * cost i).sum ≤ c * (L.map fun i ↦ w i * cost i).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a t ih =>
        intro hct
        simp only [List.map_cons, List.sum_cons, mul_add]
        have ha : p a * cost a ≤ c * (w a * cost a) := by
          have h1 : p a ≤ c * w a := min_le_left _ _
          have h2 : 0 ≤ cost a := hct a List.mem_cons_self
          nlinarith
        have ht := ih (fun i hi ↦ hct i (List.mem_cons_of_mem a hi))
        linarith
    exact haux items hcost
  unfold derandomizedRound
  dsimp only
  split_ifs with hE₀_zero
  · refine ⟨fun i hi ↦ (List.mem_filter.mp hi).1, ?_, ?_⟩
    · intro q
      have hsum_pos : (0 : ℝ) < (items.map fun i ↦ if covers q i then w i else 0).sum :=
        lt_of_lt_of_le (by norm_num) (hcov q)
      have hex : ∃ i ∈ items, covers q i ∧ 0 < w i := by
        by_contra hno
        push Not at hno
        have hle0 : (items.map fun i ↦ if covers q i then w i else 0).sum ≤ 0 := by
          have haux : ∀ L : List ι, (∀ i ∈ L, covers q i → w i ≤ 0) →
              (L.map fun i ↦ if covers q i then w i else 0).sum ≤ 0 := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons a t ih =>
              intro h
              simp only [List.map_cons, List.sum_cons]
              have ha : (if covers q a then w a else 0) ≤ 0 := by
                split_ifs with hca
                · exact h a List.mem_cons_self hca
                · exact le_refl 0
              have ht := ih (fun i hi ↦ h i (List.mem_cons_of_mem a hi))
              linarith
          exact haux items hno
        linarith
      obtain ⟨i, hi, hci, hwi⟩ := hex
      have hpi : 0 < p i := lt_min (mul_pos hc_pos hwi) (by norm_num)
      exact ⟨i, List.mem_filter.mpr ⟨hi, decide_eq_true_eq.mpr hpi⟩, hci⟩
    · have hsum_zero : ((items.filter fun i ↦ decide (0 < p i)).map cost).sum = 0 := by
        have haux : ∀ L : List ι, (∀ i ∈ L, 0 ≤ p i) → (∀ i ∈ L, 0 ≤ cost i) →
            (L.map fun i ↦ p i * cost i).sum = 0 →
            ((L.filter fun i ↦ decide (0 < p i)).map cost).sum = 0 := by
          intro L
          induction L with
          | nil => intro _ _ _; simp
          | cons a t ih =>
            intro hpL hcL hsum0
            simp only [List.map_cons, List.sum_cons] at hsum0
            have ha_nn : 0 ≤ p a * cost a :=
              mul_nonneg (hpL a List.mem_cons_self) (hcL a List.mem_cons_self)
            have ht_nn : 0 ≤ (t.map fun i ↦ p i * cost i).sum := by
              apply List.sum_nonneg
              intro x hx
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
              exact mul_nonneg (hpL i (List.mem_cons_of_mem a hi))
                (hcL i (List.mem_cons_of_mem a hi))
            have ha0 : p a * cost a = 0 := by linarith
            have ht0 : (t.map fun i ↦ p i * cost i).sum = 0 := by linarith
            have iht := ih (fun i hi ↦ hpL i (List.mem_cons_of_mem a hi))
              (fun i hi ↦ hcL i (List.mem_cons_of_mem a hi)) ht0
            simp only [List.filter_cons]
            by_cases hpa : 0 < p a
            · have hca0 : cost a = 0 := (mul_eq_zero.mp ha0).resolve_left (ne_of_gt hpa)
              simp [hpa, hca0, iht]
            · simp [hpa, iht]
        exact haux items (fun i hi ↦ (hp_range i hi).1) hcost hE₀_zero
      rw [hsum_zero]
      have hsum_nn : 0 ≤ (items.map fun i ↦ w i * cost i).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact mul_nonneg (hw i hi) (hcost i hi)
      exact mul_nonneg (by positivity) hsum_nn
  · have hE₀_pos : 0 < E₀ := lt_of_le_of_ne hE₀_nn (Ne.symm hE₀_zero)
    let branch : ι → Bool → List ι × List ι → List ι × List ι := fun r b st ↦
      match st.2 with
      | [] => st
      | _ :: rs => if b then (r :: st.1, rs) else (st.1, rs)
    let Φ := pessimisticPotential covers p cost E₀
    let Inv : List ι → List ι × List ι → Prop := fun rem st ↦
      st.2 = rem ∧ (∀ i ∈ st.1, i ∈ items) ∧ (∀ i ∈ rem, i ∈ items)
    have hbranch : ∀ r rs st b, Inv (r :: rs) st → Inv rs (branch r b st) := by
      intro r rs ⟨ch, rm⟩ b ⟨hrm, hch_sub, hrem_sub⟩
      dsimp only at hrm hch_sub
      subst hrm
      cases b
      · exact ⟨rfl, hch_sub, fun i hi ↦ hrem_sub i (List.mem_cons_of_mem r hi)⟩
      · refine ⟨rfl, ?_, fun i hi ↦ hrem_sub i (List.mem_cons_of_mem r hi)⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hrem_sub i List.mem_cons_self
        · exact hch_sub i hi'
    have hmin : ∀ r rs st, Inv (r :: rs) st →
        min (Φ (branch r true st)) (Φ (branch r false st)) ≤ Φ st := by
      intro r rs ⟨ch, rm⟩ ⟨hrm, _, hrem_sub⟩
      dsimp only at hrm
      subst hrm
      have hpr := hp_range r (hrem_sub r List.mem_cons_self)
      have hconv : p r * Φ (r :: ch, rs) + (1 - p r) * Φ (ch, rs) = Φ (ch, r :: rs) := by
        unfold Φ pessimisticPotential
        have hcost_id :
            p r * (((r :: ch).map cost).sum + (rs.map fun i ↦ p i * cost i).sum) / (2 * E₀) +
            (1 - p r) * ((ch.map cost).sum + (rs.map fun i ↦ p i * cost i).sum) / (2 * E₀) =
            ((ch.map cost).sum + ((r :: rs).map fun i ↦ p i * cost i).sum) / (2 * E₀) := by
          simp only [List.map_cons, List.sum_cons]
          ring
        have hcov_id : ∀ q : Q,
            p r * (if ∃ i ∈ r :: ch, covers q i then (0 : ℝ)
              else (rs.map fun i ↦ if covers q i then 1 - p i else 1).prod) +
            (1 - p r) * (if ∃ i ∈ ch, covers q i then (0 : ℝ)
              else (rs.map fun i ↦ if covers q i then 1 - p i else 1).prod) =
            if ∃ i ∈ ch, covers q i then (0 : ℝ)
            else ((r :: rs).map fun i ↦ if covers q i then 1 - p i else 1).prod := by
          intro q
          by_cases hchq : ∃ i ∈ ch, covers q i
          · simp [hchq]
          · by_cases hrq : covers q r
            · simp [hchq, hrq]
            · have hrc : ¬ ∃ i ∈ r :: ch, covers q i := by
                rintro ⟨i, hi, hci⟩
                rcases List.mem_cons.mp hi with rfl | hi'
                · exact hrq hci
                · exact hchq ⟨i, hi', hci⟩
              simp only [hchq, hrc, hrq, ↓reduceIte, List.map_cons, List.prod_cons, one_mul]
              ring
        have hsum_combine :
            p r * (∑ q : Q, if ∃ i ∈ r :: ch, covers q i then (0 : ℝ)
              else (rs.map fun i ↦ if covers q i then 1 - p i else 1).prod) +
            (1 - p r) * (∑ q : Q, if ∃ i ∈ ch, covers q i then (0 : ℝ)
              else (rs.map fun i ↦ if covers q i then 1 - p i else 1).prod) =
            ∑ q : Q, if ∃ i ∈ ch, covers q i then (0 : ℝ)
              else ((r :: rs).map fun i ↦ if covers q i then 1 - p i else 1).prod := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ hcov_id q
        have hmul_div1 :
            p r * ((((r :: ch).map cost).sum + (rs.map fun i ↦ p i * cost i).sum) / (2 * E₀)) =
              p r * (((r :: ch).map cost).sum + (rs.map fun i ↦ p i * cost i).sum) / (2 * E₀) := by
          ring
        have hmul_div2 :
            (1 - p r) * (((ch.map cost).sum + (rs.map fun i ↦ p i * cost i).sum) / (2 * E₀)) =
              (1 - p r) * ((ch.map cost).sum + (rs.map fun i ↦ p i * cost i).sum) / (2 * E₀) := by
          ring
        linarith
      change min (Φ (r :: ch, rs)) (Φ (ch, rs)) ≤ Φ (ch, r :: rs)
      rw [← hconv]
      have h1 : min (Φ (r :: ch, rs)) (Φ (ch, rs)) ≤ Φ (r :: ch, rs) := min_le_left _ _
      have h2 : min (Φ (r :: ch, rs)) (Φ (ch, rs)) ≤ Φ (ch, rs) := min_le_right _ _
      nlinarith [hpr.1, hpr.2]
    have hinit_inv : Inv items ([], items) := ⟨rfl, by simp, fun _ h ↦ h⟩
    obtain ⟨⟨hrem_empty, hch_sub, _⟩, hle_init⟩ :=
      Cslib.PessimisticEstimator.greedy_spec branch Φ Inv hbranch hmin items ([], items) hinit_inv
    set stFinal := Cslib.PessimisticEstimator.greedy branch Φ items ([], items)
    have hinit_lt : Φ ([], items) < 1 := by
      unfold Φ pessimisticPotential
      simp only [List.map_nil, List.sum_nil, zero_add, List.not_mem_nil, false_and, exists_false,
        ↓reduceIte]
      have hhalf : E₀ / (2 * E₀) = 1 / 2 := by
        have : E₀ ≠ 0 := ne_of_gt hE₀_pos
        field_simp
      rw [hhalf]
      have hfail := randomized_rounding_failure_prob_le items w covers hw hc_pos.le hcov
      have hexp_eq : Real.exp (-c) = 1 / (2 * (Fintype.card Q : ℝ) + 2) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      rw [hexp_eq] at hfail
      have hlt_half : (Fintype.card Q : ℝ) * (1 / (2 * (Fintype.card Q : ℝ) + 2)) < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hfinal_lt : Φ stFinal < 1 := lt_of_le_of_lt hle_init hinit_lt
    unfold Φ pessimisticPotential at hfinal_lt
    rw [hrem_empty] at hfinal_lt
    simp only [List.map_nil, List.sum_nil, add_zero, List.prod_nil] at hfinal_lt
    have hch_cost_nn : 0 ≤ (stFinal.1.map cost).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hcost i (hch_sub i hi)
    have hsum_ind_nn : (0 : ℝ) ≤ ∑ q : Q, if ∃ i ∈ stFinal.1, covers q i then (0 : ℝ) else 1 := by
      apply Finset.sum_nonneg
      intro q _
      split_ifs <;> norm_num
    refine ⟨hch_sub, ?_, ?_⟩
    · intro q
      by_contra hnot
      have hterm_ge : (1 : ℝ) ≤ ∑ q' : Q, if ∃ i ∈ stFinal.1, covers q' i then (0 : ℝ) else 1 := by
        have h1 := Finset.single_le_sum (f := fun q' : Q ↦
          if ∃ i ∈ stFinal.1, covers q' i then (0 : ℝ) else 1)
          (fun q' _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ q)
        simpa [hnot] using h1
      have hdiv_nn : 0 ≤ (stFinal.1.map cost).sum / (2 * E₀) :=
        div_nonneg hch_cost_nn (by positivity)
      linarith
    · have hdiv_lt : (stFinal.1.map cost).sum / (2 * E₀) < 1 := by linarith
      have hle_2E₀ : (stFinal.1.map cost).sum ≤ 2 * E₀ := by
        have := (div_lt_one (by positivity : (0 : ℝ) < 2 * E₀)).mp hdiv_lt
        linarith
      linarith

end Rounding

end Papers.arxiv_2402_17322
