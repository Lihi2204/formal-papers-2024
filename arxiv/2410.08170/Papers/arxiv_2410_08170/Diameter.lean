module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.Defs
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Feasibility and Diameter Analysis (Lemma 3.2)

This module proves Lemma 3.2 of Hershkowitz and Huang,
*Simple Length-Constrained Minimum Spanning Trees* (`arXiv:2410.08170`): after `R` rounds of
Algorithm 1 with sampling probability `p`, all non-root vertices are deactivated with probability at
least `1 - (n - 1) * p ^ R`, and on that event the returned rooted shortest-path tree is a spanning
tree of `G` with diameter at most `2 * R * h`. Specializing to `p = n ^ (-ε)` and `R = ⌈3 / ε⌉`
yields diameter at most `(8 / ε) * h` with probability at least `1 - n ^ (-2)`.

## Main results

* `Papers.arxiv_2410_08170.roundState_invariant_with`: deterministic hop-distance invariant
  maintained across rounds of Algorithm 1.
* `Papers.arxiv_2410_08170.prob_mem_active_roundsWith`: exact survival probability `p ^ R` of
  each non-root vertex after `R` rounds.
* `Papers.arxiv_2410_08170.prob_not_allDeactivated_roundsWith_le`: union bound
  `(n - 1) * p ^ R` on having any surviving non-root vertex after `R` rounds.
* `Papers.arxiv_2410_08170.lemma_randstarsfeasiblediameter_general`: general `(p, R)` feasibility
  and diameter guarantee for Algorithm 1.
* `lemma_randstarsfeasiblediameter`: Lemma 3.2 for `p = n ^ (-ε)` and `R = ⌈3 / ε⌉`.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph
open scoped NNReal ENNReal

section RoundInvariants

/-- Deterministic invariant of `algStarsRoundsWithPMF`: after `R` rounds, every state `(T_R, S_R)`
in the support satisfies `r ∈ S_R`, `T_R ≤ G`, and every vertex is within distance `R * h` of some
active vertex in `S_R`. -/
theorem roundState_invariant_with {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {pathGraph : V → V → SimpleGraph V} {nearest : Finset V → V → V}
    (hP_le : ∀ u v, pathGraph u v ≤ G)
    (hP_dist : ∀ u v, (pathGraph u v).edist u v ≤ h)
    (hN_mem : ∀ S : Finset V, S.Nonempty → ∀ u, nearest S u ∈ S)
    (r : V) (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ (R : ℕ) (st : RoundState V),
      st ∈ (algStarsRoundsWithPMF pathGraph nearest r p hp R).support →
      r ∈ st.active ∧ st.subgraph ≤ G ∧
        ∀ u : V, ∃ s ∈ st.active, st.subgraph.edist u s ≤ (R * h : ℕ) := by
  intro R
  induction R with
  | zero =>
    intro st hst
    rw [algStarsRoundsWithPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    refine ⟨Finset.mem_univ r, bot_le, fun u => ⟨u, Finset.mem_univ u, ?_⟩⟩
    simp
  | succ R ih =>
    intro st hst
    rw [algStarsRoundsWithPMF_succ, PMF.mem_support_bind_iff] at hst
    obtain ⟨st₀, hst₀, hstep⟩ := hst
    obtain ⟨hr₀, hle₀, hdist₀⟩ := ih st₀ hst₀
    rw [algStarsRoundWithPMF_eq_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨Scurr, hScurr, rfl⟩ := hstep
    have hr' : r ∈ Scurr := mem_support_sampleActivePMF_root r p hp st₀.active Scurr hScurr
    have hle' : mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr ≤ G :=
      mergeStepWith_le hle₀ hP_le
    refine ⟨hr', hle', fun u => ?_⟩
    obtain ⟨s, hs_mem, hs_dist⟩ := hdist₀ u
    have hmono : (mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr).edist u s ≤
        st₀.subgraph.edist u s :=
      SimpleGraph.edist_anti (le_mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr)
    by_cases hs_curr : s ∈ Scurr
    · refine ⟨s, hs_curr, hmono.trans (hs_dist.trans ?_)⟩
      exact_mod_cast Nat.mul_le_mul_right h (Nat.le_succ R)
    · have hs_diff : s ∈ st₀.active \ Scurr := Finset.mem_sdiff.mpr ⟨hs_mem, hs_curr⟩
      let s' : V := nearest Scurr s
      have hs'_mem : s' ∈ Scurr := hN_mem Scurr ⟨r, hr'⟩ s
      have hpath_le : pathGraph s s' ≤
          mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr :=
        pathGraph_le_mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr hs_diff
      have hstep_dist :
          (mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr).edist s s' ≤ h :=
        (SimpleGraph.edist_anti hpath_le).trans (hP_dist s s')
      refine ⟨s', hs'_mem, ?_⟩
      calc
        (mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr).edist u s'
          ≤ (mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr).edist u s +
              (mergeStepWith pathGraph nearest st₀.subgraph st₀.active Scurr).edist s s' :=
            SimpleGraph.edist_triangle
        _ ≤ (R * h : ℕ) + (h : ℕ) := add_le_add (hmono.trans hs_dist) hstep_dist
        _ = (((R + 1) * h : ℕ) : ℕ∞) := by
            push_cast
            ring

/-- Whenever `st` satisfies the round invariant and all non-root vertices are deactivated
(`st.active = {r}`), `st.subgraph` is connected with eccentricity at `r` at most `R * h`, so any
BFS tree `H` of `st.subgraph` rooted at `r` is a spanning tree of `G` with diameter at most
`2 * R * h`. -/
theorem isSpanningTree_and_ediam_of_active_eq_singleton {V : Type*} {G H : SimpleGraph V}
    {h R : ℕ} {r : V} {st : RoundState V}
    (hle : st.subgraph ≤ G)
    (hdist : ∀ u : V, ∃ s ∈ st.active, st.subgraph.edist u s ≤ (R * h : ℕ))
    (hact : st.active = {r})
    (hbfs : st.subgraph.IsBFSTree H r) :
    G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h := by
  have hecc : ∀ u : V, st.subgraph.edist r u ≤ (R * h : ℕ) := by
    intro u
    obtain ⟨s, hs, hdu⟩ := hdist u
    rw [hact, Finset.mem_singleton] at hs
    subst hs
    rwa [SimpleGraph.edist_comm]
  have hconn : st.subgraph.Connected := by
    have : Nonempty V := ⟨r⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu : st.subgraph.Reachable r u :=
      SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hecc u))
    have hv : st.subgraph.Reachable r v :=
      SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hecc v))
    exact hu.symm.trans hv
  have hspan : G.IsSpanningTree H := ⟨hbfs.le.trans hle, hbfs.isTree⟩
  have hHecc : H.eccent r ≤ (R * h : ℕ) := by
    rw [SimpleGraph.eccent_le_iff]
    intro u
    have hreachH : H.Reachable r u := hbfs.isTree.connected r u
    have hreachS : st.subgraph.Reachable r u := hconn r u
    rw [← hreachH.coe_dist_eq_edist, hbfs.dist_eq u, hreachS.coe_dist_eq_edist]
    exact hecc u
  have hHediam : H.ediam ≤ (2 * R * h : ℕ) := by
    calc
      H.ediam ≤ 2 * H.eccent r := SimpleGraph.ediam_le_two_mul_eccent r
      _ ≤ 2 * ((R * h : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * R * h : ℕ) : ℕ∞) := by push_cast; ring
  have hHdiam : H.diam ≤ 2 * R * h := by
    have hne : H.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hHediam
    have hcoe : (H.diam : ℕ∞) = H.ediam := SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne
    exact_mod_cast (hcoe.le.trans hHediam)
  exact ⟨hspan, hHediam, hHdiam⟩

end RoundInvariants

section DeactivationProb

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact one-round retention probability for any non-root vertex `v ≠ r`: equal to `p` if `v ∈ S`
and `0` otherwise. -/
lemma prob_mem_sampleActivePMF (r : V) (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) {v : V}
    (hv : v ≠ r) :
    (sampleActivePMF r p hp S).toOuterMeasure {S' : Finset V | v ∈ S'} =
      if v ∈ S then (p : ℝ≥0∞) else 0 := by
  rw [sampleActivePMF_eq_map, PMF.toOuterMeasure_map_apply]
  by_cases hvS : v ∈ S
  · rw [ite_eq_left hvS]
    have hpre :
        (fun coins : V → Bool => insert r (S.filter fun u => coins u = true)) ⁻¹'
          {S' : Finset V | v ∈ S'} =
          (fun coins : V → Bool => coins v) ⁻¹' {true} := by
      ext coins
      simp [hv, hvS]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
    simp
  · rw [ite_eq_right hvS]
    have hpre :
        (fun coins : V → Bool => insert r (S.filter fun u => coins u = true)) ⁻¹'
          {S' : Finset V | v ∈ S'} = ∅ := by
      ext coins
      simp [hv, hvS]
    rw [hpre]
    simp

/-- Exact survival probability of a non-root vertex `v ≠ r` after `R` rounds of Algorithm 1:
`Pr(v ∈ S_R) = p ^ R`. -/
theorem prob_mem_active_roundsWith (pathGraph : V → V → SimpleGraph V)
    (nearest : Finset V → V → V) (r : V) (p : ℝ≥0) (hp : p ≤ 1) {v : V} (hv : v ≠ r) :
    ∀ R : ℕ,
      (algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
        {st : RoundState V | v ∈ st.active} = (p : ℝ≥0∞) ^ R := by
  intro R
  induction R with
  | zero =>
    rw [algStarsRoundsWithPMF_zero, PMF.toOuterMeasure_pure_apply]
    simp
  | succ R ih =>
    rw [algStarsRoundsWithPMF_succ, PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ st : RoundState V,
        (algStarsRoundWithPMF pathGraph nearest r p hp st).toOuterMeasure
          {st' : RoundState V | v ∈ st'.active} =
          if v ∈ st.active then (p : ℝ≥0∞) else 0 := by
      intro st
      rw [algStarsRoundWithPMF_eq_map, PMF.toOuterMeasure_map_apply]
      exact prob_mem_sampleActivePMF r p hp st.active hv
    simp_rw [hstep]
    have h1 : (∑' st : RoundState V,
        algStarsRoundsWithPMF pathGraph nearest r p hp R st *
          if v ∈ st.active then (p : ℝ≥0∞) else 0) =
        (p : ℝ≥0∞) *
          (algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
            {st : RoundState V | v ∈ st.active} := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun st => ?_
      by_cases hvs : v ∈ st.active
      · simp [hvs, mul_comm]
      · simp [hvs]
    rw [h1, ih, pow_succ']

/-- Union bound: the probability that some non-root vertex remains active after `R` rounds is at
most `(n - 1) * p ^ R`. -/
theorem prob_not_allDeactivated_roundsWith_le (pathGraph : V → V → SimpleGraph V)
    (nearest : Finset V → V → V) (r : V) (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    ((algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
      {st : RoundState V | st.active ≠ {r}}).toReal ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ R := by
  have hroot : ∀ st ∈ (algStarsRoundsWithPMF pathGraph nearest r p hp R).support,
      r ∈ st.active := by
    induction R with
    | zero =>
      intro st hst
      rw [algStarsRoundsWithPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hst
      subst hst
      exact Finset.mem_univ r
    | succ R _ =>
      intro st hst
      rw [algStarsRoundsWithPMF_succ, PMF.mem_support_bind_iff] at hst
      obtain ⟨st₀, _, hstep⟩ := hst
      rw [algStarsRoundWithPMF_eq_map, PMF.mem_support_map_iff] at hstep
      obtain ⟨Scurr, hScurr, rfl⟩ := hstep
      exact mem_support_sampleActivePMF_root r p hp st₀.active Scurr hScurr
  have hbool :
      (algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
        {st : RoundState V | st.active ≠ {r}} ≤
      ∑ v ∈ Finset.univ.erase r,
        (algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
          {st : RoundState V | v ∈ st.active} := by
    let μ := algStarsRoundsWithPMF pathGraph nearest r p hp R
    have hE : μ.toOuterMeasure {st : RoundState V | st.active ≠ {r}} =
        (μ.map fun st => decide (st.active ≠ {r})) true := by
      rw [Cslib.Probability.PMF.map_apply_true,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun st => ?_
      rw [Set.indicator_apply]
      by_cases h : st.active ≠ {r} <;> simp [h]
    have hF : ∀ v : V, μ.toOuterMeasure {st : RoundState V | v ∈ st.active} =
        (μ.map fun st => decide (v ∈ st.active)) true := by
      intro v
      rw [Cslib.Probability.PMF.map_apply_true,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun st => ?_
      rw [Set.indicator_apply]
      by_cases h : v ∈ st.active <;> simp [Set.mem_ofPred_eq, h]
    change μ.toOuterMeasure {st : RoundState V | st.active ≠ {r}} ≤
      ∑ v ∈ Finset.univ.erase r, μ.toOuterMeasure {st : RoundState V | v ∈ st.active}
    rw [hE]
    simp_rw [hF]
    refine Cslib.Probability.PMF.map_true_le_sum μ (Finset.univ.erase r) fun st hst hne => ?_
    have hne' : st.active ≠ {r} := of_decide_eq_true hne
    have hr : r ∈ st.active := hroot st hst
    by_contra hall
    push Not at hall
    apply hne'
    ext v
    simp only [Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hvr
      have hv_er : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩
      exact absurd (decide_eq_true hv) (hall v hv_er)
    · rintro rfl
      exact hr
  have hsum :
      ∑ v ∈ Finset.univ.erase r,
        (algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
          {st : RoundState V | v ∈ st.active} =
      ((Fintype.card V - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞) ^ R := by
    have hterm : ∀ v ∈ Finset.univ.erase r,
        (algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
          {st : RoundState V | v ∈ st.active} = (p : ℝ≥0∞) ^ R := fun v hv =>
      prob_mem_active_roundsWith pathGraph nearest r p hp (Finset.mem_erase.mp hv).1 R
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul]
  have hle_enn :
      (algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
        {st : RoundState V | st.active ≠ {r}} ≤
      ((Fintype.card V - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞) ^ R :=
    hbool.trans_eq hsum
  have hne_top : (((Fintype.card V - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞) ^ R) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hreal := ENNReal.toReal_mono hne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal] at hreal
  exact hreal

/-- Lower bound on full deactivation probability after `R` rounds:
`Pr(S_R = {r}) ≥ 1 - (n - 1) * p ^ R`. -/
theorem prob_allDeactivated_roundsWith_ge (pathGraph : V → V → SimpleGraph V)
    (nearest : Finset V → V → V) (r : V) (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    1 - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ R ≤
      ((algStarsRoundsWithPMF pathGraph nearest r p hp R).toOuterMeasure
        {st : RoundState V | st.active = {r}}).toReal := by
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (algStarsRoundsWithPMF pathGraph nearest r p hp R) {st : RoundState V | st.active = {r}}
  have hset : ({st : RoundState V | st.active = {r}} : Set (RoundState V))ᶜ =
      {st : RoundState V | st.active ≠ {r}} := rfl
  rw [hset] at hcompl
  linarith [prob_not_allDeactivated_roundsWith_le pathGraph nearest r p hp R]

end DeactivationProb

section DiameterLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- General diameter and spanning-tree guarantee for any valid instantiation of Algorithm 1 with
sampling probability `p` and `R` rounds. -/
theorem diameter_prob_with_ge {G : SimpleGraph V} {h : ℕ}
    {pathGraph : V → V → SimpleGraph V} {nearest : Finset V → V → V}
    {spt : SimpleGraph V → SimpleGraph V} {r : V}
    (hP_le : ∀ u v, pathGraph u v ≤ G)
    (hP_dist : ∀ u v, (pathGraph u v).edist u v ≤ h)
    (hN_mem : ∀ S : Finset V, S.Nonempty → ∀ u, nearest S u ∈ S)
    (hspt : ∀ H : SimpleGraph V, H.Connected → H.IsBFSTree (spt H) r)
    (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    1 - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ R ≤
      ((algStarsWithPMF pathGraph nearest spt r p hp R).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h}).toReal := by
  let μ := algStarsRoundsWithPMF pathGraph nearest r p hp R
  have hsub :
      μ.toOuterMeasure {st : RoundState V | st.active = {r}} ≤
        (algStarsWithPMF pathGraph nearest spt r p hp R).toOuterMeasure
          {H : SimpleGraph V |
            G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h} := by
    rw [algStarsWithPMF_eq_map, PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun st => ?_
    change Set.indicator {st : RoundState V | st.active = {r}} (⇑μ) st ≤
      Set.indicator ((fun st : RoundState V => spt st.subgraph) ⁻¹'
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h}) (⇑μ) st
    by_cases hsupp : st ∈ μ.support
    · by_cases hact : st.active = {r}
      · obtain ⟨_, hle, hdist⟩ :=
          roundState_invariant_with hP_le hP_dist hN_mem r p hp R st hsupp
        have hconn : st.subgraph.Connected := by
          have : Nonempty V := ⟨r⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          have hreach_of : ∀ x : V, st.subgraph.Reachable r x := by
            intro x
            obtain ⟨s, hs, hdx⟩ := hdist x
            rw [hact, Finset.mem_singleton] at hs
            subst hs
            rw [SimpleGraph.edist_comm] at hdx
            exact SimpleGraph.reachable_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdx)
          exact (hreach_of u).symm.trans (hreach_of v)
        have hok := isSpanningTree_and_ediam_of_active_eq_singleton
          hle hdist hact (hspt st.subgraph hconn)
        have hmem : st ∈ (fun st : RoundState V => spt st.subgraph) ⁻¹'
            {H : SimpleGraph V |
              G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h} := hok
        rw [Set.indicator_of_mem hact, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hact]
        exact zero_le
    · classical
      have hzero : μ st = 0 := by simpa [PMF.mem_support_iff] using hsupp
      rw [Set.indicator_apply, Set.indicator_apply, hzero]
      split_ifs <;> exact le_rfl
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
  exact (prob_allDeactivated_roundsWith_ge pathGraph nearest r p hp R).trans hmono

/-- General `(p, R)` version of Lemma 3.2 for
`algStarsPMF`: with probability at least `1 - (n - 1) * p ^ R`, Algorithm 1 outputs a spanning tree
of `G` with diameter at most `2 * R * h`. -/
theorem lemma_randstarsfeasiblediameter_general {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) (w : Sym2 V → ℝ) (r : V)
    (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    1 - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ R ≤
      ((algStarsPMF G w r h p hp R).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h}).toReal := by
  rw [algStarsPMF_eq]
  exact diameter_prob_with_ge
    (minHopWalkGraph_le G w h)
    (fun u v => edist_minHopWalkGraph_le (hG.edist_le u v) w)
    (fun _ hS u => nearestSampled_mem hS u)
    (fun _ hconn => isBFSTree_bfsForest hconn r)
    p hp R

/-- Arithmetic helper: for any `n ≥ 1` and `ε > 0`, `(n - 1) * (n ^ (-ε)) ^ ⌈3 / ε⌉ ≤ n ^ (-2)`. -/
lemma deactivation_failure_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((n - 1 : ℕ) : ℝ) * ((n : ℝ) ^ (-ε)) ^ algStarsRoundCount ε ≤ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : (3 / ε : ℝ) ≤ (algStarsRoundCount ε : ℝ) := algStarsRoundCount_ge ε
  have hexp : -(algStarsRoundCount ε : ℝ) * ε ≤ (-3 : ℝ) := by
    have h1 : (3 : ℝ) ≤ (algStarsRoundCount ε : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hR hε.le
      rwa [div_mul_cancel₀ _ hε.ne'] at this
    linarith
  have hpow : ((n : ℝ) ^ (-ε)) ^ algStarsRoundCount ε ≤ (n : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-ε)), ← Real.rpow_mul hn_pos.le]
    have hmul : -ε * (algStarsRoundCount ε : ℝ) ≤ (-3 : ℝ) := by linarith
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hmul
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n 1
  calc
    ((n - 1 : ℕ) : ℝ) * ((n : ℝ) ^ (-ε)) ^ algStarsRoundCount ε
      ≤ (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by
        exact mul_le_mul hn1 hpow (by positivity) hn_pos.le
    _ = ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
        have h3 : (n : ℝ) ^ (-3 : ℝ) = ((n : ℝ) ^ (3 : ℕ))⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast]
        rw [h3]
        field_simp

/-- Arithmetic helper: for `0 < ε ≤ 1`, `2 * ⌈3 / ε⌉ ≤ 8 / ε`. -/
lemma two_mul_roundCount_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (2 * (algStarsRoundCount ε : ℝ)) ≤ 8 / ε := by
  have hceil : (algStarsRoundCount ε : ℝ) < 3 / ε + 1 := algStarsRoundCount_lt hε0
  have hone : (1 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have h8 : (8 / ε : ℝ) = 2 * (3 / ε + 1 / ε) := by ring
  linarith

/-- **Lemma 3.2 (Diameter)** (`\label{lemma:randstarsfeasiblediameter}`, `main.tex:370–372`):
for `0 < ε ≤ 1`, Algorithm 1 with `R = ⌈3 / ε⌉` rounds and sampling probability `p = n ^ (-ε)`
terminates with probability at least `1 - n ^ (-2)` with a spanning tree of `G` of diameter at most
`2 * ⌈3 / ε⌉ * h ≤ (8 / ε) * h`. -/
theorem lemma_randstarsfeasiblediameter {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) (w : Sym2 V → ℝ) (r : V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ((Fintype.card V : ℝ) ^ (2 : ℕ))⁻¹ ≤
      ((algStarsPMF G w r h (algStarsProb V ε) (algStarsProb_le_one r hε0.le)
        (algStarsRoundCount ε)).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧
            H.ediam ≤ (2 * algStarsRoundCount ε * h : ℕ) ∧
            (H.diam : ℝ) ≤ (8 / ε) * (h : ℝ)}).toReal := by
  have : Nonempty V := ⟨r⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hfail := deactivation_failure_bound hn hε0
  have hgen := lemma_randstarsfeasiblediameter_general hG w r
    (algStarsProb V ε) (algStarsProb_le_one r hε0.le) (algStarsRoundCount ε)
  have hdiam_bound : ∀ H : SimpleGraph V,
      H.diam ≤ 2 * algStarsRoundCount ε * h → (H.diam : ℝ) ≤ (8 / ε) * (h : ℝ) := by
    intro H hH
    have h1 : (H.diam : ℝ) ≤ (2 * (algStarsRoundCount ε : ℝ)) * (h : ℝ) := by
      exact_mod_cast hH
    exact h1.trans (mul_le_mul_of_nonneg_right (two_mul_roundCount_le hε0 hε1) (Nat.cast_nonneg h))
  have hsub :
      (algStarsPMF G w r h (algStarsProb V ε) (algStarsProb_le_one r hε0.le)
        (algStarsRoundCount ε)).toOuterMeasure
          {H : SimpleGraph V |
            G.IsSpanningTree H ∧
              H.ediam ≤ (2 * algStarsRoundCount ε * h : ℕ) ∧
              H.diam ≤ 2 * algStarsRoundCount ε * h} ≤
      (algStarsPMF G w r h (algStarsProb V ε) (algStarsProb_le_one r hε0.le)
        (algStarsRoundCount ε)).toOuterMeasure
          {H : SimpleGraph V |
            G.IsSpanningTree H ∧
              H.ediam ≤ (2 * algStarsRoundCount ε * h : ℕ) ∧
              (H.diam : ℝ) ≤ (8 / ε) * (h : ℝ)} :=
    MeasureTheory.OuterMeasure.mono _ fun H hH => ⟨hH.1, hH.2.1, hdiam_bound H hH.2.2⟩
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
  rw [algStarsProb_coe] at hgen
  linarith

end DiameterLemmas

end Papers.arxiv_2410_08170
