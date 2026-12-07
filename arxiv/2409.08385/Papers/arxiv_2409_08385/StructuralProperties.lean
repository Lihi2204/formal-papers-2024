module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Affar, Hugh Medal, "A Successive
   Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
   Decision-Dependent Probability Distributions", arXiv:2409.08385 (v1),
   https://arxiv.org/abs/2409.08385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08385.ProblemModel

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Structural Properties of Tri-Level Stochastic Defender-Attacker Problems (`arXiv:2409.08385`)

Formalization of Section 4 of Samuel Affar and Hugh Medal,
*A Successive Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
Decision-Dependent Probability Distributions* (`arXiv:2409.08385v1`), bridging directly to
`PaperLib.Optimization.StochasticProgramming.PartitionJensen`:

- **Partition-refined Jensen bounds (`proposition1_convex`, `proposition1_concave`)**: refinement
  `Φ ≤ Φ'` monotonically increases convex recourse lower bounds and monotonically decreases concave
  equivalent recourse upper bounds.
- **Expected recourse brackets (`lemma1_lower_bounds`, `lemma1_upper_bounds`)**: law of total
  expectation and monotonic lower and upper bounds on `expectedRecourse G x v`.
- **Finite-support exactness (`corollary1_tight_bounds`)**: exactness of both lower and upper
  partition bounds on the discrete singleton partition `⊥`.
- **Attacker upper bounds (`corollary2_attacker_monotone_bound`, `corollary2_attacker_tight`)**:
  monotonic upper bounding of `attackerOptimalValue G x` via `attackerPartitionBound G Qtilde Φ x`
  under refinement and exactness on `⊥`, accompanied by a compiling `TriLevelGame` counterexample
  (`exists_concave_refinement_direction_counterexample`) refuting the reversed inequality signs
  printed in `main.tex:281`, `main.tex:308`, and `main.tex:338–340`.
- **Defender-attacker lower bounds (`proposition2_defender_monotone_bound`,
  `proposition2_defender_tight`, `dadRestrictedValue_mono`, `corollary3_tight_lb_da`)**: monotonic
  lower bounding of `dadRestrictedValue G Vbar` under refinement, monotonicity in `Vbar`, exact
  recovery of `dadMinimaxValue G` at `(G.attackerSet, ⊥)`, and counterexample
  `exists_proposition2_full_attacker_tight_counterexample` refuting maximizing over all of
  `G.attackerSet` in Proposition 2 equation `(12)`.

## Main declarations

- `Papers.arxiv_2409_08385.proposition1_convex`,
  `Papers.arxiv_2409_08385.proposition1_concave`.
- `Papers.arxiv_2409_08385.lemma1_lower_bounds`,
  `Papers.arxiv_2409_08385.lemma1_upper_bounds`.
- `Papers.arxiv_2409_08385.corollary1_tight_bounds`.
- `Papers.arxiv_2409_08385.corollary2_attacker_monotone_bound`,
  `Papers.arxiv_2409_08385.corollary2_attacker_tight`,
  `Papers.arxiv_2409_08385.exists_concave_refinement_direction_counterexample`.
- `Papers.arxiv_2409_08385.proposition2_defender_monotone_bound`,
  `Papers.arxiv_2409_08385.proposition2_defender_tight`,
  `Papers.arxiv_2409_08385.dadRestrictedValue_mono`,
  `Papers.arxiv_2409_08385.exists_proposition2_full_attacker_tight_counterexample`,
  `Papers.arxiv_2409_08385.corollary3_tight_lb_da`.

## Source correspondence

- `main.tex` (Section 4, `main.tex:256–378`, `arXiv:2409.08385v1`):
  - Proposition 1 (`main.tex:272–284`): `proposition1_convex`, `proposition1_concave`.
  - Lemma 1 (`main.tex:294–311`, `(3)`–`(5)` at `main.tex:298–309`): `lemma1_lower_bounds`,
    `lemma1_upper_bounds`.
  - Corollary 1 (`main.tex:319–328`, `(6)` at `main.tex:323–326`): `corollary1_tight_bounds`.
  - Corollary 2 (`main.tex:333–349`, `(7)`–`(9)` at `main.tex:337–347`):
    `corollary2_attacker_monotone_bound`, `corollary2_attacker_tight`,
    `exists_concave_refinement_direction_counterexample`.
  - Proposition 2 (`main.tex:355–371`, `(10)`–`(12)` at `main.tex:359–369`):
    `proposition2_defender_monotone_bound`, `proposition2_defender_tight`,
    `dadRestrictedValue_mono`, `exists_proposition2_full_attacker_tight_counterexample`.
  - Corollary 3 (`main.tex:375–378`): `corollary3_tight_lb_da`.

## Formalization Notes

See `README.md#formalization-notes` for:
1. Reversed inequality directions for concave `Qtilde` in Proposition 1 (`main.tex:281`), Lemma 1
   equation `(5)` (`main.tex:308`), and Corollary 2 equations `(7)`–`(8)` (`main.tex:338–340`),
   refuted by `exists_concave_refinement_direction_counterexample` and repaired in
   `proposition1_concave`, `lemma1_upper_bounds`, and `corollary2_attacker_monotone_bound`.
2. Full attacker set `v ∈ V` vs. restricted `v ∈ \bar{V}` in Proposition 2 equation `(12)`
   (`main.tex:368`), refuted by `exists_proposition2_full_attacker_tight_counterexample` and
   repaired in `proposition2_defender_tight`.
-/

public section

namespace Papers.arxiv_2409_08385

open Optimization

section StructuralProperties

variable {Def Att E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-! ### 1. Partitioning tightens Jensen's inequality -/

/-- For finite partitions `Φ ≤ Φ'` of `Ξ ⊆ S` and a function `Q` convex on `S`,
`partitionBound p Q Φ' ≤ partitionBound p Q Φ`. -/
theorem proposition1_convex {S : Set E} {Ξ : Finset E} {p Q : E → ℝ}
    (hQ : ConvexOn ℝ S Q) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p)
    {Φ Φ' : Finpartition Ξ} (href : Φ ≤ Φ') :
    partitionBound p Q Φ' ≤ partitionBound p Q Φ :=
  partitionBound_antitone_of_convexOn hQ hΞS hp href

/-- For finite partitions `Φ ≤ Φ'` of `Ξ ⊆ S` and a function `Qtilde` concave on `S`,
`partitionBound p Qtilde Φ ≤ partitionBound p Qtilde Φ'`. -/
theorem proposition1_concave {S : Set E} {Ξ : Finset E} {p Qtilde : E → ℝ}
    (hQ : ConcaveOn ℝ S Qtilde) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p)
    {Φ Φ' : Finpartition Ξ} (href : Φ ≤ Φ') :
    partitionBound p Qtilde Φ ≤ partitionBound p Qtilde Φ' :=
  partitionBound_mono_of_concaveOn hQ hΞS hp href

/-! ### 2. Monotonic lower and upper bounds on expected recourse -/

/-- For feasible decisions `(x, v)` and partitions `Φ ≤ Φ'` of `G.support`, `expectedRecourse G x v`
decomposes by conditional cell expectations and satisfies
`partitionLowerBound G Φ' x v ≤ partitionLowerBound G Φ x v ≤ expectedRecourse G x v`. -/
theorem lemma1_lower_bounds (G : TriLevelGame Def Att E) {x : Def} {v : Att}
    (hx : x ∈ G.defenderSet) (hv : v ∈ G.attackerSet)
    {Φ Φ' : Finpartition G.support} (href : Φ ≤ Φ') :
    expectedRecourse G x v =
        ∑ Δ ∈ Φ.parts, cellProb (G.prob x v) Δ * cellExpect (G.prob x v) G.recourse Δ ∧
      partitionLowerBound G Φ x v ≤ expectedRecourse G x v ∧
      partitionLowerBound G Φ' x v ≤ partitionLowerBound G Φ x v := by
  have hp := G.isFiniteProbDist x hx v hv
  refine ⟨?_, ?_, ?_⟩
  · exact finiteExpect_eq_sum_cellProb_mul_cellExpect hp G.recourse Φ
  · exact partitionBound_le_finiteExpect G.convexOn_recourse G.support_subset hp Φ
  · exact proposition1_convex G.convexOn_recourse G.support_subset hp href

/-- For feasible decisions `(x, v)`, a concave equivalent recourse function `Qtilde`, and partitions
`Φ ≤ Φ'` of `G.support`,
`expectedRecourse G x v ≤ partitionUpperBound G Qtilde Φ x v ≤ partitionUpperBound G Qtilde Φ' x v`.
-/
theorem lemma1_upper_bounds (G : TriLevelGame Def Att E) {Qtilde : E → ℝ}
    (hQ : IsConcaveEquivalent G Qtilde) {x : Def} {v : Att}
    (hx : x ∈ G.defenderSet) (hv : v ∈ G.attackerSet)
    {Φ Φ' : Finpartition G.support} (href : Φ ≤ Φ') :
    expectedRecourse G x v ≤ partitionUpperBound G Qtilde Φ x v ∧
      partitionUpperBound G Qtilde Φ x v ≤ partitionUpperBound G Qtilde Φ' x v := by
  have hp := G.isFiniteProbDist x hx v hv
  have hcongr : finiteExpect G.support (G.prob x v) Qtilde = expectedRecourse G x v :=
    finiteExpect_congr hQ.2
  refine ⟨?_, ?_⟩
  · rw [← hcongr]
    exact finiteExpect_le_partitionBound_of_concaveOn hQ.1 G.support_subset hp Φ
  · exact proposition1_concave hQ.1 G.support_subset hp href

/-! ### 3. Tightness on the discrete singleton partition -/

/-- On the discrete singleton partition `⊥ : Finpartition G.support`, both the lower and upper
partition bounds equal `expectedRecourse G x v`. -/
theorem corollary1_tight_bounds (G : TriLevelGame Def Att E) {Qtilde : E → ℝ}
    (hQ : IsConcaveEquivalent G Qtilde) (x : Def) (v : Att) :
    partitionLowerBound G ⊥ x v = expectedRecourse G x v ∧
      expectedRecourse G x v = partitionUpperBound G Qtilde ⊥ x v := by
  refine ⟨?_, ?_⟩
  · exact partitionBound_bot_eq_finiteExpect (G.prob x v) G.recourse
  · rw [partitionUpperBound_apply, partitionBound_bot_eq_finiteExpect, expectedRecourse_apply]
    exact (finiteExpect_congr hQ.2).symm

/-! ### 4. Monotonic upper bound on the attacker's optimal objective -/

/-- For fixed `x ∈ G.defenderSet`, a concave equivalent `Qtilde`, nonempty `G.attackerSet`, and
refinement `Φ ≤ Φ'`, `attackerPartitionBound` monotonically upper-bounds `attackerOptimalValue`:
`attackerOptimalValue G x ≤ attackerPartitionBound G Qtilde Φ x` and
`attackerPartitionBound G Qtilde Φ x ≤ attackerPartitionBound G Qtilde Φ' x`. -/
theorem corollary2_attacker_monotone_bound (G : TriLevelGame Def Att E) {Qtilde : E → ℝ}
    (hQ : IsConcaveEquivalent G Qtilde) {x : Def} (hx : x ∈ G.defenderSet)
    (hVne : G.attackerSet.Nonempty) {Φ Φ' : Finpartition G.support} (href : Φ ≤ Φ')
    (hBddPhi : BddAbove ((partitionUpperBound G Qtilde Φ x) '' G.attackerSet))
    (hBddPhi' : BddAbove ((partitionUpperBound G Qtilde Φ' x) '' G.attackerSet)) :
    attackerOptimalValue G x ≤ attackerPartitionBound G Qtilde Φ x ∧
      attackerPartitionBound G Qtilde Φ x ≤ attackerPartitionBound G Qtilde Φ' x := by
  refine ⟨?_, ?_⟩
  · refine sSup_le_sSup_of_forall_le hVne hBddPhi fun v hv ↦ ?_
    exact (lemma1_upper_bounds G hQ hx hv href).1
  · refine sSup_le_sSup_of_forall_le hVne hBddPhi' fun v hv ↦ ?_
    exact (lemma1_upper_bounds G hQ hx hv href).2

/-- On the discrete singleton partition `⊥ : Finpartition G.support`,
`attackerPartitionBound G Qtilde ⊥ x = attackerOptimalValue G x`. -/
theorem corollary2_attacker_tight (G : TriLevelGame Def Att E) {Qtilde : E → ℝ}
    (hQ : IsConcaveEquivalent G Qtilde) (x : Def) :
    attackerPartitionBound G Qtilde ⊥ x = attackerOptimalValue G x := by
  rw [attackerPartitionBound_apply, attackerOptimalValue_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (corollary1_tight_bounds G hQ x v).2⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (corollary1_tight_bounds G hQ x v).2.symm⟩

/-! ### 5. Monotonic lower bound on the defender-attacker minimax game -/

/-- For a nonempty attacker plan subset `Vbar ⊆ G.attackerSet`, nonempty `G.defenderSet`, and
refinement `Φ ≤ Φ'`,
`dadPartitionLowerBound G Vbar Φ' ≤ dadPartitionLowerBound G Vbar Φ ≤ dadRestrictedValue G Vbar`. -/
theorem proposition2_defender_monotone_bound (G : TriLevelGame Def Att E) {Vbar : Set Att}
    (hVsub : Vbar ⊆ G.attackerSet) (hXne : G.defenderSet.Nonempty) (hVne : Vbar.Nonempty)
    {Φ Φ' : Finpartition G.support} (href : Φ ≤ Φ')
    (hBddTrue : ∀ x ∈ G.defenderSet, BddAbove ((expectedRecourse G x) '' Vbar))
    (hBddPhi : ∀ x ∈ G.defenderSet, BddAbove ((partitionLowerBound G Φ x) '' Vbar))
    (hBddInfPhi' :
      BddBelow ((fun x ↦ sSup ((partitionLowerBound G Φ' x) '' Vbar)) '' G.defenderSet))
    (hBddInfPhi :
      BddBelow ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet)) :
    dadPartitionLowerBound G Vbar Φ' ≤ dadPartitionLowerBound G Vbar Φ ∧
      dadPartitionLowerBound G Vbar Φ ≤ dadRestrictedValue G Vbar := by
  refine ⟨?_, ?_⟩
  · refine sInf_sSup_le_sInf_sSup_of_forall_le hXne hVne hBddPhi hBddInfPhi' fun x hx v hv ↦ ?_
    exact (lemma1_lower_bounds G hx (hVsub hv) href).2.2
  · refine sInf_sSup_le_sInf_sSup_of_forall_le hXne hVne hBddTrue hBddInfPhi fun x hx v hv ↦ ?_
    exact (lemma1_lower_bounds G hx (hVsub hv) href).2.1

/-- On the discrete singleton partition `⊥ : Finpartition G.support`,
`dadPartitionLowerBound G Vbar ⊥ = dadRestrictedValue G Vbar`. -/
theorem proposition2_defender_tight (G : TriLevelGame Def Att E) (Vbar : Set Att) :
    dadPartitionLowerBound G Vbar ⊥ = dadRestrictedValue G Vbar := by
  have hfun : ∀ x, partitionLowerBound G ⊥ x = expectedRecourse G x := fun x ↦
    funext fun v ↦ partitionBound_bot_eq_finiteExpect (G.prob x v) G.recourse
  simp only [dadPartitionLowerBound_apply, dadRestrictedValue_apply, hfun]

omit [DecidableEq E] in
/-- Monotonicity of `dadRestrictedValue` in the subset of attacker plans `V₁ ⊆ V₂`. -/
theorem dadRestrictedValue_mono (G : TriLevelGame Def Att E) {V₁ V₂ : Set Att}
    (hXne : G.defenderSet.Nonempty) (hV₁ne : V₁.Nonempty) (hSub : V₁ ⊆ V₂)
    (hBdd₂ : ∀ x ∈ G.defenderSet, BddAbove ((expectedRecourse G x) '' V₂))
    (hBddInf₁ : BddBelow ((fun x ↦ sSup ((expectedRecourse G x) '' V₁)) '' G.defenderSet)) :
    dadRestrictedValue G V₁ ≤ dadRestrictedValue G V₂ := by
  simp only [dadRestrictedValue_apply]
  exact sInf_sSup_mono_inner (X₀ := G.defenderSet) (h := expectedRecourse G)
    hXne hV₁ne hSub hBdd₂ hBddInf₁

/-- Full minimax recovery on `(G.attackerSet, ⊥)`:
`dadRestrictedValue G Vbar = dadPartitionLowerBound G Vbar ⊥` and
`dadPartitionLowerBound G G.attackerSet ⊥ = dadMinimaxValue G`. -/
theorem corollary3_tight_lb_da (G : TriLevelGame Def Att E) (Vbar : Set Att) :
    dadRestrictedValue G Vbar = dadPartitionLowerBound G Vbar ⊥ ∧
      dadPartitionLowerBound G G.attackerSet ⊥ = dadMinimaxValue G :=
  ⟨(proposition2_defender_tight G Vbar).symm, proposition2_defender_tight G G.attackerSet⟩

end StructuralProperties

/-! ### 6. Counterexample to reversed concave-refinement inequalities -/

section ConcaveErrataWitness

/-- Concrete `TriLevelGame` counterexample on `Ξ = {0, 2} ⊆ ℝ` with uniform distribution `p = 1/2`,
convex recourse `Q(t) = 0`, and strictly concave equivalent `Qtilde(t) = 1 - (t - 1)^2` (which
vanishes at `0` and `2`), demonstrating that for strict refinement `Φ = ⊥ < Φ' = indiscrete`:
1. `partitionBound (G.prob () ()) Qtilde Φ = 0 < 1 = partitionBound (G.prob () ()) Qtilde Φ'`,
   refuting `partitionBound Φ' ≤ partitionBound Φ`;
2. `partitionUpperBound G Qtilde Φ () () = 0 < 1 = partitionUpperBound G Qtilde Φ' () ()`,
   refuting `partitionUpperBound Φ' ≤ partitionUpperBound Φ`; and
3. `attackerOptimalValue G () = 0 = attackerPartitionBound G Qtilde Φ () < 1 =
   attackerPartitionBound G Qtilde Φ' ()`, refuting both `attackerOptimalValue ≥
   attackerPartitionBound Φ'` and `attackerPartitionBound Φ ≥ attackerPartitionBound Φ'`. -/
theorem exists_concave_refinement_direction_counterexample :
    ∃ (G : TriLevelGame Unit Unit ℝ) (Qtilde : ℝ → ℝ) (Φ Φ' : Finpartition G.support),
      () ∈ G.defenderSet ∧ () ∈ G.attackerSet ∧
      IsConcaveEquivalent G Qtilde ∧ IsStrictRefinement Φ Φ' ∧
      ¬ (partitionBound (G.prob () ()) Qtilde Φ' ≤ partitionBound (G.prob () ()) Qtilde Φ) ∧
      ¬ (partitionUpperBound G Qtilde Φ' () () ≤ partitionUpperBound G Qtilde Φ () ()) ∧
      ¬ (attackerPartitionBound G Qtilde Φ' () ≤ attackerOptimalValue G ()) ∧
      ¬ (attackerPartitionBound G Qtilde Φ' () ≤ attackerPartitionBound G Qtilde Φ ()) := by
  let Ξ : Finset ℝ := {0, 2}
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  have hp_dist : IsFiniteProbDist Ξ (fun _ ↦ (1 / 2 : ℝ)) := by
    refine ⟨fun _ _ ↦ by positivity, ?_⟩
    rw [Finset.sum_pair h02]
    norm_num
  let G : TriLevelGame Unit Unit ℝ :=
    { defenderSet := Set.univ
      attackerSet := Set.univ
      support := Ξ
      convexDomain := Set.univ
      prob := fun _ _ _ ↦ 1 / 2
      recourse := fun _ ↦ 0
      convex_domain := convex_univ
      support_subset := Set.subset_univ _
      isFiniteProbDist := fun _ _ _ _ ↦ hp_dist
      convexOn_recourse := convexOn_const 0 convex_univ }
  let Qtilde : ℝ → ℝ := fun t ↦ 1 - (t - 1) ^ 2
  have hConc : ConcaveOn ℝ Set.univ Qtilde := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Qtilde, smul_eq_mul]
    have hdiff : (a * x + b * y - 1) ^ 2 =
        (a * (x - 1) + b * (y - 1)) ^ 2 := by
      congr 1
      calc
        a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
        _ = a * (x - 1) + b * (y - 1) := by ring
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * (x - 1) + b * (y - 1)) ^ 2 =
        (1 - (a + b)) * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) + a * b * (x - y) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    linarith [hab]
  have hQeq : IsConcaveEquivalent G Qtilde := by
    refine ⟨hConc, fun ξ hξ ↦ ?_⟩
    simp only [G, Ξ, Finset.mem_insert, Finset.mem_singleton] at hξ
    rcases hξ with rfl | rfl <;> norm_num [Qtilde, G]
  have hne : G.support ≠ ⊥ := by simp [G, Ξ]
  let Φ : Finpartition G.support := ⊥
  let Φ' : Finpartition G.support := Finpartition.indiscrete hne
  have hstrict : IsStrictRefinement Φ Φ' := by
    refine ⟨bot_le, {0}, ?_, G.support, ?_, ?_⟩
    · simp [Φ, G, Ξ]
    · simp [Φ']
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by simp [G, Ξ], fun heq ↦ ?_⟩
      have h2 : (2 : ℝ) ∈ ({0} : Finset ℝ) := heq ▸ by simp [G, Ξ]
      norm_num at h2
  have hexp0 : expectedRecourse G () () = 0 := by
    simp [expectedRecourse_apply, finiteExpect_apply, G]
  have hub_bot : partitionUpperBound G Qtilde Φ () () = 0 :=
    (corollary1_tight_bounds G hQeq () ()).2.symm.trans hexp0
  have hmean1 : cellMean (G.prob () ()) G.support = 1 := by
    change cellMean (fun _ : ℝ ↦ (1 / 2 : ℝ)) Ξ = 1
    rw [cellMean_apply, cellProb_apply, Finset.sum_pair h02, Finset.sum_pair h02]
    norm_num
  have hub_ind : partitionUpperBound G Qtilde Φ' () () = 1 := by
    rw [partitionUpperBound_apply, partitionBound_indiscrete_eq hp_dist hne, hmean1]
    norm_num [Qtilde]
  have hatt0 : attackerOptimalValue G () = 0 := by
    have himg : (expectedRecourse G () '' G.attackerSet) = {0} := by
      ext r
      constructor
      · rintro ⟨⟨⟩, _, rfl⟩
        exact Set.mem_singleton_iff.mpr hexp0
      · intro hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨(), Set.mem_univ (), hexp0⟩
    rw [attackerOptimalValue_apply, himg, csSup_singleton]
  have hatt_bot : attackerPartitionBound G Qtilde Φ () = 0 := by
    rw [corollary2_attacker_tight G hQeq (), hatt0]
  have hatt_ind : attackerPartitionBound G Qtilde Φ' () = 1 := by
    have himg : (partitionUpperBound G Qtilde Φ' () '' G.attackerSet) = {1} := by
      ext r
      constructor
      · rintro ⟨⟨⟩, _, rfl⟩
        exact Set.mem_singleton_iff.mpr hub_ind
      · intro hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨(), Set.mem_univ (), hub_ind⟩
    rw [attackerPartitionBound_apply, himg, csSup_singleton]
  refine ⟨G, Qtilde, Φ, Φ', Set.mem_univ (), Set.mem_univ (), hQeq, hstrict, ?_, ?_, ?_, ?_⟩
  · rw [← partitionUpperBound_apply, ← partitionUpperBound_apply, hub_ind, hub_bot]
    norm_num
  · rw [hub_ind, hub_bot]
    norm_num
  · rw [hatt_ind, hatt0]
    norm_num
  · rw [hatt_ind, hatt_bot]
    norm_num

/-- Concrete `TriLevelGame` counterexample showing that for a strict subset `Vbar ⊂ G.attackerSet`,
maximizing over all of `G.attackerSet` on the discrete partition `⊥` need not equal
`dadRestrictedValue G Vbar`: on `Ξ = {0, 1}` with convex recourse `Q(ξ) = 2 * ξ`, defender set
`{()}`, attacker set `{false, true}`, and `Vbar = {false}`, if `prob () v` puts mass `1` at `0` for
`v = false` and at `1` for `v = true`, then `dadRestrictedValue G Vbar = 0` whereas
`dadPartitionLowerBound G G.attackerSet ⊥ = 2`, while
`dadPartitionLowerBound G Vbar ⊥ = dadRestrictedValue G Vbar`. -/
theorem exists_proposition2_full_attacker_tight_counterexample :
    ∃ (G : TriLevelGame Unit Bool ℝ) (Vbar : Set Bool),
      Vbar ⊆ G.attackerSet ∧ Vbar.Nonempty ∧ G.defenderSet.Nonempty ∧
      dadRestrictedValue G Vbar = 0 ∧
      dadPartitionLowerBound G G.attackerSet ⊥ = 2 ∧
      dadPartitionLowerBound G Vbar ⊥ = dadRestrictedValue G Vbar ∧
      dadRestrictedValue G Vbar ≠ dadPartitionLowerBound G G.attackerSet ⊥ := by
  let Ξ : Finset ℝ := {0, 1}
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  let p : Unit → Bool → ℝ → ℝ := fun _ v ξ ↦
    if (if v then (1 : ℝ) else 0) = ξ then 1 else 0
  have hp_dist : ∀ x ∈ (Set.univ : Set Unit), ∀ v ∈ (Set.univ : Set Bool),
      IsFiniteProbDist Ξ (p x v) := by
    intro _ _ v _
    refine ⟨fun ξ _ ↦ by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_pair h01]
    cases v <;> simp [p, h01, h01.symm]
  let G : TriLevelGame Unit Bool ℝ :=
    { defenderSet := Set.univ
      attackerSet := Set.univ
      support := Ξ
      convexDomain := Set.univ
      prob := p
      recourse := fun ξ ↦ 2 * ξ
      convex_domain := convex_univ
      support_subset := Set.subset_univ _
      isFiniteProbDist := hp_dist
      convexOn_recourse := by
        refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b _ _ _ ↦ ?_⟩
        simp only [smul_eq_mul]
        linarith }
  let Vbar : Set Bool := {false}
  have hexpF : expectedRecourse G () false = 0 := by
    rw [expectedRecourse_apply, finiteExpect_apply]
    change ∑ ξ ∈ Ξ, p () false ξ * (2 * ξ) = 0
    rw [Finset.sum_pair h01]
    simp [p, h01]
  have hexpT : expectedRecourse G () true = 2 := by
    rw [expectedRecourse_apply, finiteExpect_apply]
    change ∑ ξ ∈ Ξ, p () true ξ * (2 * ξ) = 2
    rw [Finset.sum_pair h01]
    simp [p, h01.symm]
  have hVbar_val : dadRestrictedValue G Vbar = 0 := by
    have himgV : (expectedRecourse G () '' Vbar) = {0} := by
      ext r
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [Set.mem_singleton_iff] at hv ⊢
        rw [hv, hexpF]
      · intro hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨false, rfl, hexpF⟩
    have himgX : ((fun x ↦ sSup (expectedRecourse G x '' Vbar)) '' G.defenderSet) = {0} := by
      ext r
      constructor
      · rintro ⟨⟨⟩, _, rfl⟩
        dsimp only
        rw [himgV, csSup_singleton, Set.mem_singleton_iff]
      · intro hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨(), Set.mem_univ (), by dsimp only; rw [himgV, csSup_singleton]⟩
    rw [dadRestrictedValue_apply, himgX, csInf_singleton]
  have hFull_val : dadPartitionLowerBound G G.attackerSet ⊥ = 2 := by
    rw [proposition2_defender_tight]
    have himgV : (expectedRecourse G () '' G.attackerSet) = {0, 2} := by
      ext r
      constructor
      · rintro ⟨v, _, rfl⟩
        cases v
        · exact Or.inl hexpF
        · exact Or.inr hexpT
      · intro hr
        rcases hr with rfl | rfl
        · exact ⟨false, Set.mem_univ _, hexpF⟩
        · exact ⟨true, Set.mem_univ _, hexpT⟩
    have hsup : sSup (expectedRecourse G () '' G.attackerSet) = 2 := by
      rw [himgV]
      refine le_antisymm (csSup_le ⟨0, by simp⟩ ?_) (le_csSup (by
        refine ⟨2, ?_⟩
        rintro x (rfl | rfl) <;> norm_num) (by simp))
      rintro x (rfl | rfl) <;> norm_num
    have himgX : ((fun x ↦ sSup (expectedRecourse G x '' G.attackerSet)) '' G.defenderSet) =
        {2} := by
      ext r
      constructor
      · rintro ⟨⟨⟩, _, rfl⟩
        exact Set.mem_singleton_iff.mpr hsup
      · intro hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨(), Set.mem_univ (), hsup⟩
    rw [dadRestrictedValue_apply, himgX, csInf_singleton]
  have hEqVbar : dadPartitionLowerBound G Vbar ⊥ = dadRestrictedValue G Vbar :=
    proposition2_defender_tight G Vbar
  refine ⟨G, Vbar, Set.subset_univ _, ⟨false, rfl⟩, ⟨(), Set.mem_univ ()⟩, hVbar_val,
    hFull_val, hEqVbar, ?_⟩
  rw [hVbar_val, hFull_val]
  norm_num

end ConcaveErrataWitness

end Papers.arxiv_2409_08385
