module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kurt Mehlhorn, Nidhi
   Rathi, "Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity",
   arXiv:2407.04474, https://arxiv.org/abs/2407.04474. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2407_04474.Algorithm
public import Papers.arxiv_2407_04474.Complexity
public import Papers.arxiv_2407_04474.Defs
public import Papers.arxiv_2407_04474.Invariants
public import Papers.arxiv_2407_04474.PoSD
public import Papers.arxiv_2407_04474.Progress

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Witnesses and Formalization-Notes Counterexamples

This module provides:

1. **Joint non-vacuity witnesses on intended-domain OSM instances**:
   * `introExampleInstance`: the 2-agent house-allocation example from Section 1
     (`main.tex:203`), with agent weights `[[9, 1], [10, 8]]`, verifying `SW((0, 1)) = 17`,
     `SW((1, 0)) = 11`, welfare optimality of `(0, 1)`, and `IsDistinctWeights`.
   * `tiedExampleInstance`: a non-degenerate 3-agent OSM instance with tied weights
     (`¬ IsDistinctWeights`), witnessing joint satisfiability of `OSMInstance`, `ProxyInvariant`,
     `AlgInvariant`, and Theorem 4.2 outside the distinct-weights regime.

2. **Compiling counterexamples documenting source discrepancies (`## Formalization Notes`)**:
   * `thm_matching_proxy_literal_counterexample`: disproves the literal fixed-`(G', E*)`
     existential conclusion of Theorem 4.3 (`thm:matching-proxy`, `main.tex:299-311`).
   * `lem_progress_l1_counterexample`: disproves strict decrease of the `ℓ₁` rank sum
     `∑ j, |r'_i(j) - r_i(j)|` under a Case `(C4)` swap (`lem:progress`, `main.tex:519, 540`),
     while verifying strict decrease of `rankInversions` and `rankL2DistSq`.
   * `lem_progress_sw_counterexample`: disproves monotonic non-decrease of `SW(π; G)` across
     consecutive while-loop iterations (`lem:progress`, `main.tex:524`).
   * `mwpo_perturbation_counterexample`: shows that the `ε = min_i ε_i` perturbation formula in
     the `MWPO` implementation remark (`main.tex:588`) can change the maximum-weight matching.
-/

public section

namespace Papers.arxiv_2407_04474

open Cslib.GameTheory.RandomAssignment

/-! ### Helper evaluation lemmas for small `n` serial dictatorships -/

private lemma sd_first {n : ℕ} (hn : 0 < n) (p : Profile n) (σ : Equiv.Perm (Fin n)) :
    serialDictatorship p σ (σ ⟨0, hn⟩) = p (σ ⟨0, hn⟩) ⟨0, hn⟩ := by
  by_contra hne
  have hlt : (p (σ ⟨0, hn⟩)).symm (p (σ ⟨0, hn⟩) ⟨0, hn⟩) <
      (p (σ ⟨0, hn⟩)).symm (serialDictatorship p σ (σ ⟨0, hn⟩)) := by
    rw [Equiv.symm_apply_apply]
    refine Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 => hne ?_)
    have heq : (p (σ ⟨0, hn⟩)).symm (serialDictatorship p σ (σ ⟨0, hn⟩)) = ⟨0, hn⟩ := Fin.ext h0
    have := congrArg (p (σ ⟨0, hn⟩)) heq
    simpa using this
  obtain ⟨j, hjlt, _⟩ := serialDictatorship_taken_before p σ hlt
  rw [Equiv.symm_apply_apply] at hjlt
  exact Nat.not_lt_zero _ (Fin.lt_def.mp hjlt)

private lemma sd_second {n : ℕ} (hn : 1 < n) (p : Profile n) (σ : Equiv.Perm (Fin n))
    {x : Fin n} (hx : x ≠ serialDictatorship p σ (σ ⟨0, by omega⟩))
    (hmin : ∀ o : Fin n, o ≠ serialDictatorship p σ (σ ⟨0, by omega⟩) →
      (p (σ ⟨1, hn⟩)).symm x ≤ (p (σ ⟨1, hn⟩)).symm o) :
    serialDictatorship p σ (σ ⟨1, hn⟩) = x := by
  have hne0 : serialDictatorship p σ (σ ⟨1, hn⟩) ≠ serialDictatorship p σ (σ ⟨0, by omega⟩) := by
    intro h
    have h10 : (⟨1, hn⟩ : Fin n) = ⟨0, by omega⟩ :=
      σ.injective ((serialDictatorship p σ).injective h)
    have : (1 : ℕ) = 0 := congrArg Fin.val h10
    omega
  by_contra hnex
  have hlt : (p (σ ⟨1, hn⟩)).symm x < (p (σ ⟨1, hn⟩)).symm (serialDictatorship p σ (σ ⟨1, hn⟩)) :=
    lt_of_le_of_ne (hmin _ hne0) fun h => hnex ((p (σ ⟨1, hn⟩)).symm.injective h).symm
  obtain ⟨j, hjlt, hjo⟩ := serialDictatorship_taken_before p σ hlt
  rw [Equiv.symm_apply_apply] at hjlt
  have hj0 : σ.symm j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hjlt))
  have hjeq : j = σ ⟨0, by omega⟩ := by rw [← hj0, Equiv.apply_symm_apply]
  exact hx (hjeq ▸ hjo).symm

private lemma sd_third_fin3 (p : Profile 3) (σ : Equiv.Perm (Fin 3)) {x : Fin 3}
    (h0 : x ≠ serialDictatorship p σ (σ 0)) (h1 : x ≠ serialDictatorship p σ (σ 1)) :
    serialDictatorship p σ (σ 2) = x := by
  have hne01 : serialDictatorship p σ (σ 0) ≠ serialDictatorship p σ (σ 1) := by
    intro h
    exact absurd (σ.injective ((serialDictatorship p σ).injective h)) (by decide)
  have hne0 : serialDictatorship p σ (σ 2) ≠ serialDictatorship p σ (σ 0) := by
    intro h
    exact absurd (σ.injective ((serialDictatorship p σ).injective h)) (by decide)
  have hne1 : serialDictatorship p σ (σ 2) ≠ serialDictatorship p σ (σ 1) := by
    intro h
    exact absurd (σ.injective ((serialDictatorship p σ).injective h)) (by decide)
  generalize serialDictatorship p σ (σ 0) = y0 at h0 hne01 hne0
  generalize serialDictatorship p σ (σ 1) = y1 at h1 hne01 hne1
  generalize serialDictatorship p σ (σ 2) = y2 at hne0 hne1 ⊢
  fin_cases y0 <;> fin_cases y1 <;> fin_cases y2 <;> fin_cases x <;> simp_all

/-! ### Section 1 example (`main.tex:203`) and joint non-vacuity witnesses -/

/-- The 2-agent example from Section 1 (`main.tex:203`): agent 0 values `(a, b)` at `(9, 1)` and
agent 1 values `(a, b)` at `(10, 8)`. -/
def introExampleInstance : OSMInstance 2 where
  weight := ![![9, 1], ![10, 8]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  profile _ := Equiv.refl (Fin 2)
  rank_consistent i j₁ j₂ hgt := by
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | decide | (exfalso; norm_num at hgt)

/-- The Section 1 example has pairwise distinct incident weights for every agent. -/
lemma introExample_distinctWeights : IsDistinctWeights introExampleInstance.weight := by
  intro i j₁ j₂ heq
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
    first | rfl | (exfalso; norm_num [introExampleInstance] at heq)

/-- Verification of the Section 1 example (`main.tex:203`): sequence `(0, 1)` yields social welfare
`17` (welfare-optimal), whereas `(1, 0)` yields sub-optimal social welfare `11`. -/
theorem introExample_socialWelfare :
    socialWelfare introExampleInstance (Equiv.refl (Fin 2)) = 17 ∧
      socialWelfare introExampleInstance (Equiv.swap 0 1) = 11 ∧
      IsWelfareOptimal introExampleInstance (Equiv.refl (Fin 2)) ∧
      ¬ IsWelfareOptimal introExampleInstance (Equiv.swap 0 1) := by
  have hsd_id0 : serialDictatorship introExampleInstance.profile (Equiv.refl (Fin 2)) 0 = 0 := by
    simpa [introExampleInstance] using
      sd_first (by omega : 0 < 2) introExampleInstance.profile (Equiv.refl (Fin 2))
  have hsd_id1 : serialDictatorship introExampleInstance.profile (Equiv.refl (Fin 2)) 1 = 1 := by
    have h := sd_second (by omega : 1 < 2) introExampleInstance.profile (Equiv.refl (Fin 2))
      (x := 1) (by rw [show (Equiv.refl (Fin 2)) ⟨0, by omega⟩ = 0 from rfl, hsd_id0]; decide)
      (fun o ho => by
        rw [show (Equiv.refl (Fin 2)) ⟨0, by omega⟩ = 0 from rfl, hsd_id0] at ho
        fin_cases o
        · exact (ho rfl).elim
        · exact le_rfl)
    simpa using h
  have hsw_id : socialWelfare introExampleInstance (Equiv.refl (Fin 2)) = 17 := by
    rw [socialWelfare_fin_two, hsd_id0, hsd_id1]
    norm_num [introExampleInstance]
  have hsd_sw1 : serialDictatorship introExampleInstance.profile (Equiv.swap 0 1) 1 = 0 := by
    have h := sd_first (by omega : 0 < 2) introExampleInstance.profile (Equiv.swap 0 1)
    have h0 : (Equiv.swap (0 : Fin 2) 1) ⟨0, by omega⟩ = 1 := by decide
    change serialDictatorship introExampleInstance.profile (Equiv.swap 0 1)
        ((Equiv.swap (0 : Fin 2) 1) ⟨0, by omega⟩) = _ at h
    rw [h0] at h
    simpa [introExampleInstance] using h
  have hsd_sw0 : serialDictatorship introExampleInstance.profile (Equiv.swap 0 1) 0 = 1 := by
    have h := sd_second (by omega : 1 < 2) introExampleInstance.profile (Equiv.swap 0 1)
      (x := 1) (by
        have h0 : (Equiv.swap (0 : Fin 2) 1) ⟨0, by omega⟩ = 1 := by decide
        rw [h0, hsd_sw1]; decide)
      (fun o ho => by
        have h0 : (Equiv.swap (0 : Fin 2) 1) ⟨0, by omega⟩ = 1 := by decide
        rw [h0, hsd_sw1] at ho
        fin_cases o
        · exact (ho rfl).elim
        · exact le_rfl)
    have h1 : (Equiv.swap (0 : Fin 2) 1) ⟨1, by omega⟩ = 0 := by decide
    rw [h1] at h
    exact h
  have hsw_swap : socialWelfare introExampleInstance (Equiv.swap 0 1) = 11 := by
    rw [socialWelfare_fin_two, hsd_sw0, hsd_sw1]
    norm_num [introExampleInstance]
  have hopt_id : IsWelfareOptimal introExampleInstance (Equiv.refl (Fin 2)) := by
    intro σ
    have hcases : σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap 0 1 := by
      by_cases h0 : σ 0 = 0
      · left
        have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        rw [h0] at hne
        have h1 : σ 1 = 1 := by
          generalize σ 1 = y at hne ⊢
          fin_cases y <;> simp_all
        exact Equiv.ext fun i => by fin_cases i <;> simp [h0, h1]
      · right
        have hσ0 : σ 0 = 1 := by
          generalize σ 0 = y at h0 ⊢
          fin_cases y <;> simp_all
        have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        rw [hσ0] at hne
        have hσ1 : σ 1 = 0 := by
          generalize σ 1 = y at hne ⊢
          fin_cases y <;> simp_all
        exact Equiv.ext fun i => by fin_cases i <;> simp [hσ0, hσ1]
    rcases hcases with rfl | rfl <;> linarith
  refine ⟨hsw_id, hsw_swap, hopt_id, fun h => ?_⟩
  have := h (Equiv.refl (Fin 2))
  linarith

/-- A non-degenerate 3-agent OSM instance with tied edge weights (`w(0, 1) = w(0, 2) = 0`),
used both as a non-distinct-weights non-vacuity witness and for the `SW(π; G)` non-monotonicity
counterexample (`main.tex:524`). -/
def tiedExampleInstance : OSMInstance 3 where
  weight := ![![10, 0, 0], ![10, 8, 0], ![10, 9, 0]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  profile _ := Equiv.refl (Fin 3)
  rank_consistent i j₁ j₂ hgt := by
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | decide | (exfalso; norm_num at hgt)

/-- The 3-agent witness `tiedExampleInstance` has tied incident weights (`w(0, 1) = w(0, 2) = 0`).
-/
lemma tiedExample_not_distinctWeights : ¬ IsDistinctWeights tiedExampleInstance.weight := by
  intro hdist
  have h12 : (1 : Fin 3) = 2 := hdist 0 1 2 (by norm_num [tiedExampleInstance])
  exact absurd h12 (by decide)

/-! ### Formalization-Notes counterexamples -/

/-- **Counterexample to literal Theorem 4.3** (`thm:matching-proxy`, `main.tex:299-311`):
for fixed `G, G', E*` satisfying all hypotheses of Theorem 4.3 (including `HasPerfectMatchingIn E*`
and `ProxyInvariant G px`), no maximum-weight PO matching `M'` in `G'` satisfies
`w'(M') = w'(M*)` (here `w'(M*) = 2` while every max-weight matching `M'` in `G'` has
`w'(M') = 200`). -/
theorem thm_matching_proxy_literal_counterexample :
    ∃ (G : OSMInstance 2) (px : ProxyState 2) (Mstar : Equiv.Perm (Fin 2)),
      ProxyInvariant G px ∧
      IsMaxWeightMatchingIn px.weight' px.knownEdges Mstar ∧
      ∀ M' : Equiv.Perm (Fin 2), IsMaxWeightMatching px.weight' M' →
        matchingWeight px.weight' M' ≠ matchingWeight px.weight' Mstar := by
  let G : OSMInstance 2 :=
    { weight := ![![1, 10], ![10, 1]]
      weight_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
      profile := ![Equiv.swap 0 1, Equiv.refl (Fin 2)]
      rank_consistent := fun i j₁ j₂ hgt => by
        fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
          first | decide | (exfalso; norm_num at hgt) }
  let px : ProxyState 2 :=
    { weight' := ![![1, 100], ![100, 1]]
      profile' := ![Equiv.swap 0 1, Equiv.refl (Fin 2)]
      knownEdges := {(0, 0), (1, 1)} }
  refine ⟨G, px, Equiv.refl (Fin 2), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [px, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> norm_num [G, px]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [G, px]
    · intro i j₁ j₂ hgt
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        first | decide | (exfalso; norm_num [px] at hgt)
  · refine ⟨fun i => by fin_cases i <;> simp [px], fun M hM => ?_⟩
    have h0 : M 0 = 0 := by
      have hm := hM 0
      simp only [px, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (by decide)
    have h1 : M 1 = 1 := by
      have hm := hM 1
      simp only [px, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (by decide)
      · exact h
    rw [matchingWeight_fin_two, matchingWeight_fin_two, h0, h1]
    norm_num [px]
  · intro M' hM'
    have hge : matchingWeight px.weight' (Equiv.swap 0 1) ≤ matchingWeight px.weight' M' :=
      hM' (Equiv.swap 0 1)
    have hsw : matchingWeight px.weight' (Equiv.swap 0 1) = 200 := by
      rw [matchingWeight_fin_two]
      norm_num [px]
    have hstar : matchingWeight px.weight' (Equiv.refl (Fin 2)) = 2 := by
      rw [matchingWeight_fin_two]
      norm_num [px]
    linarith

/-- **Counterexample to literal `ℓ₁` rank-sum decrease in Lemma 4.8** (`lem:progress`,
`main.tex:519, 540`): swapping an inverted pair `(m, t) = (0, 1)` with `r'_0(0) < r'_0(1)` and
`r_0(1) < r_0(0)` leaves `rankL1Dist = ∑ j, |r'_0(j) - r_0(j)|` unchanged (both `= 4`), while
strictly decreasing both `rankInversions` and `rankL2DistSq`. -/
theorem lem_progress_l1_counterexample :
    ∃ (p' p : Profile 3) (a m t : Fin 3),
      (p' a).symm m < (p' a).symm t ∧
      (p a).symm t < (p a).symm m ∧
      rankL1Dist (swapProfileItems p' a t m) p a = rankL1Dist p' p a ∧
      rankInversions (swapProfileItems p' a t m) p a < rankInversions p' p a ∧
      rankL2DistSq (swapProfileItems p' a t m) p a < rankL2DistSq p' p a := by
  let p' : Profile 3 := fun _ => Equiv.refl (Fin 3)
  let p : Profile 3 := fun _ => Equiv.swap 0 2
  have hp' : (p' 0).symm 0 < (p' 0).symm 1 := by decide
  have hp : (p 0).symm 1 < (p 0).symm 0 := by decide
  refine ⟨p', p, 0, 0, 1, hp', hp, ?_, rankInversions_swap_lt p' p hp' hp,
    rankL2DistSq_swap_lt p' p hp' hp⟩
  have hbefore : rankL1Dist p' p 0 = 4 := by
    rw [rankL1Dist_fin_three]
    have h0 : (p 0).symm 0 = 2 := by decide
    have h1 : (p 0).symm 1 = 1 := by decide
    have h2 : (p 0).symm 2 = 0 := by decide
    simp [p', h0, h1, h2]
  have hafter : rankL1Dist (swapProfileItems p' 0 1 0) p 0 = 4 := by
    rw [rankL1Dist_fin_three]
    have h0 : (p 0).symm 0 = 2 := by decide
    have h1 : (p 0).symm 1 = 1 := by decide
    have h2 : (p 0).symm 2 = 0 := by decide
    have hs0 : (swapProfileItems p' 0 1 0 0).symm 0 = 1 := by
      rw [swapProfileItems_symm_apply]; decide
    have hs1 : (swapProfileItems p' 0 1 0 0).symm 1 = 0 := by
      rw [swapProfileItems_symm_apply]; decide
    have hs2 : (swapProfileItems p' 0 1 0 0).symm 2 = 2 := by
      rw [swapProfileItems_symm_apply]; decide
    simp [h0, h1, h2, hs0, hs1, hs2]
  rw [hbefore, hafter]

/-- **Counterexample to `SW(π; G)` monotonicity in Lemma 4.8** (`lem:progress`, `main.tex:524`):
on `tiedExampleInstance` (`n = 3`), after Phase 2 (`px₁`) the valid maximum-weight PO pair
`(M'₁, π₁) = (swap 1 2, swap 1 2)` achieves `SW(π₁; G) = 19`. After the Case `(C2)` update
learning `(2, 1)` with `w(2, 1) = 9` (`px₂`), EVERY maximum-weight matching `M'₂` in `px₂` and
EVERY action sequence `π₂` inducing `M'₂` in `px₂` satisfies `SW(π₂; G) ≤ 18 < 19 = SW(π₁; G)`. -/
theorem lem_progress_sw_counterexample :
    ∃ (px₁ px₂ : ProxyState 3) (M'₁ π₁ : Equiv.Perm (Fin 3)),
      ProxyInvariant tiedExampleInstance px₁ ∧
      ProxyInvariant tiedExampleInstance px₂ ∧
      IsMaxWeightMatching px₁.weight' M'₁ ∧
      IsParetoEfficientPerm px₁.profile' M'₁ ∧
      serialDictatorship px₁.profile' π₁ = M'₁ ∧
      px₂.knownEdges = insert (2, 1) px₁.knownEdges ∧
      px₂.weight' = updateEdgeWeight px₁.weight' 2 1 (tiedExampleInstance.weight 2 1) ∧
      px₂.profile' = reinsertProfileTop px₁.profile' px₁.weight' 2 1
        (tiedExampleInstance.weight 2 1) ∧
      socialWelfare tiedExampleInstance π₁ = 19 ∧
      ∀ (M'₂ π₂ : Equiv.Perm (Fin 3)),
        IsMaxWeightMatching px₂.weight' M'₂ →
        serialDictatorship px₂.profile' π₂ = M'₂ →
        socialWelfare tiedExampleInstance π₂ < socialWelfare tiedExampleInstance π₁ := by
  let px₁ : ProxyState 3 :=
    { weight' := ![![10, 10, 10], ![10, 8, 10], ![10, 10, 0]]
      profile' := ![Equiv.refl (Fin 3), Equiv.swap 1 2, Equiv.refl (Fin 3)]
      knownEdges := {(0, 0), (1, 0), (2, 0), (1, 1), (2, 2)} }
  let px₂ : ProxyState 3 :=
    { weight' := updateEdgeWeight px₁.weight' 2 1 (tiedExampleInstance.weight 2 1)
      profile' := reinsertProfileTop px₁.profile' px₁.weight' 2 1
        (tiedExampleInstance.weight 2 1)
      knownEdges := insert (2, 1) px₁.knownEdges }
  let π₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hπ₁_0 : π₁ 0 = 0 := by decide
  have hπ₁_1 : π₁ 1 = 2 := by decide
  have hπ₁_2 : π₁ 2 = 1 := by decide
  have hrc₁ : RankConsistent px₁.weight' px₁.profile' := by
    intro i j₁ j₂ hgt
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | decide | (exfalso; norm_num [px₁] at hgt)
  have hinv₁ : ProxyInvariant tiedExampleInstance px₁ := by
    refine ⟨?_, ?_, hrc₁⟩
    · intro e he
      simp only [px₁, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num [tiedExampleInstance, px₁]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [tiedExampleInstance, px₁]
  have hkbu₁ : KnownBeforeUnknown px₁.weight' px₁.profile' px₁.knownEdges := by
    intro i j₁ j₂ heq h1 h2
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first
        | decide
        | (exfalso; exact h2 (by decide))
        | (exfalso; exact absurd h1 (by decide))
        | (exfalso; norm_num [px₁] at heq)
  have hpres₂ := reinsertProfileTop_preserves hrc₁ hkbu₁ 2 1 (tiedExampleInstance.weight 2 1)
  have hinv₂ : ProxyInvariant tiedExampleInstance px₂ := by
    refine ⟨?_, ?_, hpres₂.1⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · change updateEdgeWeight px₁.weight' 2 1 (tiedExampleInstance.weight 2 1) 2 1 =
          tiedExampleInstance.weight 2 1
        exact updateEdgeWeight_self _ _ _ _
      · have hne : e ≠ (2, 1) := by
          intro h; rw [h] at he'; simp [px₁] at he'
        have hor : e.1 ≠ 2 ∨ e.2 ≠ 1 := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        change updateEdgeWeight px₁.weight' 2 1 _ e.1 e.2 = _
        rw [updateEdgeWeight_of_ne _ _ _ _ hor]
        exact hinv₁.eq_on_known e he'
    · intro i j
      change tiedExampleInstance.weight i j ≤ updateEdgeWeight px₁.weight' 2 1 _ i j
      by_cases hij : i = 2 ∧ j = 1
      · rw [hij.1, hij.2, updateEdgeWeight_self]
      · have hor : i ≠ 2 ∨ j ≠ 1 := by tauto
        rw [updateEdgeWeight_of_ne _ _ _ _ hor]
        exact hinv₁.overestimate i j
  have hsd_π₁_px₁ : serialDictatorship px₁.profile' π₁ = π₁ := by
    have h0 : serialDictatorship px₁.profile' π₁ 0 = 0 := by
      have h := sd_first (by omega : 0 < 3) px₁.profile' π₁
      change serialDictatorship px₁.profile' π₁ (π₁ 0) = px₁.profile' (π₁ 0) 0 at h
      rw [hπ₁_0] at h
      simpa [px₁] using h
    have h2 : serialDictatorship px₁.profile' π₁ 2 = 1 := by
      have h := sd_second (by omega : 1 < 3) px₁.profile' π₁ (x := 1)
        (by
          change (1 : Fin 3) ≠ serialDictatorship px₁.profile' π₁ (π₁ 0)
          rw [hπ₁_0, h0]; decide)
        (fun o ho => by
          change o ≠ serialDictatorship px₁.profile' π₁ (π₁ 0) at ho
          change (px₁.profile' (π₁ 1)).symm 1 ≤ (px₁.profile' (π₁ 1)).symm o
          rw [hπ₁_0, h0] at ho
          rw [hπ₁_1]
          fin_cases o
          · exact (ho rfl).elim
          · exact le_rfl
          · decide)
      change serialDictatorship px₁.profile' π₁ (π₁ 1) = 1 at h
      rw [hπ₁_1] at h
      exact h
    have h1 : serialDictatorship px₁.profile' π₁ 1 = 2 := by
      have h := sd_third_fin3 px₁.profile' π₁ (x := 2)
        (by rw [hπ₁_0, h0]; decide)
        (by rw [hπ₁_1, h2]; decide)
      rw [hπ₁_2] at h
      exact h
    exact Equiv.ext fun i => by fin_cases i <;> simp [h0, h1, h2, hπ₁_0, hπ₁_1, hπ₁_2]
  have hmax₁ : IsMaxWeightMatching px₁.weight' π₁ := by
    intro M
    have hw_π₁ : matchingWeight px₁.weight' π₁ = 30 := by
      rw [matchingWeight_fin_three, hπ₁_0, hπ₁_1, hπ₁_2]
      norm_num [px₁]
    rw [hw_π₁]
    have hle : ∀ i : Fin 3, px₁.weight' i (M i) ≤ 10 := by
      intro i
      generalize M i = j
      fin_cases i <;> fin_cases j <;> norm_num [px₁]
    have hmul := matchingWeight_le_mul_of_le hle
    norm_num at hmul
    exact hmul
  have hpo₁ : IsParetoEfficientPerm px₁.profile' π₁ := by
    rw [← hsd_π₁_px₁]
    exact serialDictatorship_isParetoEfficient px₁.profile' π₁
  have hsw₁ : socialWelfare tiedExampleInstance π₁ = 19 := by
    have h0 : serialDictatorship tiedExampleInstance.profile π₁ 0 = 0 := by
      have h := sd_first (by omega : 0 < 3) tiedExampleInstance.profile π₁
      change serialDictatorship tiedExampleInstance.profile π₁ (π₁ 0) =
        tiedExampleInstance.profile (π₁ 0) 0 at h
      rw [hπ₁_0] at h
      simpa [tiedExampleInstance] using h
    have h2 : serialDictatorship tiedExampleInstance.profile π₁ 2 = 1 := by
      have h := sd_second (by omega : 1 < 3) tiedExampleInstance.profile π₁ (x := 1)
        (by
          change (1 : Fin 3) ≠ serialDictatorship tiedExampleInstance.profile π₁ (π₁ 0)
          rw [hπ₁_0, h0]; decide)
        (fun o ho => by
          change o ≠ serialDictatorship tiedExampleInstance.profile π₁ (π₁ 0) at ho
          change (tiedExampleInstance.profile (π₁ 1)).symm 1 ≤
            (tiedExampleInstance.profile (π₁ 1)).symm o
          rw [hπ₁_0, h0] at ho
          rw [hπ₁_1]
          fin_cases o
          · exact (ho rfl).elim
          · exact le_rfl
          · decide)
      change serialDictatorship tiedExampleInstance.profile π₁ (π₁ 1) = 1 at h
      rw [hπ₁_1] at h
      exact h
    have h1 : serialDictatorship tiedExampleInstance.profile π₁ 1 = 2 := by
      have h := sd_third_fin3 tiedExampleInstance.profile π₁ (x := 2)
        (by rw [hπ₁_0, h0]; decide)
        (by rw [hπ₁_1, h2]; decide)
      rw [hπ₁_2] at h
      exact h
    rw [socialWelfare_fin_three, h0, h1, h2]
    norm_num [tiedExampleInstance]
  refine ⟨px₁, px₂, π₁, π₁, hinv₁, hinv₂, hmax₁, hpo₁, hsd_π₁_px₁, rfl, rfl, rfl, hsw₁, ?_⟩
  intro M'₂ π₂ hmax₂ hsd₂
  have hpx₂_w : ∀ i j : Fin 3, px₂.weight' i j =
      ![![10, 10, 10], ![10, 8, 10], ![10, 9, 0]] i j := by
    intro i j
    by_cases hij : i = 2 ∧ j = 1
    · rcases hij with ⟨rfl, rfl⟩
      change updateEdgeWeight px₁.weight' 2 1 (tiedExampleInstance.weight 2 1) 2 1 = _
      rw [updateEdgeWeight_self]
      norm_num [tiedExampleInstance]
    · have hor : i ≠ 2 ∨ j ≠ 1 := by tauto
      change updateEdgeWeight px₁.weight' 2 1 (tiedExampleInstance.weight 2 1) i j = _
      rw [updateEdgeWeight_of_ne _ _ _ _ hor]
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; exact hij ⟨rfl, rfl⟩) | norm_num [px₁]
  let Mtarget : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 1 2)
  have hw_target : matchingWeight px₂.weight' Mtarget = 30 := by
    rw [matchingWeight_fin_three]
    have hmt0 : Mtarget 0 = 1 := by decide
    have hmt1 : Mtarget 1 = 2 := by decide
    have hmt2 : Mtarget 2 = 0 := by decide
    rw [hmt0, hmt1, hmt2, hpx₂_w, hpx₂_w, hpx₂_w]
    norm_num
  have hge30 : 30 ≤ matchingWeight px₂.weight' M'₂ := by
    rw [← hw_target]; exact hmax₂ Mtarget
  have hM'₂_2 : M'₂ 2 = 0 := by
    have h0le : px₂.weight' 0 (M'₂ 0) ≤ 10 := by
      rw [hpx₂_w]
      generalize M'₂ 0 = j
      fin_cases j <;> norm_num
    have h1le : px₂.weight' 1 (M'₂ 1) ≤ 10 := by
      rw [hpx₂_w]
      generalize M'₂ 1 = j
      fin_cases j <;> norm_num
    have h2ge : 10 ≤ px₂.weight' 2 (M'₂ 2) := by
      rw [matchingWeight_fin_three] at hge30
      linarith
    rw [hpx₂_w] at h2ge
    generalize M'₂ 2 = j at h2ge ⊢
    fin_cases j
    · rfl
    · norm_num at h2ge
    · norm_num at h2ge
  have hpx₂_top : ∀ i : Fin 3, px₂.profile' i 0 = 0 := by
    intro i
    fin_cases i
    · change reinsertProfileTop px₁.profile' px₁.weight' 2 1 _ 0 0 = 0
      rw [reinsertProfileTop_apply_ne px₁.profile' px₁.weight' 2 1 _ (by decide : (0 : Fin 3) ≠ 2)]
      decide
    · change reinsertProfileTop px₁.profile' px₁.weight' 2 1 _ 1 0 = 0
      rw [reinsertProfileTop_apply_ne px₁.profile' px₁.weight' 2 1 _ (by decide : (1 : Fin 3) ≠ 2)]
      decide
    · have hgt : px₂.weight' 2 1 < px₂.weight' 2 0 := by
        rw [hpx₂_w, hpx₂_w]; norm_num
      have hgt2 : px₂.weight' 2 2 < px₂.weight' 2 0 := by
        rw [hpx₂_w, hpx₂_w]; norm_num
      have hlt1 : (px₂.profile' 2).symm 0 < (px₂.profile' 2).symm 1 := hpres₂.1 2 0 1 hgt
      have hlt2 : (px₂.profile' 2).symm 0 < (px₂.profile' 2).symm 2 := hpres₂.1 2 0 2 hgt2
      have hsym0 : (px₂.profile' 2).symm 0 = 0 := by
        have hne12 : (px₂.profile' 2).symm 1 ≠ (px₂.profile' 2).symm 2 :=
          fun h => absurd ((px₂.profile' 2).symm.injective h) (by decide)
        generalize (px₂.profile' 2).symm 0 = r at hlt1 hlt2 ⊢
        generalize (px₂.profile' 2).symm 1 = r1 at hlt1 hne12
        generalize (px₂.profile' 2).symm 2 = r2 at hlt2 hne12
        fin_cases r <;> fin_cases r1 <;> fin_cases r2 <;> simp_all
      have := congrArg (px₂.profile' 2) hsym0
      simpa using this.symm
  have hπ₂_0 : π₂ 0 = 2 := by
    have hfirst := sd_first (by omega : 0 < 3) px₂.profile' π₂
    change serialDictatorship px₂.profile' π₂ (π₂ 0) = px₂.profile' (π₂ 0) 0 at hfirst
    rw [hsd₂, hpx₂_top (π₂ 0)] at hfirst
    have : M'₂ (π₂ 0) = M'₂ 2 := by rw [hfirst, hM'₂_2]
    exact M'₂.injective this
  have hsdG_2 : serialDictatorship tiedExampleInstance.profile π₂ 2 = 0 := by
    have h := sd_first (by omega : 0 < 3) tiedExampleInstance.profile π₂
    change serialDictatorship tiedExampleInstance.profile π₂ (π₂ 0) =
      tiedExampleInstance.profile (π₂ 0) 0 at h
    rw [hπ₂_0] at h
    simpa [tiedExampleInstance] using h
  have hsdG_mid : serialDictatorship tiedExampleInstance.profile π₂ (π₂ 1) = 1 := by
    have h := sd_second (by omega : 1 < 3) tiedExampleInstance.profile π₂ (x := 1)
      (by
        change (1 : Fin 3) ≠ serialDictatorship tiedExampleInstance.profile π₂ (π₂ 0)
        rw [hπ₂_0, hsdG_2]; decide)
      (fun o ho => by
        change o ≠ serialDictatorship tiedExampleInstance.profile π₂ (π₂ 0) at ho
        change (tiedExampleInstance.profile (π₂ 1)).symm 1 ≤
          (tiedExampleInstance.profile (π₂ 1)).symm o
        rw [hπ₂_0, hsdG_2] at ho
        fin_cases o
        · exact (ho rfl).elim
        · exact le_rfl
        · change (Equiv.refl (Fin 3)).symm 1 ≤ (Equiv.refl (Fin 3)).symm 2; decide)
    exact h
  have hsdG_last : serialDictatorship tiedExampleInstance.profile π₂ (π₂ 2) = 2 := by
    exact sd_third_fin3 tiedExampleInstance.profile π₂ (x := 2)
      (by rw [hπ₂_0, hsdG_2]; decide)
      (by rw [hsdG_mid]; decide)
  have hsw₂_le : socialWelfare tiedExampleInstance π₂ ≤ 18 := by
    have hπ₁_ne : π₂ 1 ≠ 2 := by
      intro h; rw [← hπ₂_0] at h; exact absurd (π₂.injective h) (by decide)
    have hsum : socialWelfare tiedExampleInstance π₂ =
        tiedExampleInstance.weight 2 0 + tiedExampleInstance.weight (π₂ 1) 1 +
          tiedExampleInstance.weight (π₂ 2) 2 := by
      rw [socialWelfare_fin_three_comp, hπ₂_0, hsdG_2, hsdG_mid, hsdG_last]
    rw [hsum]
    have h20 : tiedExampleInstance.weight 2 0 = 10 := by norm_num [tiedExampleInstance]
    have ha1 : tiedExampleInstance.weight (π₂ 1) 1 ≤ 8 := by
      generalize π₂ 1 = ha at hπ₁_ne ⊢
      fin_cases ha
      · norm_num [tiedExampleInstance]
      · norm_num [tiedExampleInstance]
      · exact (hπ₁_ne rfl).elim
    have hb2 : tiedExampleInstance.weight (π₂ 2) 2 = 0 := by
      generalize π₂ 2 = hb
      fin_cases hb <;> norm_num [tiedExampleInstance]
    linarith
  linarith

/-- **Counterexample to the `ε = min_i ε_i` MWPO perturbation formula** (`main.tex:588`):
for a 3-agent graph where every agent's minimum nonzero incident weight gap is `ε_i = 1`
(so `ε = 1`), the perturbed weights `w''(i, j) = w(i, j) + ((3 - (r_i(j) + 1)) / 9) * ε`
are maximized by `M₁ = refl` (`w''(M₁) = 32/9`), even though `M₁` is NOT a maximum-weight
matching under `w` (`w(M₁) = 3 < 301/100 = w(swap 0 1)`). -/
theorem mwpo_perturbation_counterexample :
    ∃ (G : OSMInstance 3) (M₁ : Equiv.Perm (Fin 3)),
      (∀ i j₁ j₂ : Fin 3, G.weight i j₁ ≠ G.weight i j₂ →
        1 ≤ |G.weight i j₁ - G.weight i j₂|) ∧
      IsMaxWeightMatching
        (fun i j => G.weight i j + ((3 - (((G.profile i).symm j).val + 1) : ℕ) : ℝ) / 9 * 1)
        M₁ ∧
      ¬ IsMaxWeightMatching G.weight M₁ := by
  let W : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![201 / 100, 1, 0], ![1, 0, 1]]
  let P : Profile 3 :=
    ![Equiv.swap 1 2, Equiv.refl (Fin 3), (Equiv.swap 0 1).trans (Equiv.swap 1 2)]
  let W'' : Fin 3 → Fin 3 → ℝ :=
    ![![11 / 9, 0, 1 / 9], ![201 / 100 + 2 / 9, 10 / 9, 0], ![10 / 9, 0, 11 / 9]]
  have hgap : ∀ i j₁ j₂ : Fin 3, W i j₁ ≠ W i j₂ → 1 ≤ |W i j₁ - W i j₂| := by
    intro i j₁ j₂ hne
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | (norm_num [W]; done) | (exfalso; apply hne; norm_num [W])
  have hr : ∀ a b : Fin 3, ((P a).symm b).val =
      ![![0, 2, 1], ![0, 1, 2], ![1, 2, 0]] a b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hw''_eval : ∀ i j : Fin 3,
      W i j + ((3 - (((P i).symm j).val + 1) : ℕ) : ℝ) / 9 * 1 = W'' i j := by
    intro i j
    rw [hr]
    fin_cases i <;> fin_cases j <;> norm_num [W, W'']
  have hmaxW'' : IsMaxWeightMatching W'' (Equiv.refl (Fin 3)) := by
    intro M
    have hM1 : matchingWeight W'' (Equiv.refl (Fin 3)) = 32 / 9 := by
      rw [matchingWeight_fin_three]
      norm_num [W'']
    rw [hM1, matchingWeight_fin_three]
    have h01 : M 0 ≠ M 1 := fun h => absurd (M.injective h) (by decide)
    have h02 : M 0 ≠ M 2 := fun h => absurd (M.injective h) (by decide)
    have h12 : M 1 ≠ M 2 := fun h => absurd (M.injective h) (by decide)
    generalize M 0 = a at h01 h02 ⊢
    generalize M 1 = b at h01 h12 ⊢
    generalize M 2 = c at h02 h12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
        | exact (h01 rfl).elim
        | exact (h02 rfl).elim
        | exact (h12 rfl).elim
        | norm_num [W'']
  have hnotmaxW : ¬ IsMaxWeightMatching W (Equiv.refl (Fin 3)) := by
    intro hmax
    have hle := hmax (Equiv.swap 0 1)
    have h1 : matchingWeight W (Equiv.refl (Fin 3)) = 3 := by
      rw [matchingWeight_fin_three]; norm_num [W]
    have h2 : matchingWeight W (Equiv.swap 0 1) = 301 / 100 := by
      have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      rw [matchingWeight_fin_three, hs2]
      norm_num [W]
    linarith
  let G : OSMInstance 3 :=
    { weight := W
      weight_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num [W]
      profile := P
      rank_consistent := fun i j₁ j₂ hgt => by
        fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
          first | decide | (exfalso; norm_num [W] at hgt) }
  refine ⟨G, Equiv.refl (Fin 3), hgap, ?_, hnotmaxW⟩
  intro M
  have heq : (fun i j => G.weight i j + ((3 - (((G.profile i).symm j).val + 1) : ℕ) : ℝ) / 9 * 1) =
      W'' := funext fun i => funext fun j => hw''_eval i j
  rw [heq]
  exact hmaxW'' M

end Papers.arxiv_2407_04474
