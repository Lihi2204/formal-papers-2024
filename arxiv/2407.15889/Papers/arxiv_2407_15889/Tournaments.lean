module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ji, Michael Li, Daniel Wang, "Periods
   and atomic firing sequences of parallel chip-firing games on directed graphs",
   arXiv:2407.15889, https://arxiv.org/abs/2407.15889. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15889.Cycles
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Graph Orientations and Factorial Period Lower Bounds (`arXiv:2407.15889`)

Section 3.3 of Ji–Li–Wang (`arXiv:2407.15889`): absence of period-`2` games on `K_n` (`n ≤ 4`),
Conjecture 3.8, `usefulTournament n`, maximum firing at `v₃`, the `Ω((n - 1)!)` lower bound via
row-echelon reduction, and the `K_4` period-`4` example.

## Main declarations

In `Papers.arxiv_2407_15889`:
- Lemma 3.7: `not_period_two_complete_le_four`
- Conjecture 3.8: `achievablePeriodsComplete`, `tauComplete`, `ConjTourney`
- Useful tournament: `usefulTournament`, `usefulTournament_isOrientationOf`,
  `usefulTournament_isStronglyConnected`, `usefulTournament_outDegree`
- Lemma 3.9: `vertex3_max_fire`
- Theorem 3.10: `tourneyOrigMatrix`, `tourneyOrigRhs`,
  `tourneyEchelonMatrix`, `tourneyEchelonRhs`, `tourneySol`, `tourneyPeriodSeq`,
  `usefulTournament_convergentPeriod_ge`, `usefulTournament_factorial_le_convergentPeriod`,
  `usefulTournament_convergentPeriod_isOmega`
- Example 3.11: `exampleTournamentK4`

## Source correspondence & errata

Corresponds to `sn-article.tex`, Section 3.3 (lines 395–657).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2407_15889

open Finset Function Relation
open scoped Matrix

/-! ### 1. Absence of Period-2 Games on Small Complete Orientations (Lemma 3.7) -/

private lemma not_period_two_complete_le_three {n : ℕ} (hn : n ≤ 3) (D : Digraph (Fin n))
    (hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin n))) (c₀ : Fin n → ℕ) :
    D.parallelPeriod c₀ ≠ 2 := by
  rcases lt_or_eq_of_le hn with hn2 | rfl
  · by_cases hn1 : n ≤ 1
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn1
      have hacyc : D.IsAcyclic := fun v hvv ↦ by cases hvv with
        | single hv => exact hD.isLoopless.not_adj_self v hv
        | @tail w _ _ huv => exact hD.isLoopless.not_adj_self v (Subsingleton.elim w v ▸ huv)
      rw [acyclic_period_one hacyc c₀]; decide
    · obtain rfl : n = 2 := by omega
      have htop : (⊤ : SimpleGraph (Fin 2)) = SimpleGraph.pathGraph 2 := by
        ext u v; fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
      rw [htop] at hD; rw [orientedPath_period_one hD c₀]; decide
  · have hT : D.IsTournament := hD
    by_cases htrans : IsTrans (Fin 3) D.Adj
    · rw [acyclic_period_one (hT.isTrans_iff_irrefl_transGen.mp htrans) c₀]; decide
    · have hnot : ¬ ∀ a b c : Fin 3, D.Adj a b → D.Adj b c → D.Adj a c := fun h ↦ htrans ⟨h⟩
      push Not at hnot; obtain ⟨a, b, c, hab, hbc, hnac⟩ := hnot
      have hab_ne := hD.isLoopless.ne_of_adj hab; have hbc_ne := hD.isLoopless.ne_of_adj hbc
      have hac_ne : a ≠ c := fun heq ↦ hD.isOriented.not_adj_symm hab (heq ▸ hbc)
      have hca : D.Adj c a := (hT.adj_or_adj hac_ne).resolve_left hnac
      let f : Fin 3 → Fin 3 := ![a, c, b]
      have hinj : Injective f := fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;>
          simp [f, hab_ne, hac_ne, hbc_ne, hab_ne.symm, hac_ne.symm, hbc_ne.symm] at huv ⊢
      let φ : (directedCycle 3).Iso D :=
        ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
          fun {u v} ↦ by fin_cases u <;> fin_cases v <;> simp [f, directedCycle_adj,
            hD.isLoopless.not_adj_self, hD.isOriented.not_adj_symm, hab, hbc, hca]⟩
      have hdvd := ((cycle_period_iff_dvd (n := 3) (by omega) _).mp
        ⟨c₀ ∘ φ, φ.parallelPeriod_eq c₀⟩).2
      intro h2; rw [h2] at hdvd; revert hdvd; decide

private lemma not_period_two_complete_four_stronglyConnected (D : Digraph (Fin 4))
    (hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin 4))) (hstrong : D.IsStronglyConnected)
    (c₀ : Fin 4 → ℕ) : D.parallelPeriod c₀ ≠ 2 := by
  classical
  intro hT2; have hT : D.IsTournament := hD
  have hf_pos := stronglyConnected_fireCount_pos_of_one_lt_period hstrong c₀ (by omega)
  have hf_le : ∀ v : Fin 4, D.parallelFireCount c₀ v ≤ 2 :=
    fun v ↦ (D.parallelFireCount_le_parallelPeriod c₀ v).trans_eq hT2
  let V₁ : Finset (Fin 4) := Finset.univ.filter (fun v ↦ D.outDegree v = 1)
  let U₁ : Finset (Fin 4) := Finset.univ.filter (fun v ↦ D.outDegree v = 2)
  have hdisj : Disjoint V₁ U₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : V₁ ∪ U₁ = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      V₁, U₁]
    have h1 := stronglyConnected_one_le_outDegree hstrong (by simp) v
    have h2 : 1 ≤ D.inDegree v := D.outDegree_reverse v ▸
      stronglyConnected_one_le_outDegree hstrong.reverse (by simp) v
    have h3 : D.outDegree v + D.inDegree v = 3 := by simpa using hT.outDegree_add_inDegree v
    omega
  have hcard_sum : V₁.card + U₁.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hdeg_sum : ∑ v : Fin 4, D.outDegree v = 6 := by
    rw [D.sum_outDegree_eq_arcCount, hT.arcCount_eq_choose_two, Fintype.card_fin]; decide
  have hdeg_split : ∑ v : Fin 4, D.outDegree v = V₁.card + 2 * U₁.card := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
      Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2]; simp [mul_comm]; rfl
  have hV₁_card : V₁.card = 2 := by omega
  have hU₁_card : U₁.card = 2 := by omega
  set f := D.parallelFireCount c₀
  have hsplit : ∀ g : Fin 4 → ℕ, (∑ w : Fin 4, g w) = (∑ w ∈ V₁, g w) + ∑ w ∈ U₁, g w :=
    fun g ↦ by rw [← hunion, Finset.sum_union hdisj]
  have hlhs : ∑ v ∈ V₁, f v = (∑ v ∈ V₁, ∑ w ∈ V₁, if D.Adj v w then f v else 0) +
      ∑ v ∈ V₁, ∑ u ∈ U₁, if D.Adj v u then f v else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    symm; rw [← hsplit (fun w ↦ if D.Adj v w then f v else 0)]
    simp [Finset.sum_ite, ← D.outDegree_eq_card_filter, (Finset.mem_filter.mp hv).2]
  have hrhs : ∑ v ∈ V₁, f v = (∑ v ∈ V₁, ∑ u ∈ V₁, if D.Adj u v then f u else 0) +
      ∑ v ∈ V₁, ∑ u ∈ U₁, if D.Adj u v then f u else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hbal := D.parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀ v
    rw [(Finset.mem_filter.mp hv).2, mul_one, Finset.sum_filter, hsplit] at hbal; exact hbal
  have hdiag_swap : (∑ v ∈ V₁, ∑ w ∈ V₁, if D.Adj v w then f v else 0) =
      ∑ v ∈ V₁, ∑ u ∈ V₁, if D.Adj u v then f u else 0 := Finset.sum_comm
  obtain ⟨v₁, v₂, hv₁₂, hV₁_eq⟩ := Finset.card_eq_two.mp hV₁_card
  have hV₁_inner : 1 ≤ ∑ v ∈ V₁, ∑ w ∈ V₁, if D.Adj v w then 1 else 0 := by
    rw [hV₁_eq, Finset.sum_pair hv₁₂, Finset.sum_pair hv₁₂, Finset.sum_pair hv₁₂]
    rcases hT.adj_or_adj hv₁₂ with h | h <;> simp [h] <;> omega
  have hV₁_deg_sum : (∑ v ∈ V₁, ∑ w ∈ V₁, if D.Adj v w then 1 else 0) +
      (∑ v ∈ V₁, ∑ u ∈ U₁, if D.Adj v u then 1 else 0) = 2 := by
    rw [← Finset.sum_add_distrib, ← hV₁_card, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← hsplit, ← Finset.card_filter]; simp [← D.outDegree_eq_card_filter,
      (Finset.mem_filter.mp hv).2]
  have hedge_sum : (∑ v ∈ V₁, ∑ u ∈ U₁, if D.Adj v u then 1 else 0) +
      (∑ v ∈ V₁, ∑ u ∈ U₁, if D.Adj u v then 1 else 0) = 4 := by
    rw [← Finset.sum_add_distrib]; trans ∑ _v ∈ V₁, ∑ _u ∈ U₁, 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : v ≠ u := fun heq ↦ Finset.disjoint_left.mp hdisj hv (heq ▸ hu)
      rcases hT.adj_or_adj hne with h | h <;> simp [h, hT.isOriented.not_adj_symm h]
    · simp [hV₁_card, hU₁_card]
  have hchips_ub : ∑ v ∈ V₁, ∑ u ∈ U₁, (if D.Adj v u then f v else 0) ≤
      2 * ∑ v ∈ V₁, ∑ u ∈ U₁, if D.Adj v u then 1 else 0 := by
    simp only [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
    split_ifs; exacts [by have := hf_le v; omega, le_rfl]
  have hchips_lb : ∑ v ∈ V₁, ∑ u ∈ U₁, (if D.Adj u v then 1 else 0) ≤
      ∑ v ∈ V₁, ∑ u ∈ U₁, if D.Adj u v then f u else 0 :=
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun u _ ↦ by split_ifs; exacts [hf_pos u, le_rfl]
  omega

/-- **Lemma 3.7**: no parallel chip-firing game on any orientation of `K_n` with
`n ≤ 4` has minimal period `2`. -/
theorem not_period_two_complete_le_four {n : ℕ} (hn : n ≤ 4) (D : Digraph (Fin n))
    (hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin n))) (c₀ : Fin n → ℕ) :
    D.parallelPeriod c₀ ≠ 2 := by
  classical
  rcases lt_or_eq_of_le hn with hn3 | rfl
  · exact not_period_two_complete_le_three (by omega) D hD c₀
  · by_cases hstrong : D.IsStronglyConnected
    · exact not_period_two_complete_four_stronglyConnected D hD hstrong c₀
    · obtain ⟨S, hS, -⟩ := D.exists_isSink_le (D.toSCC 0); have hT : D.IsTournament := hD
      have hclosed : ∀ u ∈ S.carrier, ∀ w : Fin 4, D.Adj u w → w ∈ S.carrier :=
        fun _ hu _ huw ↦ hS.mem_carrier_of_adj hu huw
      have hnonsink : ∀ v : Fin 4, v ∉ S.carrier → ¬ (D.toSCC v).IsSink := fun v hv hvs ↦ by
        obtain ⟨u, hu⟩ := S.carrier_nonempty
        have hne : u ≠ v := fun heq ↦ hv (heq ▸ hu)
        have hvu := (hT.adj_iff_not_adj hne.symm).mpr fun huv ↦ hv (hclosed u hu v huv)
        exact hv (((hvs.mem_carrier_of_adj rfl hvu).symm).trans hu)
      have hcard_le3 : S.finset.card ≤ 3 := by
        have h4 : S.finset.card ≤ 4 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
        have hne4 : S.finset.card ≠ 4 := fun hc4 ↦ hstrong fun u v ↦
          let hm : ∀ w : Fin 4, w ∈ S.carrier := fun w ↦ by
            rw [Digraph.SCC.mem_carrier, ← Digraph.SCC.mem_finset,
              Finset.eq_univ_of_card S.finset (by simpa using hc4)]; exact Finset.mem_univ w
          S.reflTransGen_of_mem_carrier (hm u) (hm v)
        have hne2 : S.finset.card ≠ 2 := fun hc2 ↦ by
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.finset.card)
          have hcomp := Digraph.isCompleteOn_of_card_finset_le_two hc2.le
          exact hT.isOriented.not_adj_symm
            (hcomp (Digraph.SCC.mem_finset.mp hu) (Digraph.SCC.mem_finset.mp hv) huv)
            (hcomp (Digraph.SCC.mem_finset.mp hv) (Digraph.SCC.mem_finset.mp hu) huv.symm)
        omega
      let φ := (D.induce S.carrier).isoMapEquiv (Fintype.equivFin S.carrier)
      let cS : S.carrier → ℕ := fun x ↦ D.parallelPeriodicOrbit c₀ 0 x.1
      rw [← sink_restriction_period_eq D c₀ hclosed hnonsink]
      change (D.induce S.carrier).parallelPeriod cS ≠ 2
      rw [show cS = (cS ∘ φ.symm) ∘ φ from by ext x; simp, φ.parallelPeriod_eq]
      exact not_period_two_complete_le_three
        (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← S.card_finset_eq_ncard]; omega)
        _ (φ.isTournament_iff.mp (hT.induce S.carrier)) (cS ∘ φ.symm)

/-! ### 2. Extremal Period Conjecture on Tournaments (Conjecture 3.8) -/

/-- The set of periods achievable by parallel chip-firing games on orientations of `K_n`. -/
noncomputable def achievablePeriodsComplete (n : ℕ) : Set ℕ :=
  {T : ℕ | ∃ (D : Digraph (Fin n)) (c₀ : Fin n → ℕ),
    D.IsOrientationOf (⊤ : SimpleGraph (Fin n)) ∧ D.parallelPeriod c₀ = T}

/-- Definitional unfolding of `achievablePeriodsComplete`. -/
theorem achievablePeriodsComplete_def (n : ℕ) : achievablePeriodsComplete n =
    {T : ℕ | ∃ (D : Digraph (Fin n)) (c₀ : Fin n → ℕ),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin n)) ∧ D.parallelPeriod c₀ = T} := by rfl

/-- Membership characterization for `achievablePeriodsComplete`. -/
@[simp] theorem mem_achievablePeriodsComplete_iff (n T : ℕ) : T ∈ achievablePeriodsComplete n ↔
    ∃ (D : Digraph (Fin n)) (c₀ : Fin n → ℕ),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin n)) ∧ D.parallelPeriod c₀ = T := by exact Iff.rfl

/-- Maximum achievable period `τ(n)` over orientations of `K_n`, via `sSup` on `ℕ`. -/
noncomputable def tauComplete (n : ℕ) : ℕ := sSup (achievablePeriodsComplete n)

/-- Definitional unfolding of `tauComplete`. -/
theorem tauComplete_def (n : ℕ) : tauComplete n = sSup (achievablePeriodsComplete n) := by rfl

/-- **Conjecture 3.8**: `achievablePeriodsComplete n` is bounded above
for every `n`, and `τ(n) = Θ((n - 1)!)`. -/
def ConjTourney : Prop := (∀ n : ℕ, BddAbove (achievablePeriodsComplete n)) ∧
    (fun n : ℕ ↦ (tauComplete n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ ((n - 1).factorial : ℝ))

/-- Definitional unfolding of `ConjTourney`. -/
theorem conjTourney_def : ConjTourney = ((∀ n : ℕ, BddAbove (achievablePeriodsComplete n)) ∧
    (fun n : ℕ ↦ (tauComplete n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ ((n - 1).factorial : ℝ))) := by rfl

/-- Characterization of `ConjTourney`. -/
theorem conjTourney_iff : ConjTourney ↔ (∀ n : ℕ, BddAbove (achievablePeriodsComplete n)) ∧
    (fun n : ℕ ↦ (tauComplete n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ ((n - 1).factorial : ℝ)) := by exact Iff.rfl

/-! ### 3. Useful Orientation of `K_n` -/

/-- The `0`-indexed useful orientation of `K_n` on `Fin n` (`i` represents `v_{i+1}`). -/
def usefulTournament (n : ℕ) : Digraph (Fin n) where
  Adj a b := (a.val + 1 = b.val) ∨ (a.val + 1 = n ∧ b.val = 0) ∨
    (a.val = 0 ∧ 0 < b.val ∧ b.val + 1 < n) ∨ (0 < b.val ∧ b.val + 2 ≤ a.val)

/-- Definitional unfolding of `usefulTournament`. -/
theorem usefulTournament_def (n : ℕ) : usefulTournament n = ⟨fun a b : Fin n ↦
    (a.val + 1 = b.val) ∨ (a.val + 1 = n ∧ b.val = 0) ∨
      (a.val = 0 ∧ 0 < b.val ∧ b.val + 1 < n) ∨ (0 < b.val ∧ b.val + 2 ≤ a.val)⟩ := by rfl

/-- Adjacency characterization for `usefulTournament`. -/
@[simp] theorem usefulTournament_adj (n : ℕ) (a b : Fin n) :
    (usefulTournament n).Adj a b ↔ (a.val + 1 = b.val) ∨ (a.val + 1 = n ∧ b.val = 0) ∨
      (a.val = 0 ∧ 0 < b.val ∧ b.val + 1 < n) ∨ (0 < b.val ∧ b.val + 2 ≤ a.val) := by
  exact Iff.rfl

/-- For `3 ≤ n`, `usefulTournament n` is an orientation of `⊤ : SimpleGraph (Fin n)`. -/
theorem usefulTournament_isOrientationOf {n : ℕ} (hn : 3 ≤ n) :
    (usefulTournament n).IsOrientationOf (⊤ : SimpleGraph (Fin n)) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rw [usefulTournament_adj] at huv hvu
    rcases huv with h | h | h | h <;> rcases hvu with h' | h' | h' | h' <;> omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    refine ⟨fun ⟨hne, _⟩ ↦ hne, fun hne ↦ ⟨hne, ?_⟩⟩
    have := u.isLt; have := v.isLt; have hneq : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
    rw [usefulTournament_adj, usefulTournament_adj]
    by_cases h1 : u.val + 1 = v.val; · exact .inl (.inl h1)
    by_cases h2 : v.val + 1 = u.val; · exact .inr (.inl h2)
    by_cases hu0 : u.val = 0
    · exact if hvl : v.val + 1 = n then .inr (.inr (.inl ⟨hvl, hu0⟩))
      else .inl (.inr (.inr (.inl ⟨hu0, by omega, by omega⟩)))
    by_cases hv0 : v.val = 0
    · exact if hul : u.val + 1 = n then .inl (.inr (.inl ⟨hul, hv0⟩))
      else .inr (.inr (.inr (.inl ⟨hv0, by omega, by omega⟩)))
    exact if hlt : u.val < v.val then .inr (.inr (.inr (.inr ⟨by omega, by omega⟩)))
      else .inl (.inr (.inr (.inr ⟨by omega, by omega⟩)))

/-- For `3 ≤ n`, `usefulTournament n` is strongly connected. -/
theorem usefulTournament_isStronglyConnected {n : ℕ} (hn : 3 ≤ n) :
    (usefulTournament n).IsStronglyConnected := by
  have hfrom0 : ∀ k (hk : k < n), ReflTransGen (usefulTournament n).Adj ⟨0, by omega⟩ ⟨k, hk⟩ :=
    fun k ↦ by induction k with
    | zero => exact fun _ ↦ .refl
    | succ k ih => exact fun hk ↦ (ih (by omega)).tail ((usefulTournament_adj n _ _).mpr (.inl rfl))
  have hto0 : ∀ d (u : Fin n), n - u.val ≤ d →
      ReflTransGen (usefulTournament n).Adj u ⟨0, by omega⟩ := fun d ↦ by induction d with
    | zero => intro u _; have := u.isLt; omega
    | succ d ih =>
      intro u _; have := u.isLt
      by_cases hlast : u.val + 1 = n
      · exact .single ((usefulTournament_adj n _ _).mpr (.inr (.inl ⟨hlast, rfl⟩)))
      · exact .head ((usefulTournament_adj n _ _).mpr (.inl rfl))
          (ih ⟨u.val + 1, by omega⟩ (by dsimp; omega))
  exact fun u v ↦ (hto0 n u (by omega)).trans (hfrom0 v.val v.isLt)

/-- Uniform outdegree formula for `usefulTournament n` when `3 ≤ n`. -/
theorem usefulTournament_outDegree {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (usefulTournament n).outDegree v =
      if v.val = 0 then n - 2 else if v.val = 1 then 1 else v.val - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  by_cases h0 : v.val = 0
  · simp only [h0, ↓reduceIte]
    have himg : (Finset.univ.filter fun w : Fin n ↦ (usefulTournament n).Adj v w).image Fin.val =
        Finset.Ico 1 (n - 1) := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        usefulTournament_adj, h0, Finset.mem_Ico]
      refine ⟨by rintro ⟨w, hw, rfl⟩; rcases hw with h | h | h | h <;> omega, fun ⟨h1, h2⟩ ↦ ?_⟩
      exact ⟨⟨m, by omega⟩, .inr (.inr (.inl ⟨by dsimp; omega, by dsimp; omega⟩)), rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
  · by_cases h1 : v.val = 1
    · simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]
      have himg : (Finset.univ.filter fun w : Fin n ↦ (usefulTournament n).Adj v w).image Fin.val =
          {2} := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          usefulTournament_adj, h1, Finset.mem_singleton]
        exact ⟨by rintro ⟨w, hw, rfl⟩; rcases hw with h | h | h | h <;> omega,
          fun hm ↦ ⟨⟨2, by omega⟩, .inl rfl, hm.symm⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_singleton]
    · simp only [h0, h1, ↓reduceIte]; have := v.isLt
      have himg : (Finset.univ.filter fun w : Fin n ↦ (usefulTournament n).Adj v w).image
          Fin.val = insert (if v.val + 1 < n then v.val + 1 else 0) (Finset.Ico 1 (v.val - 1)) := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          usefulTournament_adj, Finset.mem_insert, Finset.mem_Ico]
        refine ⟨by rintro ⟨w, hw, rfl⟩; rcases hw with h | h | h | h <;> split_ifs <;> omega, ?_⟩
        rintro (rfl | hm)
        · by_cases hvn : v.val + 1 < n
          · exact ⟨⟨v.val + 1, hvn⟩, .inl rfl, by simp [hvn]⟩
          · exact ⟨⟨0, by omega⟩, .inr (.inl ⟨by omega, rfl⟩), by simp [hvn]⟩
        · exact ⟨⟨m, by omega⟩, .inr (.inr (.inr ⟨by dsimp; omega, by dsimp; omega⟩)), rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
        Finset.card_insert_of_notMem (by simp only [Finset.mem_Ico]; split_ifs <;> omega),
        Nat.card_Ico]; omega

/-! ### 4. Maximum Firing Vertex at `v₃` (Lemma 3.9) -/

private lemma parallelFireCount_le_of_outDegree_eq_one {V : Type*} [Fintype V] {D : Digraph V}
    (c₀ : V → ℕ) {u v : V} (hv : D.outDegree v = 1) (hadj : D.Adj u v) :
    D.parallelFireCount c₀ u ≤ D.parallelFireCount c₀ v := by
  classical
  have hbal := D.parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀ v
  rw [hv, mul_one] at hbal; rw [hbal]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩)

/-- **Lemma 3.9**: for `4 ≤ n`, vertex `2` (`v₃`) fires at least as many times
as every other vertex in any parallel chip-firing game on `usefulTournament n`. -/
theorem vertex3_max_fire {n : ℕ} (hn : 4 ≤ n) (c₀ : Fin n → ℕ) (i : Fin n) :
    (usefulTournament n).parallelFireCount c₀ i ≤
      (usefulTournament n).parallelFireCount c₀ ⟨2, by omega⟩ := by
  have hn3 : 3 ≤ n := by omega
  have hd := usefulTournament_outDegree hn3
  have hd2 : (usefulTournament n).outDegree ⟨2, by omega⟩ = 1 := by simp [hd]
  have hd1 : (usefulTournament n).outDegree ⟨1, by omega⟩ = 1 := by simp [hd]
  have h12 := parallelFireCount_le_of_outDegree_eq_one c₀ hd2
    ((usefulTournament_adj n ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (.inl rfl))
  have h31 := parallelFireCount_le_of_outDegree_eq_one c₀ hd1
    ((usefulTournament_adj n ⟨3, by omega⟩ ⟨1, by omega⟩).mpr
      (.inr (.inr (.inr ⟨by dsimp; omega, by dsimp; omega⟩))))
  by_cases hi3 : i.val = 3; · rw [show i = ⟨3, by omega⟩ from Fin.ext hi3]; exact h31.trans h12
  by_cases hi2 : i.val = 2; · rw [show i = ⟨2, by omega⟩ from Fin.ext hi2]
  refine parallelFireCount_le_of_outDegree_eq_one c₀ hd2 ?_; rw [usefulTournament_adj]
  by_cases hi0 : i.val = 0; · exact .inr (.inr (.inl ⟨hi0, by dsimp; omega, by dsimp; omega⟩))
  · by_cases hi1 : i.val = 1
    · exact .inl (by dsimp; omega)
    · exact .inr (.inr (.inr ⟨by dsimp; omega, by dsimp; omega⟩))

/-! ### 5. Firing-Count Linear System, Recurrence, and `Ω((n - 1)!)` Bound (Theorem 3.10) -/

/-- Coefficient matrix `A` of `(complete_simplified_system)` on `usefulTournament n`. -/
def tourneyOrigMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  Matrix.of fun i j ↦ if i.val = j.val then if i.val = 0 then 1 else (i.val : ℤ)
    else if j.val + 1 = i.val then -1 else if i.val + 2 ≤ j.val then -1 else 0

/-- Definitional unfolding of `tourneyOrigMatrix`. -/
theorem tourneyOrigMatrix_def (n : ℕ) : tourneyOrigMatrix n = Matrix.of fun i j : Fin (n - 1) ↦
    if i.val = j.val then if i.val = 0 then 1 else (i.val : ℤ)
    else if j.val + 1 = i.val then -1 else if i.val + 2 ≤ j.val then -1 else 0 := by rfl

/-- Entrywise evaluation of `tourneyOrigMatrix`. -/
@[simp] theorem tourneyOrigMatrix_apply (n : ℕ) (i j : Fin (n - 1)) : tourneyOrigMatrix n i j =
    if i.val = j.val then if i.val = 0 then 1 else (i.val : ℤ)
    else if j.val + 1 = i.val then -1 else if i.val + 2 ≤ j.val then -1 else 0 := by rfl

/-- Right-hand side vector `B` of `(complete_simplified_system)`. -/
def tourneyOrigRhs (n : ℕ) : Fin (n - 1) → ℤ := fun i ↦ if i.val + 2 < n then 1 else 0

/-- Definitional unfolding of `tourneyOrigRhs`. -/
theorem tourneyOrigRhs_def (n : ℕ) :
    tourneyOrigRhs n = fun i : Fin (n - 1) ↦ if i.val + 2 < n then 1 else 0 := by rfl

/-- Entrywise evaluation of `tourneyOrigRhs`. -/
@[simp] theorem tourneyOrigRhs_apply (n : ℕ) (i : Fin (n - 1)) :
    tourneyOrigRhs n i = if i.val + 2 < n then 1 else 0 := by rfl

/-- Row-echelon matrix obtained by taking prefix row sums of `tourneyOrigMatrix n`. -/
def tourneyEchelonMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  Matrix.of fun i j ↦ ∑ r ∈ Finset.Iic i, tourneyOrigMatrix n r j

/-- Definitional unfolding of `tourneyEchelonMatrix`. -/
theorem tourneyEchelonMatrix_def (n : ℕ) : tourneyEchelonMatrix n =
    Matrix.of fun i j : Fin (n - 1) ↦ ∑ r ∈ Finset.Iic i, tourneyOrigMatrix n r j := by rfl

/-- Entrywise evaluation of `tourneyEchelonMatrix`. -/
@[simp] theorem tourneyEchelonMatrix_apply (n : ℕ) (i j : Fin (n - 1)) :
    tourneyEchelonMatrix n i j = ∑ r ∈ Finset.Iic i, tourneyOrigMatrix n r j := by rfl

/-- Row-echelon right-hand side obtained by taking prefix sums of `tourneyOrigRhs n`. -/
def tourneyEchelonRhs (n : ℕ) (i : Fin (n - 1)) : ℤ := ∑ r ∈ Finset.Iic i, tourneyOrigRhs n r

/-- Definitional unfolding of `tourneyEchelonRhs`. -/
theorem tourneyEchelonRhs_def (n : ℕ) :
    tourneyEchelonRhs n = fun i : Fin (n - 1) ↦ ∑ r ∈ Finset.Iic i, tourneyOrigRhs n r := by rfl

/-- Entrywise evaluation of `tourneyEchelonRhs`. -/
@[simp] theorem tourneyEchelonRhs_apply (n : ℕ) (i : Fin (n - 1)) :
    tourneyEchelonRhs n i = ∑ r ∈ Finset.Iic i, tourneyOrigRhs n r := by rfl

private lemma sum_range_diag_entry (j : ℕ) : ∑ r ∈ Finset.range (j + 1),
    (if r = j then if r = 0 then (1 : ℤ) else (r : ℤ)
      else if j + 1 = r then -1 else if r + 2 ≤ j then -1 else 0) = 1 := by
  rcases j with _ | _ | k
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr (g := fun _ ↦ (-1 : ℤ))
      rfl fun r hr ↦ by have := Finset.mem_range.mp hr; simp [show r ≠ k + 2 by omega,
        show k + 2 + 1 ≠ r by omega, show r + 2 ≤ k + 2 by omega]]
    simp; split_ifs <;> omega

/-- Every diagonal entry of `tourneyEchelonMatrix n` equals `1`. -/
theorem tourneyEchelonMatrix_diag (n : ℕ) (i : Fin (n - 1)) :
    tourneyEchelonMatrix n i i = 1 := by
  rw [tourneyEchelonMatrix_apply]
  refine (Finset.sum_bij (fun r _ ↦ r.val)
    (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hr))))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; have := i.isLt; omega⟩,
      Finset.mem_Iic.mpr (Fin.le_def.mpr (by have := Finset.mem_range.mp hm; dsimp; omega)), rfl⟩)
    (fun _ _ ↦ by simp [tourneyOrigMatrix_apply])).trans (sum_range_diag_entry i.val)

/-- Every strictly lower-triangular entry (`j < i`) of `tourneyEchelonMatrix n` equals `0`. -/
theorem tourneyEchelonMatrix_eq_zero_of_lt (n : ℕ) {i j : Fin (n - 1)} (hij : j < i) :
    tourneyEchelonMatrix n i j = 0 := by
  rw [tourneyEchelonMatrix_apply, ← Finset.sum_filter_add_sum_filter_not (Finset.Iic i) (· ≤ j)]
  have hle : (Finset.Iic i).filter (· ≤ j) = Finset.Iic j := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Iic]; exact ⟨(·.2), fun h ↦ ⟨h.trans hij.le, h⟩⟩
  have hgt : ∑ r ∈ (Finset.Iic i).filter (¬ · ≤ j), tourneyOrigMatrix n r j = -1 := by
    rw [Finset.sum_eq_single ⟨j.val + 1, by have := i.isLt; omega⟩]
    · simp [tourneyOrigMatrix_apply]
    · intro r hr hne; simp only [Finset.mem_filter, Finset.mem_Iic, not_le] at hr
      have := Fin.lt_def.mp hr.2; have : r.val ≠ j.val + 1 := fun h ↦ hne (Fin.ext h)
      simp only [tourneyOrigMatrix_apply]; split_ifs <;> omega
    · intro h; exfalso; apply h; rw [Finset.mem_filter, Finset.mem_Iic, not_le]
      exact ⟨Fin.le_def.mpr hij, Fin.lt_def.mpr (by dsimp; omega)⟩
  rw [hle, show ∑ r ∈ Finset.Iic j, tourneyOrigMatrix n r j = 1 from
    tourneyEchelonMatrix_diag n j, hgt]; ring

/-- Every strictly upper-triangular entry (`i < j`) of `tourneyEchelonMatrix n` is nonpositive. -/
theorem tourneyEchelonMatrix_nonpos_of_lt (n : ℕ) {i j : Fin (n - 1)} (hij : i < j) :
    tourneyEchelonMatrix n i j ≤ 0 := by
  rw [tourneyEchelonMatrix_apply]; refine Finset.sum_nonpos fun r hr ↦ ?_
  have hrlt : r.val < j.val := (Finset.mem_Iic.mp hr).trans_lt hij
  simp only [tourneyOrigMatrix_apply, show r.val ≠ j.val by omega, ↓reduceIte,
    show j.val + 1 ≠ r.val by omega]; split_ifs <;> omega

private lemma unitUpper_mulVec_apply' {m : ℕ} {R : Type*} [Ring R]
    (U : Matrix (Fin m) (Fin m) R) (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0)
    (z : Fin m → R) (i : Fin m) :
    (U *ᵥ z) i = z i + ∑ j : Fin m, if i < j then U i j * z j else 0 := by
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ U i j * z j) (Finset.mem_univ i), hdiag i, one_mul]
  congr 1; rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i < j then U i j * z j else 0)
    (Finset.mem_univ i)]; simp only [lt_irrefl, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by
    split_ifs with hlt
    · rfl
    · rw [hlo i j (lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_erase.mp hj).1), zero_mul]

private def tourneyBackSub {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) (rhs : Fin m → ℤ)
    (i : Fin m) : ℤ :=
  rhs i - ∑ j : Fin m, if _ : i < j then U i j * tourneyBackSub U rhs j else 0
termination_by m - i.val
decreasing_by have := i.isLt; have := j.isLt; have := Fin.lt_def.mp ‹i < j›; omega

private lemma tourneyBackSub_mulVec {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0) (rhs : Fin m → ℤ) :
    U *ᵥ tourneyBackSub U rhs = rhs := by
  ext i; rw [unitUpper_mulVec_apply' U hdiag hlo, tourneyBackSub]; simp only [dite_eq_ite]; ring

private lemma unitUpper_mulVec_unique' {m : ℕ} {R : Type*} [Ring R]
    (U : Matrix (Fin m) (Fin m) R) (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0)
    {x y : Fin m → R} (hxy : U *ᵥ x = U *ᵥ y) (i : Fin m) : x i = y i := by
  have haux : ∀ d (i : Fin m), m - i.val ≤ d → x i = y i := fun d ↦ by induction d with
    | zero => intro i _; have := i.isLt; omega
    | succ d ih =>
      intro i _; have row := congrFun hxy i
      rw [unitUpper_mulVec_apply' U hdiag hlo, unitUpper_mulVec_apply' U hdiag hlo] at row
      have htail : (∑ j : Fin m, if i < j then U i j * x j else 0) =
          ∑ j : Fin m, if i < j then U i j * y j else 0 := Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hlt; exacts [congrArg (U i j * ·)
          (ih j (by have : i.val < j.val := hlt; omega)), rfl]
      exact add_right_cancel (htail ▸ row)
  exact haux m i (by omega)

private lemma le_of_unitUpper_mulVec_ge' {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0)
    (hup : ∀ i j, i < j → U i j ≤ 0) {c : ℤ} (hc : 0 ≤ c)
    {x : Fin m → ℤ} (hx : ∀ i, c ≤ (U *ᵥ x) i) (i : Fin m) : c ≤ x i := by
  have haux : ∀ d (i : Fin m), m - i.val ≤ d → c ≤ x i := fun d ↦ by induction d with
    | zero => intro i _; have := i.isLt; omega
    | succ d ih =>
      intro i _; have hrow := hx i; rw [unitUpper_mulVec_apply' U hdiag hlo] at hrow
      have hnonpos : ∑ j : Fin m, (if i < j then U i j * x j else 0) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ by
          split_ifs with hlt; exacts [mul_nonpos_of_nonpos_of_nonneg (hup i j hlt)
            (hc.trans (ih j (by have : i.val < j.val := hlt; omega))), le_rfl]
      linarith
  exact haux m i (by omega)

/-- Unique integer solution of `tourneyEchelonMatrix n *ᵥ x = tourneyEchelonRhs n`. -/
def tourneySol (n : ℕ) : Fin (n - 1) → ℤ :=
  tourneyBackSub (tourneyEchelonMatrix n) (tourneyEchelonRhs n)

/-- `tourneySol n` satisfies `tourneyEchelonMatrix n *ᵥ tourneySol n = tourneyEchelonRhs n`. -/
theorem tourneyEchelonMatrix_mulVec_tourneySol (n : ℕ) :
    tourneyEchelonMatrix n *ᵥ tourneySol n = tourneyEchelonRhs n :=
  tourneyBackSub_mulVec (tourneyEchelonMatrix n) (tourneyEchelonMatrix_diag n)
    (fun _ _ hij ↦ tourneyEchelonMatrix_eq_zero_of_lt n hij) (tourneyEchelonRhs n)

private lemma prefixSum_mulVec' {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (x : Fin m → R) (i : Fin m) :
    (Matrix.of (fun r c ↦ ∑ t ∈ Finset.Iic r, M t c) *ᵥ x) i =
      ∑ t ∈ Finset.Iic i, (M *ᵥ x) t := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma eq_of_prefixSum_eq' {m : ℕ} {R : Type*} [AddCommGroup R]
    {v w : Fin m → R} (h : ∀ i : Fin m, ∑ t ∈ Finset.Iic i, v t = ∑ t ∈ Finset.Iic i, w t)
    (i : Fin m) : v i = w i := by
  by_cases hi : i.val = 0
  · have hbot : Finset.Iic i = {i} := by
      ext t; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, hi]; omega
    simpa [hbot] using h i
  · let prev : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hIic : Finset.Iic i = insert i (Finset.Iic prev) := by
      ext t; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, prev]; omega
    have hnot : i ∉ Finset.Iic prev := by simp only [Finset.mem_Iic, Fin.le_def, prev]; omega
    have hi_eq := h i; rw [hIic, Finset.sum_insert hnot, Finset.sum_insert hnot, h prev] at hi_eq
    exact add_right_cancel hi_eq

/-- `tourneySol n` satisfies `tourneyOrigMatrix n *ᵥ tourneySol n = tourneyOrigRhs n`. -/
theorem tourneyOrigMatrix_mulVec_tourneySol (n : ℕ) :
    tourneyOrigMatrix n *ᵥ tourneySol n = tourneyOrigRhs n := by
  ext i; refine eq_of_prefixSum_eq' (fun k ↦ ?_) i
  rw [← prefixSum_mulVec' (tourneyOrigMatrix n) (tourneySol n) k]
  exact congrFun (tourneyEchelonMatrix_mulVec_tourneySol n) k

private lemma origMatrix_mulVec_unique {n : ℕ} {R : Type*} [CommRing R] {x y : Fin (n - 1) → R}
    (hxy : (tourneyOrigMatrix n).map (Int.cast : ℤ → R) *ᵥ x =
      (tourneyOrigMatrix n).map (Int.cast : ℤ → R) *ᵥ y) (i : Fin (n - 1)) : x i = y i := by
  let U : Matrix (Fin (n - 1)) (Fin (n - 1)) R := (tourneyEchelonMatrix n).map Int.cast
  have hU : U = Matrix.of (fun r c ↦
      ∑ t ∈ Finset.Iic r, (tourneyOrigMatrix n).map (Int.cast : ℤ → R) t c) := by
    ext r c; simp [U, tourneyEchelonMatrix_apply]
  exact unitUpper_mulVec_unique' U
    (fun r ↦ by dsimp [U]; rw [tourneyEchelonMatrix_diag n r, Int.cast_one])
    (fun r c hcr ↦ by dsimp [U]; rw [tourneyEchelonMatrix_eq_zero_of_lt n hcr, Int.cast_zero])
    (by ext k; rw [hU, prefixSum_mulVec', prefixSum_mulVec', hxy]) i

private lemma eq_tourneySol_of_origMatrix_mulVec_eq {n : ℕ} {x : Fin (n - 1) → ℚ}
    (hx : (tourneyOrigMatrix n).map (Int.cast : ℤ → ℚ) *ᵥ x = fun i ↦ (tourneyOrigRhs n i : ℚ))
    (i : Fin (n - 1)) : x i = (tourneySol n i : ℚ) := by
  refine origMatrix_mulVec_unique (n := n) (R := ℚ) (y := fun j ↦ (tourneySol n j : ℚ)) ?_ i
  rw [hx]; ext k
  simpa [Matrix.mulVec, dotProduct] using
    (congrArg (Int.cast : ℤ → ℚ) (congrFun (tourneyOrigMatrix_mulVec_tourneySol n) k)).symm

private lemma eq_of_tourneyOrigMatrix_mulVec_eq {n : ℕ} {x y : Fin (n - 1) → ℤ}
    (hxy : tourneyOrigMatrix n *ᵥ x = tourneyOrigMatrix n *ᵥ y) (i : Fin (n - 1)) : x i = y i :=
  origMatrix_mulVec_unique (n := n) (R := ℤ)
    (by ext r; simpa [Matrix.mulVec, dotProduct] using congrFun hxy r) i

private lemma one_le_tourneySol {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 1)) : 1 ≤ tourneySol n i := by
  refine le_of_unitUpper_mulVec_ge' (tourneyEchelonMatrix n) (tourneyEchelonMatrix_diag n)
    (fun _ _ hij ↦ tourneyEchelonMatrix_eq_zero_of_lt n hij)
    (fun _ _ hij ↦ tourneyEchelonMatrix_nonpos_of_lt n hij) (by omega) (fun k ↦ ?_) i
  rw [tourneyEchelonMatrix_mulVec_tourneySol, tourneyEchelonRhs_apply]
  exact le_trans (by simp [tourneyOrigRhs_apply, show 2 < n by omega])
    (Finset.single_le_sum (fun r _ ↦ by simp [tourneyOrigRhs_apply]; split_ifs <;> omega)
      (by simp [Finset.mem_Iic, Fin.le_def] : (⟨0, by omega⟩ : Fin (n - 1)) ∈ Finset.Iic k))

private lemma sum_fin_eq_add_last {a b : ℕ} (h : a + 1 = b) (g : Fin b → ℤ) :
    ∑ i : Fin b, g i = (∑ j : Fin a, g ⟨j.val, by omega⟩) + g ⟨a, by omega⟩ := by
  subst h; exact Fin.sum_univ_castSucc g

private lemma tourneySol_last (k : ℕ) :
    tourneySol (k + 3) ⟨k + 1, by omega⟩ = (k : ℤ) + 1 := by
  let idx : Fin (k + 3 - 1) := ⟨k + 1, by omega⟩
  have hrow := congrFun (tourneyEchelonMatrix_mulVec_tourneySol (k + 3)) idx
  rw [unitUpper_mulVec_apply' (tourneyEchelonMatrix (k + 3)) (tourneyEchelonMatrix_diag _)
    (fun _ _ hij ↦ tourneyEchelonMatrix_eq_zero_of_lt _ hij)] at hrow
  have htail : ∑ j : Fin (k + 3 - 1),
      (if idx < j then tourneyEchelonMatrix (k + 3) idx j * tourneySol (k + 3) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have := j.isLt
      simp [show ¬ idx < j from not_lt.mpr (Fin.le_def.mpr (by dsimp [idx]; omega))]
  have hIic : Finset.Iic idx = Finset.univ := by
    ext r; have := r.isLt; simp [Fin.le_def, idx]; omega
  have hrhs : tourneyEchelonRhs (k + 3) idx = (k : ℤ) + 1 := by
    rw [tourneyEchelonRhs_apply, hIic, sum_fin_eq_add_last (by omega : k + 1 + 1 = k + 3 - 1),
      Finset.sum_congr (g := fun _ ↦ (1 : ℤ)) rfl fun j _ ↦ by
        have := j.isLt; simp [tourneyOrigRhs_apply, show j.val + 2 < k + 3 by omega]]
    simp [tourneyOrigRhs_apply]
  rw [htail, add_zero, hrhs] at hrow; exact hrow

/-- Recursive period-length lower bound `T_n` from Theorem 3.10 (`f₃` for `4 ≤ n`, `1` for
`n ≤ 3`, giving `T₂ = T₃ = 1`, `T₄ = 4`, `T₅ = 17`). -/
def tourneyPeriodSeq (n : ℕ) : ℕ :=
  if h : 4 ≤ n then (tourneySol n ⟨1, by omega⟩).natAbs else 1

/-- Definitional unfolding of `tourneyPeriodSeq`. -/
theorem tourneyPeriodSeq_def (n : ℕ) :
    tourneyPeriodSeq n = if h : 4 ≤ n then (tourneySol n ⟨1, by omega⟩).natAbs else 1 := by rfl

private lemma tourneyPeriodSeq_cast_eq {n : ℕ} (hn : 4 ≤ n) :
    (tourneyPeriodSeq n : ℤ) = tourneySol n ⟨1, by omega⟩ := by
  simp only [tourneyPeriodSeq_def, hn, ↓reduceDIte]
  exact Int.natAbs_of_nonneg (by have := one_le_tourneySol (by omega : 3 ≤ n) ⟨1, by omega⟩; omega)

private lemma tourneyPeriodSeq_four : tourneyPeriodSeq 4 = 4 := by
  have hsol : tourneySol 4 = ![3, 4, 2] := by
    ext i; refine eq_of_tourneyOrigMatrix_mulVec_eq ?_ i
    rw [tourneyOrigMatrix_mulVec_tourneySol]; ext r
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (finCongr (by decide : 3 = 4 - 1)),
      Fin.sum_univ_three]
    fin_cases r <;> simp [tourneyOrigRhs_apply, tourneyOrigMatrix_apply]
  simp [tourneyPeriodSeq_def, hsol]

private lemma tourneyOrigMatrix_last_col {a : ℕ} (ha : 3 ≤ a) (i : Fin (a - 1)) :
    tourneyOrigMatrix (a + 1) ⟨i.val, by have := i.isLt; omega⟩ ⟨a - 1, by omega⟩ =
      -tourneyOrigRhs a i := by
  have := i.isLt
  simp only [tourneyOrigMatrix_apply, tourneyOrigRhs_apply, show i.val ≠ a - 1 by omega,
    ↓reduceIte, show a - 1 + 1 ≠ i.val by omega]
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma tourneyPeriodSeq_rec {n : ℕ} (hn : 4 ≤ n) :
    tourneyPeriodSeq n = tourneyPeriodSeq (n - 2) + (n - 1) * tourneyPeriodSeq (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · rw [tourneyPeriodSeq_four]; simp [tourneyPeriodSeq_def]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  let x' : Fin (m + 4 - 1) → ℤ := fun i ↦ tourneySol (m + 5) ⟨i.val, by omega⟩
  have hx' : tourneyOrigMatrix (m + 4) *ᵥ x' = ((m : ℤ) + 4) • tourneyOrigRhs (m + 4) +
      (Pi.single (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) (1 : ℤ) : Fin (m + 4 - 1) → ℤ) := by
    ext i; have := i.isLt
    have hrow := congrFun (tourneyOrigMatrix_mulVec_tourneySol (m + 5)) ⟨i.val, by omega⟩
    rw [Matrix.mulVec, dotProduct, sum_fin_eq_add_last (by omega : m + 4 - 1 + 1 = m + 5 - 1)]
      at hrow
    have hhead : ∑ j : Fin (m + 4 - 1), tourneyOrigMatrix (m + 5) ⟨i.val, by omega⟩
          ⟨j.val, by omega⟩ * tourneySol (m + 5) ⟨j.val, by omega⟩ =
        (tourneyOrigMatrix (m + 4) *ᵥ x') i :=
      Finset.sum_congr rfl fun j _ ↦ by simp [tourneyOrigMatrix_apply, x']
    have hsol_l : tourneySol (m + 5) ⟨m + 4 - 1, by omega⟩ = (m : ℤ) + 3 := tourneySol_last (m + 2)
    have hrhs : tourneyOrigRhs (m + 5) ⟨i.val, by omega⟩ = tourneyOrigRhs (m + 4) i +
        (Pi.single (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) (1 : ℤ) : Fin (m + 4 - 1) → ℤ) i := by
      simp [tourneyOrigRhs_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
    rw [hhead, tourneyOrigMatrix_last_col (a := m + 4) (by omega) i, hsol_l, hrhs] at hrow
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  let y : Fin (m + 4 - 1) → ℤ := fun i ↦
    if hi : i.val = m + 2 then 1 else tourneySol (m + 3) ⟨i.val, by have := i.isLt; omega⟩
  have hy : tourneyOrigMatrix (m + 4) *ᵥ y =
      (Pi.single (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) (1 : ℤ) : Fin (m + 4 - 1) → ℤ) := by
    ext i; have := i.isLt
    by_cases hi : i.val = m + 2
    · rw [Matrix.mulVec, dotProduct, sum_fin_eq_add_last (by omega : m + 2 + 1 = m + 4 - 1),
        sum_fin_eq_add_last (by omega : m + 1 + 1 = m + 2), Finset.sum_eq_zero fun j _ ↦ by
          have := j.isLt; simp only [tourneyOrigMatrix_apply, hi]
          split_ifs <;> first | exact zero_mul _ | (exfalso; omega)]
      have hpen : tourneyOrigMatrix (m + 4) i ⟨m + 1, by omega⟩ * y ⟨m + 1, by omega⟩ =
          -((m : ℤ) + 1) := by
        simp only [y, hi, show ¬ (m + 1 = m + 2) by omega, ↓reduceDIte, tourneyOrigMatrix_apply,
          show m + 2 ≠ m + 1 by omega, ↓reduceIte]
        rw [show (⟨m + 1, by omega⟩ : Fin (m + 3 - 1)) = ⟨m + 1, by omega⟩ from rfl,
          tourneySol_last m]; simp
      rw [hpen, show tourneyOrigMatrix (m + 4) i ⟨m + 2, by omega⟩ * y ⟨m + 2, by omega⟩ =
        (m : ℤ) + 2 by simp [y, hi, tourneyOrigMatrix_apply],
        show i = ⟨m + 2, by omega⟩ from Fin.ext hi]; simp
    · rw [Pi.single_eq_of_ne (fun h ↦ hi (congrArg Fin.val h)), Matrix.mulVec, dotProduct,
        sum_fin_eq_add_last (by omega : m + 3 - 1 + 1 = m + 4 - 1)]
      have hrow2 := congrFun (tourneyOrigMatrix_mulVec_tourneySol (m + 3)) ⟨i.val, by omega⟩
      have hcast : ∑ j : Fin (m + 3 - 1), tourneyOrigMatrix (m + 4) i ⟨j.val, by omega⟩ *
          y ⟨j.val, by omega⟩ = tourneyOrigRhs (m + 3) ⟨i.val, by omega⟩ := by
        rw [← hrow2]; exact Finset.sum_congr rfl fun j _ ↦ by
          have := j.isLt; simp [y, show j.val ≠ m + 2 by omega, tourneyOrigMatrix_apply]
      have hl : tourneyOrigMatrix (m + 4) i ⟨m + 2, by omega⟩ =
          -tourneyOrigRhs (m + 3) ⟨i.val, by omega⟩ :=
        tourneyOrigMatrix_last_col (a := m + 3) (by omega) ⟨i.val, by omega⟩
      simp only [y, show m + 3 - 1 = m + 2 by omega, ↓reduceDIte, mul_one]
      rw [hcast, hl, add_neg_cancel]
  have heq_mul : tourneyOrigMatrix (m + 4) *ᵥ x' =
      tourneyOrigMatrix (m + 4) *ᵥ (((m : ℤ) + 4) • tourneySol (m + 4) + y) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, tourneyOrigMatrix_mulVec_tourneySol (m + 4), hy, hx']
  have h1 := congrArg (fun v ↦ v ⟨1, by omega⟩) (funext (eq_of_tourneyOrigMatrix_mulVec_eq heq_mul))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x'] at h1
  have hsn2 : (tourneyPeriodSeq (m + 3) : ℤ) = y ⟨1, by omega⟩ := by
    rcases m with _ | r
    · simpa [tourneyPeriodSeq_def, y] using (tourneySol_last 0).symm
    · simpa [y, show (1 : ℕ) ≠ r + 1 + 2 by omega] using
        tourneyPeriodSeq_cast_eq (show 4 ≤ r + 1 + 3 by omega)
  rw [← tourneyPeriodSeq_cast_eq (show 4 ≤ m + 5 by omega),
    ← tourneyPeriodSeq_cast_eq (show 4 ≤ m + 4 by omega), ← hsn2] at h1
  rw [show m + 5 - 2 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
  exact Int.natCast_inj.mp (by push_cast; linarith)

private lemma two_mul_factorial_le_three_mul_tourneyPeriodSeq {n : ℕ} (hn : 4 ≤ n) :
    2 * (n - 1).factorial ≤ 3 * tourneyPeriodSeq n := by
  induction n, hn using Nat.le_induction with
  | base => rw [tourneyPeriodSeq_four]; decide
  | succ n hn ih =>
    have hrec := tourneyPeriodSeq_rec (n := n + 1) (by omega); rw [Nat.add_sub_cancel] at hrec
    have hfac : (n + 1 - 1).factorial = n * (n - 1).factorial := by
      cases n with | zero => omega | succ k => simp [Nat.factorial_succ]
    rw [hfac, hrec]; nlinarith

private lemma usefulTournament_sum_outDegree_sub_one {n : ℕ} (hn : 3 ≤ n) :
    ∑ v : Fin n, ((usefulTournament n).outDegree v - 1) = n * (n - 3) / 2 := by
  have hdeg := stronglyConnected_one_le_outDegree
    (usefulTournament_isStronglyConnected hn) (by simp; omega)
  have hT : (usefulTournament n).IsTournament := usefulTournament_isOrientationOf hn
  rw [sum_outDegree_sub_one_eq (usefulTournament n) hdeg, hT.arcCount_eq_choose_two,
    Fintype.card_fin, Nat.choose_two_right]
  obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self n).two_dvd
  have hnk : n ≤ k := by zify [show 1 ≤ n by omega] at hk ⊢; nlinarith
  have hk3 : n * (n - 3) = 2 * (k - n) := by
    zify [hn, show 1 ≤ n by omega, hnk] at hk ⊢; nlinarith
  rw [hk, hk3]; omega

private lemma usefulTournament_period_ge_of_chip_sum {n : ℕ} (hn : 4 ≤ n) {c₀ : Fin n → ℕ}
    (hc : n * (n - 3) / 2 + 1 ≤ ∑ v : Fin n, c₀ v) :
    tourneyPeriodSeq n ≤ (usefulTournament n).parallelPeriod c₀ := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hsum_gt : ∑ v : Fin n, ((usefulTournament n).outDegree v - 1) < ∑ v, c₀ v := by
    rw [usefulTournament_sum_outDegree_sub_one hn3]; omega
  set f := (usefulTournament n).parallelFireCount c₀
  have hf0 : 0 < f ⟨0, by omega⟩ := stronglyConnected_forall_fireCount_pos_of_sum_gt
    (usefulTournament_isStronglyConnected hn3) c₀ hsum_gt ⟨0, by omega⟩
  have hbalZ : ∀ i : Fin (n - 1),
      ∑ j : Fin (n - 1), tourneyOrigMatrix n i j * (f ⟨j.val + 1, by omega⟩ : ℤ) =
        tourneyOrigRhs n i * (f ⟨0, by omega⟩ : ℤ) := fun i ↦ by
    have hi_lt := i.isLt
    have h1 : (f ⟨i.val + 1, by omega⟩ : ℤ) *
          ((usefulTournament n).outDegree ⟨i.val + 1, by omega⟩ : ℤ) =
        (if (usefulTournament n).Adj ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ then
          (f ⟨0, by omega⟩ : ℤ) else 0) + ∑ j : Fin (n - 1),
          if (usefulTournament n).Adj ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ then
            (f ⟨j.val + 1, by omega⟩ : ℤ) else 0 := by
      have h := congrArg (Nat.cast : ℕ → ℤ) ((usefulTournament n)
        |>.parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀ ⟨i.val + 1, by omega⟩)
      push_cast at h
      rw [Finset.sum_filter, ← Equiv.sum_comp (finCongr (show (n - 1) + 1 = n by omega)),
        Fin.sum_univ_succ] at h; exact h
    have hdiag : ((usefulTournament n).outDegree ⟨i.val + 1, by omega⟩ : ℤ) =
        if i.val = 0 then 1 else (i.val : ℤ) := by
      rw [usefulTournament_outDegree hn3]; by_cases hi0 : i.val = 0 <;> simp [hi0]
    have hadj0 : (usefulTournament n).Adj ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ ↔ i.val + 2 < n := by
      rw [usefulTournament_adj]; exact ⟨fun h ↦ by rcases h with h | h | h | h <;> dsimp at h <;>
        omega, fun _ ↦ .inr (.inr (.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))⟩
    have hterm : ∀ j : Fin (n - 1), tourneyOrigMatrix n i j * (f ⟨j.val + 1, by omega⟩ : ℤ) =
        (if j = i then (f ⟨i.val + 1, by omega⟩ : ℤ) *
            ((usefulTournament n).outDegree ⟨i.val + 1, by omega⟩ : ℤ) else 0) -
          if (usefulTournament n).Adj ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ then
            (f ⟨j.val + 1, by omega⟩ : ℤ) else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; have hnloop := (usefulTournament_isOrientationOf hn3).isLoopless.not_adj_self
          ⟨j.val + 1, by omega⟩
        simp only [tourneyOrigMatrix_apply, ↓reduceIte, hnloop, sub_zero, hdiag]; ring
      · have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        have hoff : (usefulTournament n).Adj ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ ↔
            j.val + 1 = i.val ∨ i.val + 2 ≤ j.val := by
          rw [usefulTournament_adj]
          exact ⟨fun h ↦ by rcases h with h | h | h | h <;> dsimp at h <;> omega,
            fun h ↦ h.elim (fun _ ↦ .inl (by dsimp; omega))
              fun _ ↦ .inr (.inr (.inr ⟨by dsimp; omega, by dsimp; omega⟩))⟩
        simp only [tourneyOrigMatrix_apply, hne, ↓reduceIte, hji, zero_sub, hoff]
        split_ifs <;> omega
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h1, tourneyOrigRhs_apply, hadj0]
    split_ifs <;> ring
  let x : Fin (n - 1) → ℚ := fun i ↦ (f ⟨i.val + 1, by omega⟩ : ℚ) / (f ⟨0, by omega⟩ : ℚ)
  have hf0_ne : (f ⟨0, by omega⟩ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf0.ne'
  have hx_eq : (tourneyOrigMatrix n).map (Int.cast : ℤ → ℚ) *ᵥ x =
      fun i ↦ (tourneyOrigRhs n i : ℚ) := by
    ext i; have hiQ := congrArg (Int.cast : ℤ → ℚ) (hbalZ i); push_cast at hiQ
    rw [Matrix.mulVec, dotProduct]; refine mul_right_cancel₀ hf0_ne ?_
    rw [Finset.sum_mul]; simpa [x, mul_assoc, div_mul_cancel₀ _ hf0_ne] using hiQ
  have h1 := eq_tourneySol_of_origMatrix_mulVec_eq hx_eq ⟨1, by omega⟩
  rw [show (tourneySol n ⟨1, by omega⟩ : ℚ) = (tourneyPeriodSeq n : ℚ) by
    rw [← tourneyPeriodSeq_cast_eq hn, Int.cast_natCast], div_eq_iff hf0_ne] at h1
  have hmul : f ⟨2, by omega⟩ = tourneyPeriodSeq n * f ⟨0, by omega⟩ := by exact_mod_cast h1
  exact (hmul ▸ Nat.le_mul_of_pos_right _ hf0).trans
    ((usefulTournament n).parallelFireCount_le_parallelPeriod c₀ ⟨2, by omega⟩)

/-- **Theorem 3.10** (recursive lower bound): for `4 ≤ n`, the
convergent period of `usefulTournament n` at threshold `n * (n - 3) / 2 + 1` is at least
`tourneyPeriodSeq n`. -/
theorem usefulTournament_convergentPeriod_ge {n : ℕ} (hn : 4 ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    tourneyPeriodSeq n ≤ (usefulTournament n).convergentPeriod (n * (n - 3) / 2 + 1) := by
  intro inst
  obtain ⟨c₀, hc₀, hT⟩ := (usefulTournament n).exists_convergentPeriod_witness (n * (n - 3) / 2 + 1)
  rw [← hT]; exact usefulTournament_period_ge_of_chip_sum hn hc₀

/-- **Theorem 3.10** (factorial lower bound): for `4 ≤ n`, the convergent
period of `usefulTournament n` at threshold `n * (n - 3) / 2 + 1` satisfies
`2 * (n - 1)! ≤ 3 * T_c(usefulTournament n)`. -/
theorem usefulTournament_factorial_le_convergentPeriod {n : ℕ} (hn : 4 ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    2 * (n - 1).factorial ≤ 3 * (usefulTournament n).convergentPeriod (n * (n - 3) / 2 + 1) :=
  (two_mul_factorial_le_three_mul_tourneyPeriodSeq hn).trans
    (Nat.mul_le_mul_left 3 (usefulTournament_convergentPeriod_ge hn))

/-- **Theorem 3.10** (asymptotic `= Ω((n - 1)!)`): the convergent period
of `usefulTournament n` at threshold `n * (n - 3) / 2 + 1` is `Ω((n - 1)!)`. -/
theorem usefulTournament_convergentPeriod_isOmega :
    (fun n : ℕ ↦ ((n - 1).factorial : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ if h : 1 ≤ n then
        let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        ((usefulTournament n).convergentPeriod (n * (n - 3) / 2 + 1) : ℝ) else 0) := by
  refine Asymptotics.IsBigO.of_bound (3 / 2 : ℝ) (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  simp only [show 1 ≤ n by omega, ↓reduceDIte, Real.norm_natCast]
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle : (2 : ℝ) * ((n - 1).factorial : ℝ) ≤
      3 * ((usefulTournament n).convergentPeriod (n * (n - 3) / 2 + 1) : ℝ) := by
    exact_mod_cast usefulTournament_factorial_le_convergentPeriod hn
  linarith

/-! ### 6. Concrete Period-4 Game on `K_4` (Example 3.11) -/

private lemma parallelStep_usefulTournament_four (c : Fin 4 → ℕ) :
    (usefulTournament 4).parallelStep c =
      ![(if 2 ≤ c 0 then c 0 - 2 else c 0) + (if 2 ≤ c 3 then 1 else 0),
        (if 1 ≤ c 1 then c 1 - 1 else c 1) +
          ((if 2 ≤ c 0 then 1 else 0) + (if 2 ≤ c 3 then 1 else 0)),
        (if 1 ≤ c 2 then c 2 - 1 else c 2) +
          ((if 2 ≤ c 0 then 1 else 0) + (if 1 ≤ c 1 then 1 else 0)),
        (if 2 ≤ c 3 then c 3 - 2 else c 3) + (if 1 ≤ c 2 then 1 else 0)] := by
  classical
  ext v; rw [Digraph.parallelStep_apply, usefulTournament_outDegree (n := 4) (by omega),
    Finset.sum_filter, Fin.sum_univ_four]
  fin_cases v <;> simp [usefulTournament_outDegree (n := 4) (by omega)]

/-- **Example 3.11**: on `usefulTournament 4`, the initial
configuration `![1, 0, 2, 2]` has preperiod `0`, minimal period `4 = T_4`, and periodic firing
counts `(1, 3, 4, 2)`. -/
theorem exampleTournamentK4 :
    (usefulTournament 4).parallelPreperiod ![1, 0, 2, 2] = 0 ∧
      (usefulTournament 4).parallelPeriod ![1, 0, 2, 2] = 4 ∧
      ∀ i : Fin 4, (usefulTournament 4).parallelFireCount ![1, 0, 2, 2] i = ![1, 3, 4, 2] i := by
  let c₀ : Fin 4 → ℕ := ![1, 0, 2, 2]
  have hstep := parallelStep_usefulTournament_four
  have h1 : (usefulTournament 4).parallelOrbit c₀ 1 = ![2, 1, 1, 1] := by
    rw [Digraph.parallelOrbit_succ, Digraph.parallelOrbit_zero, hstep]
    ext v; fin_cases v <;> simp [c₀]
  have h2 : (usefulTournament 4).parallelOrbit c₀ 2 = ![0, 1, 2, 2] := by
    rw [Digraph.parallelOrbit_succ, h1, hstep]; ext v; fin_cases v <;> simp
  have h3 : (usefulTournament 4).parallelOrbit c₀ 3 = ![1, 1, 2, 1] := by
    rw [Digraph.parallelOrbit_succ, h2, hstep]; ext v; fin_cases v <;> simp
  have h4 : (usefulTournament 4).parallelOrbit c₀ 4 = c₀ := by
    rw [Digraph.parallelOrbit_succ, h3, hstep]; ext v; fin_cases v <;> simp [c₀]
  have hper : ∀ t ≥ 0, (usefulTournament 4).parallelOrbit c₀ (t + 4) =
      (usefulTournament 4).parallelOrbit c₀ t :=
    fun t _ ↦ by rw [Nat.add_comm t 4, Digraph.parallelOrbit_add, h4]
  have hpre : (usefulTournament 4).parallelPreperiod c₀ = 0 :=
    Nat.eq_zero_of_le_zero ((usefulTournament 4).parallelPreperiod_le_of_periodic (by omega) hper)
  have hperiod : (usefulTournament 4).parallelPeriod c₀ = 4 := by
    refine (usefulTournament 4).parallelPeriod_eq_of_periodic (by omega) hper fun T' hT' hper' ↦ ?_
    by_contra hlt; have h0 := hper' 0 (Nat.le_refl 0)
    rw [zero_add, Digraph.parallelOrbit_zero] at h0; interval_cases T'
    · exact absurd (congrFun (h1.symm.trans h0) 0) (by simp [c₀])
    · exact absurd (congrFun (h2.symm.trans h0) 0) (by simp [c₀])
    · exact absurd (congrFun (h3.symm.trans h0) 1) (by simp [c₀])
  refine ⟨hpre, hperiod, fun i ↦ ?_⟩
  rw [Digraph.parallelFireCount_def, hperiod]; repeat rw [Digraph.parallelFireCountWindow_succ]
  rw [Digraph.parallelFireCountWindow_zero, Digraph.parallelPeriodicOrbit_zero]
  simp only [Digraph.parallelPeriodicOrbit_def]
  rw [hpre]; simp only [zero_add]
  rw [Digraph.parallelOrbit_zero, h1, h2, h3, usefulTournament_outDegree (n := 4) (by omega)]
  fin_cases i <;> simp

end Papers.arxiv_2407_15889
