module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenjiro Takazawa, "Pure Nash Equilibria in
   Weighted Congestion Games with Complementarities and Beyond", arXiv:2401.03861 (v1),
   https://arxiv.org/abs/2401.03861. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.MatroidCongestionGame
public import Papers.arxiv_2401_03861.SortedPotential

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Pure Nash Equilibria in Matroid Congestion Games with Complementarities

This module establishes pure Nash equilibrium existence theorems for finite matroid congestion
games across weighted, player-specific, unweighted complementarity, weighted complementarity, and
set-functional complementarity models from Sections 2.3, 2.4, and 3.2 of Kenjiro Takazawa, *Pure
Nash Equilibria in Weighted Congestion Games with Complementarities and Beyond*
(`arXiv:2401.03861v1`), under standard Lean axioms:

- **Section 2.3**: Pure Nash equilibrium existence for weighted matroid
  congestion games derived from set-functional matroid equilibrium via the canonical player-weight
  reduction (`weightedMatroid_exists_isPureNashEquilibrium`) and for player-specific matroid
  congestion games (`playerSpecificMatroid_exists_isPureNashEquilibrium`).
- **Section 3.2**: Pure Nash equilibrium existence for matroid congestion
  games with set-functional costs and complementarities under weakly monotone aggregation and
  aggregation-monotone resource costs
  (`SetFunctionalComplementarityGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`),
  together with the weighted complementarity reduction for
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`
  and bottleneck and `L^p` corollaries
  (`WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_bottleneck`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp_of_one_le`).
- **Section 2.4**: Pure Nash equilibrium existence for unweighted matroid
  congestion games with complementarities under Takazawa's Definition 3.1 weak monotonicity
  (`IsWeaklyMonotone G.agg`, via a finite Rosenthal-rank potential in
  `ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`, where
  cardinality-only costs allow the rank potential to decrease without `G.resourceCost_mono`),
  together with specializations via Theorem 3.3 (`exists_isPureNashEquilibrium_of_isMonotoneWrt`)
  and coordinatewise monotone aggregation (`exists_isPureNashEquilibrium_of_monotone`). Note that
  `main.tex:704-706, 774-775` refers readers to `[FLS17]` for `[FLS17]`'s distinct definition of
  weak monotonicity (not stated in `main.tex`) and uses Definition 3.1 instead.
- **Intended-domain joint non-vacuity witnesses**: Non-degenerate two-player four-resource
  rank-two uniform matroid games witnessing all hypotheses jointly, including non-monotone `g`
  with `IsMonotoneWrt` satisfied only on induced set-weights `X ↦ c_e(w(X))` and unweighted
  games violating `IsMonotoneWrt`.

## Main declarations

- `weightedMatroid_exists_isPureNashEquilibrium`,
  `playerSpecificMatroid_exists_isPureNashEquilibrium`.
- `SetFunctionalComplementarityGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`.
- `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMonotoneWrt`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_bottleneck`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp_of_one_le`.
- `ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`,
  `ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMonotoneWrt`,
  `ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_monotone`.
- `exists_nonMonotone_agg_setFunctionalComplementarityGame_pne`,
  `exists_weightedComplementarity_induced_only_isMonotoneWrt_pne`,
  `exists_weightedComplementarityCongestionGame_lp_pne`,
  `exists_complementarityCongestionGame_not_isMonotoneWrt_pne`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.03861v1`):

- `\label{THMweighted}` (Theorem 2.3, `main.tex:507-510`, `\eqref{EQreduction}`,
  `main.tex:539-553`): `weightedMatroid_exists_isPureNashEquilibrium`.
- `\label{THMps}` (Theorem 2.6, `main.tex:587-590`):
  `playerSpecificMatroid_exists_isPureNashEquilibrium`.
- `\label{THMcomple}` (Theorem 2.8 background & Takazawa Def. 3.1 form, `main.tex:700-716`,
  `main.tex:774-775`, `main.tex:826-827`):
  `ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`,
  `ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMonotoneWrt`,
  `ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_monotone`
  (`main.tex` defers `[FLS17]`'s separate condition to `[FLS17]` without stating it).
- `\label{THMPNE}` (Theorem 3.3, `main.tex:730-736`, `main.tex:829-840`, `main.tex:1058-1136`):
  `SetFunctionalComplementarityGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`.
- `\label{CORbottleneck}` (Corollary 3.4, `main.tex:851-856`):
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_bottleneck`.
- `\label{CORlp}` (Corollary 3.5, `main.tex:858-863`, `\eqref{EQlp}`):
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp`,
  `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp_of_one_le`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_03861

open scoped NNReal

/-! ### Weighted and Player-Specific Matroid Congestion Equilibrium -/

/-- Every weighted congestion game on finite player and resource sets whose strategy spaces form a
matroid strategy family possesses a pure Nash equilibrium, derived from set-functional matroid
equilibrium existence via the canonical player-weight reduction. -/
theorem weightedMatroid_exists_isPureNashEquilibrium
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : GameTheory.WeightedResourceCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S := by
  obtain ⟨S, hS⟩ :=
    (weightedToSetFunctional G).exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
      (by simpa using hmat)
  exact ⟨S, weightedToSetFunctional_isPureNashEquilibrium_iff.mp hS⟩

/-- Every player-specific congestion game on finite player and resource sets whose strategy spaces
form a matroid strategy family possesses a pure Nash equilibrium. -/
theorem playerSpecificMatroid_exists_isPureNashEquilibrium
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : GameTheory.PlayerSpecificCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S :=
  G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat

/-! ### Set-Functional and Weighted Matroid Congestion Games with Complementarities -/

namespace SetFunctionalComplementarityGame

/-- Every congestion game with set-functional costs and complementarities on finite player and
resource sets whose strategy spaces form a matroid strategy family possesses a pure Nash
equilibrium whenever its aggregation function is weakly monotone and every resource cost function
is monotonically nondecreasing with respect to the aggregation function. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hwm : IsWeaklyMonotone G.agg)
    (hmono : ∀ e, IsMonotoneWrt G.agg (G.resourceCost e)) :
    ∃ S, G.IsPureNashEquilibrium S := by
  classical
  cases nonempty_fintype N; cases nonempty_fintype E
  let Ω : Finset (N → Set E) := (Set.toFinite (Set.pi Set.univ G.strategies)).toFinset
  have hΩne : Ω.Nonempty :=
    ⟨fun i ↦ (G.strategies_nonempty i).some,
      (Set.Finite.mem_toFinset _).mpr fun i _ ↦ (G.strategies_nonempty i).some_mem⟩
  let lowerCount : (N → Set E) → ℕ := fun S ↦ (Ω.filter fun T ↦ G.potentialLt T S).card
  obtain ⟨S, hS_mem, hS_min⟩ := Ω.exists_min_image lowerCount hΩne
  have hfeas : ∀ i, S i ∈ G.strategies i :=
    fun i ↦ (Set.Finite.mem_toFinset _).mp hS_mem i (Set.mem_univ i)
  refine ⟨S, ?_⟩
  by_contra hnot
  obtain ⟨i, eStar, fStar, heStar, hfStar, hT_strat, hagg, -⟩ :=
    G.exists_local_exchange_aggLt_of_not_isPureNashEquilibrium hmat hwm hfeas hnot
  let S' : N → Set E := Function.update S i (insert fStar (S i \ {eStar}))
  have hS'_mem : S' ∈ Ω := (Set.Finite.mem_toFinset _).mpr fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa [S'] using hT_strat
    · simpa [S', hji] using hfeas j
  have hpot : G.potentialLt S' S :=
    G.potentialLt_update_of_aggLt_exchange hwm hmono heStar hfStar hagg
  have hssub : Ω.filter (fun T ↦ G.potentialLt T S') ⊂ Ω.filter (fun T ↦ G.potentialLt T S) := by
    rw [Finset.ssubset_iff_of_subset fun T hT ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hT).1, G.potentialLt_trans (Finset.mem_filter.mp hT).2 hpot⟩]
    exact ⟨S', Finset.mem_filter.mpr ⟨hS'_mem, hpot⟩,
      fun h ↦ G.potentialLt_irrefl S' (Finset.mem_filter.mp h).2⟩
  exact not_lt_of_ge (hS_min S' hS'_mem) (Finset.card_lt_card hssub)

end SetFunctionalComplementarityGame

namespace WeightedComplementarityCongestionGame

/-- Every weighted congestion game with complementarities on finite player and resource sets whose
strategy spaces form a matroid strategy family possesses a pure Nash equilibrium whenever its
aggregation function is weakly monotone and each induced set-functional cost
`X ↦ G.resourceCost e (GameTheory.totalPlayerWeight G.weight X)` is monotonically nondecreasing with
respect to the aggregation function. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : WeightedComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hwm : IsWeaklyMonotone G.agg)
    (hmono : ∀ e, IsMonotoneWrt G.agg
      (fun X : Set N ↦ G.resourceCost e (GameTheory.totalPlayerWeight G.weight X))) :
    ∃ S, G.IsPureNashEquilibrium S := by
  have hmat' : GameTheory.IsMatroidStrategyFamily G.toSetFunctional.strategies := by
    simpa using hmat
  have hwm' : IsWeaklyMonotone G.toSetFunctional.agg := by
    rw [G.toSetFunctional_def]
    exact hwm
  have hmono' : ∀ e, IsMonotoneWrt G.toSetFunctional.agg (G.toSetFunctional.resourceCost e) := by
    rw [G.toSetFunctional_def]
    exact hmono
  obtain ⟨S, hS⟩ :=
    G.toSetFunctional.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat' hwm' hmono'
  exact ⟨S, G.toSetFunctional_isPureNashEquilibrium_iff.mp hS⟩

/-- Specialization for weighted complementarity games when `G.resourceCost e` itself satisfies
`IsMonotoneWrt G.agg` globally on `ℝ≥0`. -/
theorem exists_isPureNashEquilibrium_of_isMonotoneWrt
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : WeightedComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hwm : IsWeaklyMonotone G.agg)
    (hmono : ∀ e, IsMonotoneWrt G.agg (G.resourceCost e)) :
    ∃ S, G.IsPureNashEquilibrium S := by
  refine G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat hwm fun e ↦ ?_
  rw [isMonotoneWrt_iff]
  intro X Y hXY v'
  exact isMonotoneWrt_iff.mp (hmono e) (GameTheory.totalPlayerWeight_mono G.weight hXY) v'

/-- Every weighted matroid congestion game with complementarities on finite player and resource
sets whose aggregation function is the bottleneck maximum possesses a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_bottleneck
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : WeightedComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hagg : G.agg = bottleneckAggregation G.rank) :
    ∃ S, G.IsPureNashEquilibrium S := by
  refine G.exists_isPureNashEquilibrium_of_isMonotoneWrt hmat
    (hagg ▸ isWeaklyMonotone_bottleneckAggregation) fun e ↦ ?_
  rw [hagg]
  exact isMonotoneWrt_of_monotone monotone_bottleneckAggregation (G.resourceCost_mono e)

/-- Every weighted matroid congestion game with complementarities on finite player and resource
sets whose aggregation function is the `L^p` power-sum aggregation for `0 < p` possesses a pure
Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_lp
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : WeightedComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    {p : ℝ} (hp : 0 < p)
    (hagg : G.agg = lpAggregation G.rank p) :
    ∃ S, G.IsPureNashEquilibrium S := by
  refine G.exists_isPureNashEquilibrium_of_isMonotoneWrt hmat
    (hagg ▸ isWeaklyMonotone_lpAggregation hp) fun e ↦ ?_
  rw [hagg]
  exact isMonotoneWrt_of_monotone (monotone_lpAggregation hp) (G.resourceCost_mono e)

/-- Every weighted matroid congestion game with complementarities on finite player and resource
sets whose aggregation function is the `L^p` norm aggregation for `1 ≤ p` possesses a pure Nash
equilibrium. -/
theorem exists_isPureNashEquilibrium_lp_of_one_le
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : WeightedComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    {p : ℝ} (hp : 1 ≤ p)
    (hagg : G.agg = lpAggregation G.rank p) :
    ∃ S, G.IsPureNashEquilibrium S :=
  G.exists_isPureNashEquilibrium_lp hmat (lt_of_lt_of_le zero_lt_one hp) hagg

end WeightedComplementarityCongestionGame

/-! ### Unweighted Matroid Congestion Games with Complementarities -/

private lemma sum_Icc_one_succ (f : ℕ → ℕ) (k : ℕ) :
    (∑ m ∈ Finset.Icc 1 (k + 1), f m) = (∑ m ∈ Finset.Icc 1 k, f m) + f (k + 1) := by
  have hEq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hEq, Finset.sum_insert (by simp), add_comm]

namespace ComplementarityCongestionGame

/-- Every unweighted matroid congestion game with complementarities on finite player and resource
sets whose aggregation function is weakly monotone (under `IsWeaklyMonotone`, Takazawa's
simplified weak-monotonicity condition) possesses a pure Nash equilibrium, proved via a finite
Rosenthal-rank potential over cardinality-only costs `c_e : ℕ → ℝ≥0`. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : ComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hwm : IsWeaklyMonotone G.agg) :
    ∃ S, G.IsPureNashEquilibrium S := by
  classical
  cases nonempty_fintype N; cases nonempty_fintype E
  let W : Finset ℝ≥0 :=
    (Finset.univ : Finset (E × Fin (Nat.card N + 1))).image fun p ↦ G.resourceCost p.1 p.2.1
  have hmem_W : ∀ (P : N → Set E) (e : E),
      G.resourceCost e (GameTheory.congestionLoad P e) ∈ W := fun P e ↦ by
    have hle : GameTheory.congestionLoad P e ≤ Nat.card N := by
      rw [GameTheory.congestionLoad_def, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)
    exact Finset.mem_image.mpr ⟨(e, ⟨GameTheory.congestionLoad P e, Nat.lt_succ_of_le hle⟩),
      Finset.mem_univ _, rfl⟩
  let rk : ℝ≥0 → ℕ := fun x ↦ (W.filter fun w ↦ aggLt G.agg w x).card
  have hrk_lt : ∀ {x y : ℝ≥0}, x ∈ W → aggLt G.agg x y → rk x < rk y := fun {x y} hx hxy ↦ by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset fun w hw ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hw).1, aggLt_trans (Finset.mem_filter.mp hw).2 hxy⟩]
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩,
      fun h ↦ aggLt_irrefl G.agg x (Finset.mem_filter.mp h).2⟩
  let term : (N → Set E) → E → ℕ :=
    fun P e ↦ ∑ k ∈ Finset.Icc 1 (GameTheory.congestionLoad P e), rk (G.resourceCost e k)
  let Ψ : (N → Set E) → ℕ := fun P ↦ ∑ e : E, term P e
  let Ω : Finset (N → Set E) := (Set.toFinite (Set.pi Set.univ G.strategies)).toFinset
  have hΩne : Ω.Nonempty :=
    ⟨fun i ↦ (G.strategies_nonempty i).some,
      (Set.Finite.mem_toFinset _).mpr fun i _ ↦ (G.strategies_nonempty i).some_mem⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Ω.exists_min_image Ψ hΩne
  have hfeas : ∀ i, S i ∈ G.strategies i :=
    fun i ↦ (Set.Finite.mem_toFinset _).mp hS_mem i (Set.mem_univ i)
  refine ⟨S, ?_⟩
  by_contra hnot
  have hmat_sf : GameTheory.IsMatroidStrategyFamily G.toSetFunctional.strategies := by
    simpa using hmat
  have hwm_sf : IsWeaklyMonotone G.toSetFunctional.agg := by
    rw [G.toSetFunctional_def]
    exact hwm
  have hfeas_sf : ∀ i, S i ∈ G.toSetFunctional.strategies i := fun i ↦ by simpa using hfeas i
  have hnot_sf : ¬ G.toSetFunctional.IsPureNashEquilibrium S :=
    fun h ↦ hnot (G.toSetFunctional_isPureNashEquilibrium_iff.mp h)
  obtain ⟨i, eStar, fStar, heStar, hfStar, hT_strat_sf, hagg_sf, -⟩ :=
    G.toSetFunctional.exists_local_exchange_aggLt_of_not_isPureNashEquilibrium
      hmat_sf hwm_sf hfeas_sf hnot_sf
  let T : Set E := insert fStar (S i \ {eStar})
  let S' : N → Set E := Function.update S i T
  have hT_strat : T ∈ G.strategies i := by simpa [T] using hT_strat_sf
  have hS'_mem : S' ∈ Ω := (Set.Finite.mem_toFinset _).mpr fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa [S'] using hT_strat
    · simpa [S', hji] using hfeas j
  have hf_ne_e : fStar ≠ eStar := fun h ↦ hfStar (h ▸ heStar)
  have hagg : aggLt G.agg
      (G.resourceCost fStar (GameTheory.congestionLoad S' fStar))
      (G.resourceCost eStar (GameTheory.congestionLoad S eStar)) := by
    rw [G.toSetFunctional_def] at hagg_sf
    simpa [GameTheory.congestionLoad_def, S', T] using hagg_sf
  have hload_e : GameTheory.congestionLoad S' eStar + 1 = GameTheory.congestionLoad S eStar :=
    GameTheory.congestionLoad_update_of_mem_of_notMem heStar (by simp [T, hf_ne_e.symm])
  have hload_f : GameTheory.congestionLoad S' fStar = GameTheory.congestionLoad S fStar + 1 :=
    GameTheory.congestionLoad_update_of_notMem_of_mem hfStar (Set.mem_insert _ _)
  have hterm_e :
      term S eStar =
        term S' eStar + rk (G.resourceCost eStar (GameTheory.congestionLoad S eStar)) := by
    dsimp [term]
    rw [← hload_e, sum_Icc_one_succ]
  have hterm_f :
      term S' fStar =
        term S fStar + rk (G.resourceCost fStar (GameTheory.congestionLoad S' fStar)) := by
    dsimp [term]
    rw [hload_f, sum_Icc_one_succ]
  let rest : Finset E := (Finset.univ.erase eStar).erase fStar
  have hsplit : ∀ P : N → Set E,
      Ψ P = term P fStar + term P eStar + ∑ e ∈ rest, term P e := fun P ↦ by
    dsimp [Ψ, rest]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ eStar),
      ← Finset.add_sum_erase (Finset.univ.erase eStar) _
        (Finset.mem_erase.mpr ⟨hf_ne_e, Finset.mem_univ _⟩)]
    ring
  have hrest_eq : (∑ e ∈ rest, term S' e) = ∑ e ∈ rest, term S e :=
    Finset.sum_congr rfl fun e he ↦ by
      have hef : e ≠ fStar := (Finset.mem_erase.mp he).1
      have hee : e ≠ eStar := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      have hpu : GameTheory.playersUsing S' e = GameTheory.playersUsing S e :=
        GameTheory.playersUsing_update_ne (by simp [T, hef, hee])
      simp [term, GameTheory.congestionLoad_def, hpu]
  have hrk_strict :
      rk (G.resourceCost fStar (GameTheory.congestionLoad S' fStar)) <
        rk (G.resourceCost eStar (GameTheory.congestionLoad S eStar)) :=
    hrk_lt (hmem_W S' fStar) hagg
  have hΨ_lt : Ψ S' < Ψ S := by
    rw [hsplit S', hsplit S, hrest_eq, hterm_f, hterm_e]
    omega
  exact not_lt_of_ge (hS_min S' hS'_mem) hΨ_lt

/-- Every unweighted matroid congestion game with complementarities on finite player and resource
sets whose aggregation function is weakly monotone and whose resource cost functions are
monotonically nondecreasing with respect to the aggregation function possesses a pure Nash
equilibrium via the set-functional embedding. -/
theorem exists_isPureNashEquilibrium_of_isMonotoneWrt
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : ComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hwm : IsWeaklyMonotone G.agg)
    (hmono : ∀ e, IsMonotoneWrt G.agg (G.resourceCost e)) :
    ∃ S, G.IsPureNashEquilibrium S := by
  have hmat' : GameTheory.IsMatroidStrategyFamily G.toSetFunctional.strategies := by
    simpa using hmat
  have hwm' : IsWeaklyMonotone G.toSetFunctional.agg := by
    rw [G.toSetFunctional_def]
    exact hwm
  have hmono' : ∀ e, IsMonotoneWrt G.toSetFunctional.agg (G.toSetFunctional.resourceCost e) := by
    rw [G.toSetFunctional_def]
    intro e
    rw [isMonotoneWrt_iff]
    intro X Y hXY v'
    exact isMonotoneWrt_iff.mp (hmono e) (Set.ncard_le_ncard hXY (Set.toFinite Y)) v'
  obtain ⟨S, hS⟩ :=
    G.toSetFunctional.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat' hwm' hmono'
  exact ⟨S, G.toSetFunctional_isPureNashEquilibrium_iff.mp hS⟩

/-- Specialization for unweighted matroid congestion games with complementarities under
coordinatewise monotonically nondecreasing aggregation `Monotone G.agg` (which yields both
`IsWeaklyMonotone G.agg` and `∀ e, IsMonotoneWrt G.agg (G.resourceCost e)` from
`G.resourceCost_mono`). -/
theorem exists_isPureNashEquilibrium_of_monotone
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : ComplementarityCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hm : Monotone G.agg) :
    ∃ S, G.IsPureNashEquilibrium S :=
  G.exists_isPureNashEquilibrium_of_isMonotoneWrt hmat (isWeaklyMonotone_of_monotone hm)
    fun e ↦ isMonotoneWrt_of_monotone hm (G.resourceCost_mono e)

end ComplementarityCongestionGame

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

private lemma unif24_isMatroidStrategyFamily :
    GameTheory.IsMatroidStrategyFamily
      (fun _ : Fin 2 ↦ {B : Set (Fin 4) | (Matroid.unif 2 4).IsBase B}) :=
  GameTheory.isMatroidStrategyFamily_iff.mpr ⟨fun _ ↦ Matroid.unif 2 4, fun _ ↦ rfl⟩

private lemma unif24_isBase_ncard {B : Set (Fin 4)} (hB : (Matroid.unif 2 4).IsBase B) :
    B.ncard = 2 := by
  rw [hB.ncard_eq_rank, Matroid.unif_rank_eq]
  decide

private lemma sum_fin2_appendLast {β : Type*} [AddCommMonoid β] (f : ℝ≥0 → β)
    (v' : Fin 1 → ℝ≥0) (x : ℝ≥0) :
    (∑ j : Fin 2, f (appendLast v' x j)) = f (v' 0) + f x := by
  rw [Fin.sum_univ_two,
    appendLast_apply_lt v' x 0 (by decide : (0 : Fin 2).1 < 2 - 1),
    appendLast_apply_ge v' x 1 (by decide : 2 - 1 ≤ (1 : Fin 2).1)]
  rfl

private def sqOneAgg (v : Fin 2 → ℝ≥0) : ℝ := ∑ j : Fin 2, ((v j : ℝ) - 1) ^ 2

private lemma sqOneAgg_symm : IsSymmetricAggregation sqOneAgg := by
  rw [isSymmetricAggregation_iff]
  intro v σ
  exact Equiv.sum_comp σ fun j ↦ ((v j : ℝ) - 1) ^ 2

private lemma sqOneAgg_appendLast (v' : Fin 1 → ℝ≥0) (x : ℝ≥0) :
    sqOneAgg (appendLast v' x) = ((v' 0 : ℝ) - 1) ^ 2 + ((x : ℝ) - 1) ^ 2 :=
  sum_fin2_appendLast (fun t ↦ ((t : ℝ) - 1) ^ 2) v' x

private lemma sqOneAgg_isWeaklyMonotone : IsWeaklyMonotone sqOneAgg := by
  rw [isWeaklyMonotone_iff]
  intro x y
  rcases le_total (((x : ℝ) - 1) ^ 2) (((y : ℝ) - 1) ^ 2) with hle | hle
  · exact Or.inl fun v' ↦ by rw [sqOneAgg_appendLast, sqOneAgg_appendLast]; linarith
  · exact Or.inr fun v' ↦ by rw [sqOneAgg_appendLast, sqOneAgg_appendLast]; linarith

/-- Concrete two-player four-resource rank-two uniform matroid set-functional complementarity game
whose aggregation function `g(v) = (v₀ - 1)² + (v₁ - 1)²` is weakly monotone yet not
coordinatewise monotone, while all resource costs are strictly positive, resource-distinct,
subset-monotone, and monotonically nondecreasing with respect to `g`, jointly admitting a pure
Nash equilibrium. -/
theorem exists_nonMonotone_agg_setFunctionalComplementarityGame_pne :
    ∃ (G : SetFunctionalComplementarityGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsMatroidStrategyFamily G.strategies ∧
      IsWeaklyMonotone G.agg ∧
      ¬ Monotone G.agg ∧
      (∀ e, IsMonotoneWrt G.agg (G.resourceCost e)) ∧
      (∀ e, Monotone (G.resourceCost e)) ∧
      G.resourceCost 0 ≠ G.resourceCost 1 ∧
      G.IsPureNashEquilibrium S := by
  have hnot_mono : ¬ Monotone sqOneAgg := fun hm ↦ by
    have hle : sqOneAgg (fun _ ↦ 0) ≤ sqOneAgg (fun _ ↦ 1) := hm fun _ ↦ zero_le
    dsimp [sqOneAgg] at hle
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
    norm_num at hle
  let c : Fin 4 → Set (Fin 2) → ℝ≥0 :=
    fun e X ↦ (e.1 + 1 : ℝ≥0) * ((X.ncard : ℝ≥0) ^ 2) + 1
  have hc_mono : ∀ e : Fin 4, Monotone (c e) := fun e X Y hXY ↦ by
    have hcard : (X.ncard : ℝ≥0) ≤ (Y.ncard : ℝ≥0) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hXY (Set.toFinite Y))
    have hsq : (X.ncard : ℝ≥0) ^ 2 ≤ (Y.ncard : ℝ≥0) ^ 2 :=
      pow_le_pow_left' hcard 2
    exact add_le_add_left (mul_le_mul_of_nonneg_left hsq zero_le) 1
  have hc_ge_one : ∀ (e : Fin 4) (X : Set (Fin 2)), (1 : ℝ) ≤ (c e X : ℝ) := fun e X ↦ by
    have h1 : (1 : ℝ≥0) ≤ c e X := le_add_self
    exact_mod_cast h1
  have hc_wrt : ∀ e : Fin 4, IsMonotoneWrt sqOneAgg (c e) := fun e ↦ by
    rw [isMonotoneWrt_iff]
    intro X Y hXY v'
    rw [sqOneAgg_appendLast, sqOneAgg_appendLast]
    have h1 : (1 : ℝ) ≤ (c e X : ℝ) := hc_ge_one e X
    have h2 : (c e X : ℝ) ≤ (c e Y : ℝ) := NNReal.coe_le_coe.mpr (hc_mono e hXY)
    nlinarith
  have hmat := unif24_isMatroidStrategyFamily
  let G : SetFunctionalComplementarityGame (Fin 2) (Fin 4) :=
    { rank := 2
      rank_pos := by decide
      strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B}
      strategies_nonempty := hmat.strategies_nonempty
      strategies_card := fun _ _ hB ↦ unif24_isBase_ncard hB
      resourceCost := c
      agg := sqOneAgg
      agg_symm := sqOneAgg_symm }
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    hmat sqOneAgg_isWeaklyMonotone hc_wrt
  refine ⟨G, S, hmat, sqOneAgg_isWeaklyMonotone, hnot_mono, hc_wrt, hc_mono, fun hEq ↦ ?_, hS⟩
  have hval := congr_arg (fun f : Set (Fin 2) → ℝ≥0 ↦ f {0}) hEq
  simp [G, c] at hval

/-- Concrete two-player four-resource rank-two uniform matroid weighted complementarity congestion
game with distinct positive player weights, distinct strictly increasing resource costs, and
Euclidean `L^2` norm aggregation admitting a pure Nash equilibrium. -/
theorem exists_weightedComplementarityCongestionGame_lp_pne :
    ∃ (G : WeightedComplementarityCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsMatroidStrategyFamily G.strategies ∧
      G.weight 0 ≠ G.weight 1 ∧
      G.resourceCost 0 ≠ G.resourceCost 1 ∧
      G.agg = lpAggregation G.rank 2 ∧
      G.IsPureNashEquilibrium S := by
  have hmat := unif24_isMatroidStrategyFamily
  let G : WeightedComplementarityCongestionGame (Fin 2) (Fin 4) :=
    { rank := 2
      rank_pos := by decide
      strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B}
      strategies_nonempty := hmat.strategies_nonempty
      strategies_card := fun _ _ hB ↦ unif24_isBase_ncard hB
      weight := ![1, 2]
      resourceCost := fun e x ↦ (e.1 + 1 : ℝ≥0) * x + 1
      resourceCost_mono := fun _ _ _ hxy ↦
        add_le_add_left (mul_le_mul_of_nonneg_left hxy zero_le) 1
      agg := lpAggregation 2 2
      agg_symm := isSymmetricAggregation_lpAggregation }
  obtain ⟨S, hS⟩ :=
    G.exists_isPureNashEquilibrium_lp_of_one_le hmat (by norm_num : (1 : ℝ) ≤ 2) rfl
  refine ⟨G, S, hmat, by simp [G], fun hEq ↦ ?_, rfl, hS⟩
  have hval := congr_fun hEq 1
  simp [G] at hval

/-- Concrete two-player four-resource rank-two uniform matroid unweighted complementarity
congestion game whose aggregation function `g(v) = -(v₀ + v₁)` is weakly monotone while monotone
resource costs reverse `≼_g` (`¬ ∀ e, IsMonotoneWrt G.agg (G.resourceCost e)`), jointly
admitting a pure Nash equilibrium. -/
theorem exists_complementarityCongestionGame_not_isMonotoneWrt_pne :
    ∃ (G : ComplementarityCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsMatroidStrategyFamily G.strategies ∧
      IsWeaklyMonotone G.agg ∧
      ¬ Monotone G.agg ∧
      ¬ (∀ e, IsMonotoneWrt G.agg (G.resourceCost e)) ∧
      G.IsPureNashEquilibrium S := by
  let g : (Fin 2 → ℝ≥0) → ℝ := fun v ↦ -∑ j : Fin 2, (v j : ℝ)
  have hsym : IsSymmetricAggregation g := by
    rw [isSymmetricAggregation_iff]
    intro v σ
    dsimp [g]
    rw [Equiv.sum_comp σ fun j ↦ (v j : ℝ)]
  have hg_append : ∀ (v' : Fin 1 → ℝ≥0) (x : ℝ≥0),
      g (appendLast v' x) = -((v' 0 : ℝ) + (x : ℝ)) := fun v' x ↦ by
    dsimp [g]
    rw [sum_fin2_appendLast (fun t : ℝ≥0 ↦ (t : ℝ)) v' x]
  have hwm : IsWeaklyMonotone g := by
    rw [isWeaklyMonotone_iff]
    intro x y
    rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
    · exact Or.inr fun v' ↦ by rw [hg_append, hg_append]; linarith
    · exact Or.inl fun v' ↦ by rw [hg_append, hg_append]; linarith
  have hnot_mono : ¬ Monotone g := fun hm ↦ by
    have hle : g (fun _ ↦ 0) ≤ g (fun _ ↦ 1) := hm fun _ ↦ zero_le
    dsimp [g] at hle
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
    norm_num at hle
  have hmat := unif24_isMatroidStrategyFamily
  let G : ComplementarityCongestionGame (Fin 2) (Fin 4) :=
    { rank := 2
      rank_pos := by decide
      strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B}
      strategies_nonempty := hmat.strategies_nonempty
      strategies_card := fun _ _ hB ↦ unif24_isBase_ncard hB
      resourceCost := fun e k ↦ (e.1 + 1 : ℝ≥0) * (k : ℝ≥0)
      resourceCost_mono := fun _ _ _ hkl ↦
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkl) zero_le
      agg := g
      agg_symm := hsym }
  have hnot_wrt : ¬ ∀ e, IsMonotoneWrt G.agg (G.resourceCost e) := fun hall ↦ by
    have h01 : G.agg (appendLast (fun _ ↦ 0) (G.resourceCost 0 0)) ≤
        G.agg (appendLast (fun _ ↦ 0) (G.resourceCost 0 1)) :=
      isMonotoneWrt_iff.mp (hall 0) (Nat.zero_le 1) (fun _ ↦ 0)
    dsimp [G] at h01
    rw [hg_append, hg_append] at h01
    norm_num at h01
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat hwm
  exact ⟨G, S, hmat, hwm, hnot_mono, hnot_wrt, hS⟩

/-- Concrete two-player four-resource rank-two uniform matroid weighted complementarity game
whose induced set-functional costs `X ↦ G.resourceCost e (totalPlayerWeight G.weight X)` are
monotonically nondecreasing with respect to `G.agg` while `G.resourceCost e` fails
`IsMonotoneWrt G.agg` globally on `ℝ≥0` (showing the induced-cost formulation is strictly
more general than global `IsMonotoneWrt`). -/
theorem exists_weightedComplementarity_induced_only_isMonotoneWrt_pne :
    ∃ (G : WeightedComplementarityCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsMatroidStrategyFamily G.strategies ∧
      IsWeaklyMonotone G.agg ∧
      (∀ e, IsMonotoneWrt G.agg
        (fun X : Set (Fin 2) ↦ G.resourceCost e (GameTheory.totalPlayerWeight G.weight X))) ∧
      ¬ (∀ e, IsMonotoneWrt G.agg (G.resourceCost e)) ∧
      G.IsPureNashEquilibrium S := by
  have hmat := unif24_isMatroidStrategyFamily
  let G : WeightedComplementarityCongestionGame (Fin 2) (Fin 4) :=
    { rank := 2
      rank_pos := by decide
      strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B}
      strategies_nonempty := hmat.strategies_nonempty
      strategies_card := fun _ _ hB ↦ unif24_isBase_ncard hB
      weight := fun _ ↦ 2
      resourceCost := fun _ x ↦ x
      resourceCost_mono := fun _ _ _ hxy ↦ hxy
      agg := sqOneAgg
      agg_symm := sqOneAgg_symm }
  have hind : ∀ e, IsMonotoneWrt G.agg
      (fun X : Set (Fin 2) ↦ G.resourceCost e (GameTheory.totalPlayerWeight G.weight X)) := by
    intro e; rw [isMonotoneWrt_iff]; intro X Y hXY v'
    dsimp [G]; rw [sqOneAgg_appendLast, sqOneAgg_appendLast]
    have hcard_le : (X.ncard : ℝ) ≤ (Y.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hXY (Set.toFinite Y))
    have hwt : ∀ Z : Set (Fin 2),
        (GameTheory.totalPlayerWeight (fun _ : Fin 2 ↦ (2 : ℝ≥0)) Z : ℝ) = 2 * (Z.ncard : ℝ) :=
      fun Z ↦ by
        have hZ : Z.Finite := Set.toFinite Z
        rw [GameTheory.totalPlayerWeight_def, finsum_mem_eq_finite_toFinset_sum _ hZ,
          Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card Z hZ]
        push_cast; ring
    rw [hwt X, hwt Y]
    rcases eq_or_lt_of_le (Nat.zero_le X.ncard) with h0 | hpos
    · have hX0 : X.ncard = 0 := by omega
      rw [hX0]; simp only [Nat.cast_zero, mul_zero]; norm_num
      rcases eq_or_lt_of_le (Nat.zero_le Y.ncard) with hY0 | hYpos
      · have hY0' : Y.ncard = 0 := by omega
        rw [hY0']; simp
      · have h1le : (1 : ℝ) ≤ (Y.ncard : ℝ) := Nat.one_le_cast.mpr hYpos
        have h2 : (1 : ℝ) ≤ 2 * (Y.ncard : ℝ) - 1 := by linarith
        exact h2.trans (le_abs_self _)
    · have h1leX : (1 : ℝ) ≤ (X.ncard : ℝ) := Nat.one_le_cast.mpr hpos
      have hpow : (2 * (X.ncard : ℝ) - 1) ^ 2 ≤ (2 * (Y.ncard : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hnot_glob : ¬ ∀ e, IsMonotoneWrt G.agg (G.resourceCost e) := fun hall ↦ by
    have h01 := isMonotoneWrt_iff.mp (hall 0) (by norm_num : (0 : ℝ≥0) ≤ 1) (fun _ ↦ 0)
    dsimp [G] at h01; rw [sqOneAgg_appendLast, sqOneAgg_appendLast] at h01; norm_num at h01
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    hmat sqOneAgg_isWeaklyMonotone hind
  exact ⟨G, S, hmat, sqOneAgg_isWeaklyMonotone, hind, hnot_glob, hS⟩

end Papers.arxiv_2401_03861
