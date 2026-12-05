module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Defs.Unbundled
public import Papers.arxiv_2411_02898.Exploration
public import Papers.arxiv_2411_02898.Model

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2411_02898.ExplorationLaw
import Papers.arxiv_2411_02898.ExplorationTails
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Stochastic Domination, Homogeneous Erdős–Rényi Bridge, and Subcritical Component Bounds

This module establishes four foundational components under standard Lean axioms:

1. **Edge-probability monotonicity of `SimpleGraph.inhomogeneousRandomMeasure`**: stochastic
   domination on upward-closed (`IsUpperSet`) and downward-closed (`IsLowerSet`) graph events,
   monotonicity of `componentSize` and `largestComponentSize`, and monotonicity of `P.measure` in
   the base edge-probability scale.
2. **Graph invariants under `SimpleGraph.comap` and the homogeneous Erdős–Rényi bridge**:
   invariance of `Connected`, `componentSize`, `largestComponentSize`, and
   `secondLargestComponentSize` under vertex equivalences, together with the 1-type model
   `homogeneousParams` and pushforward law identity to `G(Fin n, clampedProb (p n))`.
3. **Subcritical optional-stopping expectation and exponential component tail**: finite-mean
   bound on the exploration stopping time and cluster size, positivity of `subcriticalAlpha`,
   single-vertex exponential tail bound, and the subcritical upper tail `thm_subcritical`.
4. **Subcritical phase-transition theorems**: unconditional `O(log n)` largest-component high
   probability bounds for general connected-type inhomogeneous models (`P.perronRoot * lam < 1`,
   including `P.perronRoot = 0`) and for the homogeneous Erdős–Rényi model `G(Fin n, c / n)` with
   `0 < c < 1`.

## Main declarations

* `inhomogeneousRandomMeasure_real_mono_of_isUpperSet`,
  `inhomogeneousRandomMeasure_mono_of_isUpperSet`,
  `inhomogeneousRandomMeasure_real_antitone_of_isLowerSet`,
  `componentSize_mono`, `largestComponentSize_mono`, `isUpperSet_largestComponentSize_ge`,
  `clampedProb_mono`, `GraphModelParams.edgeProb_mono`,
  `GraphModelParams.measure_real_mono_of_isUpperSet`, `measure_real_largestComponentSize_ge_mono`.
* `connected_comap_iff`, `reachable_comap_iff`, `componentSize_comap`,
  `largestComponentSize_comap`, `secondLargestComponentSize_comap`.
* `homogeneousParams`, `isConnectedCollapsed_homogeneousParams`, `perronVec_homogeneousParams`,
  `perronRoot_homogeneousParams`, `uMin_homogeneousParams`, `bVec_homogeneousParams`,
  `bMin_homogeneousParams`, `homogeneousVertexEquiv`, `homogeneousGraphEquiv`,
  `homogeneousParams_measure_eq_binomialRandom`, `homogeneousParams_measure_map_comap`,
  `binomialRandom_map_comap_homogeneousVertexEquiv`, `whp_binomialRandom_iff_homogeneousParams`.
* `integral_upperStopTime_singleton_le`, `integral_componentSize_le`, `subcriticalAlpha`,
  `subcriticalAlpha_def`, `subcriticalAlpha_pos`, `prob_componentSize_ge_le`, `thm_subcritical`,
  `thm_subcritical_exists_componentSize`.
* `main_thm_component_subcritical`, `erdos_renyi_largestComponentSize_subcritical`,
  `erdos_renyi_component_subcritical`.

## Source correspondence

Corresponds to `MultiGraph.tex`:
* Section 1, Erdős–Rényi subcritical phase transition (`MultiGraph.tex:112-115`):
  `homogeneousParams`, `homogeneousParams_measure_map_comap`, `erdos_renyi_component_subcritical`,
  `erdos_renyi_largestComponentSize_subcritical`.
* Section 1, `\label{main thm: component}` (i) (`MultiGraph.tex:217-221`) and stochastic
  monotonicity for `\label{bollobas thm}` (i): `inhomogeneousRandomMeasure_real_mono_of_isUpperSet`,
  `measure_real_largestComponentSize_ge_mono`, `main_thm_component_subcritical`.
* Section 3.1 (`MultiGraph.tex:534-591`), optional-stopping expectation bound and
  `\label{thm: subcritical}`: `integral_upperStopTime_singleton_le`,
  `integral_componentSize_le`, `subcriticalAlpha`, `subcriticalAlpha_pos`,
  `prob_componentSize_ge_le`, `thm_subcritical`, `thm_subcritical_exists_componentSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Edge-Probability Monotonicity of `inhomogeneousRandomMeasure` -/

section Monotonicity

private lemma inhomogeneousRandomMeasure_real_eq_sum_filter {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (A : Set (SimpleGraph V)) [DecidablePred (· ∈ A)] :
    (SimpleGraph.inhomogeneousRandomMeasure V p).real A =
      ∑ G ∈ Finset.univ.filter (· ∈ A), SimpleGraph.inhomogeneousWeight p G := by
  let S : Finset (SimpleGraph V) := Finset.univ.filter (· ∈ A)
  have hset : A = (S : Set (SimpleGraph V)) := by ext G; simp [S]
  nth_rw 1 [hset]
  rw [measureReal_def, SimpleGraph.inhomogeneousRandomMeasure_apply_finset,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun G _ ↦
    ENNReal.toReal_ofReal (SimpleGraph.inhomogeneousWeight_nonneg p G)

private lemma single_edge_inhomogeneousRandomMeasure_real_mono {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) {e₀ : Sym2 V} (he₀ : ¬ e₀.IsDiag)
    {r₁ r₂ : unitInterval} (hr : r₁ ≤ r₂) {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    (SimpleGraph.inhomogeneousRandomMeasure V (Function.update p e₀ r₁)).real A ≤
      (SimpleGraph.inhomogeneousRandomMeasure V (Function.update p e₀ r₂)).real A := by
  classical
  let E' : Finset (Sym2 V) := (SimpleGraph.nonDiagSym2Finset V).erase e₀
  let W : SimpleGraph V → ℝ := fun G ↦
    ∏ e ∈ E', if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ)
  have hW_nn : ∀ G, 0 ≤ W G := fun G ↦ Finset.prod_nonneg fun e _ ↦ by
    split_ifs
    · exact (p e).2.1
    · exact sub_nonneg.mpr (p e).2.2
  have he₀_mem : e₀ ∈ SimpleGraph.nonDiagSym2Finset V :=
    SimpleGraph.mem_nonDiagSym2Finset_iff.mpr he₀
  have hweight : ∀ (r : unitInterval) (G : SimpleGraph V),
      SimpleGraph.inhomogeneousWeight (Function.update p e₀ r) G =
        (if e₀ ∈ G.edgeSet then (r : ℝ) else 1 - (r : ℝ)) * W G := fun r G ↦ by
    rw [SimpleGraph.inhomogeneousWeight_def, ← Finset.insert_erase he₀_mem,
      Finset.prod_insert (Finset.notMem_erase _ _), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun e he ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  let SA : Finset (SimpleGraph V) := Finset.univ.filter (· ∈ A)
  let SA_in : Finset (SimpleGraph V) := SA.filter (e₀ ∈ ·.edgeSet)
  let SA_out : Finset (SimpleGraph V) := SA.filter (e₀ ∉ ·.edgeSet)
  have heval : ∀ r : unitInterval,
      (SimpleGraph.inhomogeneousRandomMeasure V (Function.update p e₀ r)).real A =
        (∑ G ∈ SA_out, W G) + (r : ℝ) * ((∑ G ∈ SA_in, W G) - (∑ G ∈ SA_out, W G)) := fun r ↦ by
    rw [inhomogeneousRandomMeasure_real_eq_sum_filter,
      ← Finset.sum_filter_add_sum_filter_not SA (fun G : SimpleGraph V ↦ e₀ ∈ G.edgeSet)]
    have hin : ∑ G ∈ SA_in, SimpleGraph.inhomogeneousWeight (Function.update p e₀ r) G =
        (r : ℝ) * ∑ G ∈ SA_in, W G := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun G hG ↦ by
        rw [hweight, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hG).2 h]
    have hout : ∑ G ∈ SA_out, SimpleGraph.inhomogeneousWeight (Function.update p e₀ r) G =
        (1 - (r : ℝ)) * ∑ G ∈ SA_out, W G := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun G hG ↦ by
        rw [hweight, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hG).2]
    change ∑ G ∈ SA_in, SimpleGraph.inhomogeneousWeight (Function.update p e₀ r) G +
        ∑ G ∈ SA_out, SimpleGraph.inhomogeneousWeight (Function.update p e₀ r) G = _
    rw [hin, hout]; ring
  let ins : SimpleGraph V → SimpleGraph V := fun G ↦ G ⊔ SimpleGraph.fromEdgeSet {e₀}
  have he₀_from : (SimpleGraph.fromEdgeSet ({e₀} : Set (Sym2 V))).edgeSet = {e₀} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ he₀⟩⟩
  have hins_edge : ∀ (G : SimpleGraph V) (e : Sym2 V),
      e ∈ (ins G).edgeSet ↔ e ∈ G.edgeSet ∨ e = e₀ := fun G e ↦ by
    simp [ins, SimpleGraph.edgeSet_sup, he₀_from, or_comm]
  have hins_W : ∀ G, W (ins G) = W G := fun G ↦
    Finset.prod_congr rfl fun e he ↦ by
      have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
      by_cases heG : e ∈ G.edgeSet <;> simp [hins_edge, heG, hne]
  have hins_inj : Set.InjOn ins (SA_out : Set (SimpleGraph V)) := by
    intro G₁ h₁ G₂ h₂ heq
    have h₁_out : e₀ ∉ G₁.edgeSet := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have h₂_out : e₀ ∉ G₂.edgeSet := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    rw [← SimpleGraph.edgeSet_inj]; ext e
    by_cases hee₀ : e = e₀
    · subst hee₀; simp [h₁_out, h₂_out]
    · have hiff := Set.ext_iff.mp (congrArg SimpleGraph.edgeSet heq) e
      simpa [hins_edge, hee₀] using hiff
  have hins_maps : SA_out.image ins ⊆ SA_in := by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    have hGA : G ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact hA (le_sup_left : G ≤ ins G) hGA
    · rw [hins_edge]; exact Or.inr rfl
  have hsum_le : ∑ G ∈ SA_out, W G ≤ ∑ H ∈ SA_in, W H := by
    calc ∑ G ∈ SA_out, W G
        = ∑ G ∈ SA_out, W (ins G) := Finset.sum_congr rfl fun G _ ↦ (hins_W G).symm
      _ = ∑ H ∈ SA_out.image ins, W H := (Finset.sum_image fun _ h₁ _ h₂ h ↦ hins_inj h₁ h₂ h).symm
      _ ≤ ∑ H ∈ SA_in, W H := Finset.sum_le_sum_of_subset_of_nonneg hins_maps fun H _ _ ↦ hW_nn H
  rw [heval r₁, heval r₂]
  have hr_real : (r₁ : ℝ) ≤ (r₂ : ℝ) := hr
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr_real (sub_nonneg.mpr hsum_le))

private lemma inhomogeneousRandomMeasure_real_mono_aux {V : Type*} [Fintype V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) (S : Finset (Sym2 V)) :
    ∀ {p q : Sym2 V → unitInterval}, (∀ e, ¬ e.IsDiag → p e ≤ q e) →
      (∀ e, ¬ e.IsDiag → e ∉ S → p e = q e) →
      (SimpleGraph.inhomogeneousRandomMeasure V p).real A ≤
        (SimpleGraph.inhomogeneousRandomMeasure V q).real A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro p q _ hS
    rw [inhomogeneousRandomMeasure_real_eq_sum_filter,
      inhomogeneousRandomMeasure_real_eq_sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun G _ ↦ ?_)
    rw [SimpleGraph.inhomogeneousWeight_def, SimpleGraph.inhomogeneousWeight_def]
    exact Finset.prod_congr rfl fun e he ↦ by
      rw [hS e (SimpleGraph.mem_nonDiagSym2Finset_iff.mp he) (Finset.notMem_empty e)]
  | insert e₀ S' he₀S' ih =>
    intro p q hpq hS
    by_cases hdiag : e₀.IsDiag
    · exact ih hpq fun e hnd heS' ↦
        hS e hnd fun hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hnd (h ▸ hdiag)) heS'
    · let p' : Sym2 V → unitInterval := Function.update p e₀ (q e₀)
      have hp_eq : p = Function.update p e₀ (p e₀) := (Function.update_eq_self e₀ p).symm
      have hstep : (SimpleGraph.inhomogeneousRandomMeasure V p).real A ≤
          (SimpleGraph.inhomogeneousRandomMeasure V p').real A := by
        conv_lhs => rw [hp_eq]
        exact single_edge_inhomogeneousRandomMeasure_real_mono p hdiag (hpq e₀ hdiag) hA
      have hp'q : ∀ e, ¬ e.IsDiag → p' e ≤ q e := fun e hnd ↦ by
        by_cases he : e = e₀
        · subst he; simp [p']
        · simpa [p', he] using hpq e hnd
      have hp'S' : ∀ e, ¬ e.IsDiag → e ∉ S' → p' e = q e := fun e hnd heS' ↦ by
        by_cases he : e = e₀
        · subst he; simp [p']
        · simpa [p', he] using hS e hnd (by simp [he, heS'])
      exact hstep.trans (ih hp'q hp'S')

/-- Edge-probability monotonicity of `SimpleGraph.inhomogeneousRandomMeasure` (real-valued
probability form) on upward-closed graph properties `IsUpperSet A`. -/
theorem inhomogeneousRandomMeasure_real_mono_of_isUpperSet {V : Type*} [Fintype V]
    {p q : Sym2 V → unitInterval} (hpq : ∀ e, ¬ e.IsDiag → p e ≤ q e)
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).real A ≤
      (SimpleGraph.inhomogeneousRandomMeasure V q).real A := by
  classical
  exact inhomogeneousRandomMeasure_real_mono_aux hA Finset.univ hpq
    fun e _ h ↦ False.elim (h (Finset.mem_univ e))

/-- Edge-probability monotonicity of `SimpleGraph.inhomogeneousRandomMeasure` (`ℝ≥0∞` form) on
upward-closed graph properties `IsUpperSet A`. -/
theorem inhomogeneousRandomMeasure_mono_of_isUpperSet {V : Type*} [Fintype V]
    {p q : Sym2 V → unitInterval} (hpq : ∀ e, ¬ e.IsDiag → p e ≤ q e)
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    SimpleGraph.inhomogeneousRandomMeasure V p A ≤
      SimpleGraph.inhomogeneousRandomMeasure V q A := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (SimpleGraph.inhomogeneousRandomMeasure V p) A),
    ← ENNReal.ofReal_toReal (measure_ne_top (SimpleGraph.inhomogeneousRandomMeasure V q) A)]
  exact ENNReal.ofReal_le_ofReal (inhomogeneousRandomMeasure_real_mono_of_isUpperSet hpq hA)

/-- Edge-probability antitonicity of `SimpleGraph.inhomogeneousRandomMeasure` on downward-closed
graph properties `IsLowerSet A`. -/
theorem inhomogeneousRandomMeasure_real_antitone_of_isLowerSet {V : Type*} [Fintype V]
    {p q : Sym2 V → unitInterval} (hpq : ∀ e, ¬ e.IsDiag → p e ≤ q e)
    {A : Set (SimpleGraph V)} (hA : IsLowerSet A) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real A ≤
      (SimpleGraph.inhomogeneousRandomMeasure V p).real A := by
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  have h1 := measureReal_add_measureReal_compl
    (μ := SimpleGraph.inhomogeneousRandomMeasure V p) hmA
  have h2 := measureReal_add_measureReal_compl
    (μ := SimpleGraph.inhomogeneousRandomMeasure V q) hmA
  have huniv_p : (SimpleGraph.inhomogeneousRandomMeasure V p).real Set.univ = 1 := by
    simp [Measure.real]
  have huniv_q : (SimpleGraph.inhomogeneousRandomMeasure V q).real Set.univ = 1 := by
    simp [Measure.real]
  linarith [inhomogeneousRandomMeasure_real_mono_of_isUpperSet hpq hA.compl]

/-- Monotonicity of `componentSize G x` with respect to the subgraph order `G₁ ≤ G₂`. -/
theorem componentSize_mono {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (x : V) : componentSize G₁ x ≤ componentSize G₂ x := by
  rw [componentSize_def, componentSize_def]
  refine Set.ncard_le_ncard (fun y hy ↦ ?_) (Set.toFinite _)
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hy ⊢
  exact hy.mono h

/-- Monotonicity of `largestComponentSize G` with respect to the subgraph order `G₁ ≤ G₂`. -/
theorem largestComponentSize_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) : largestComponentSize G₁ ≤ largestComponentSize G₂ :=
  (largestComponentSize_le_iff G₁ (largestComponentSize G₂)).mpr fun x ↦
    (componentSize_mono h x).trans (componentSize_le_largestComponentSize G₂ x)

/-- Having largest component size at least `k` is an upward-closed (`IsUpperSet`) graph event. -/
theorem isUpperSet_largestComponentSize_ge {V : Type*} [Fintype V] (k : ℕ) :
    IsUpperSet {G : SimpleGraph V | k ≤ largestComponentSize G} :=
  fun _ _ hle hk ↦ hk.trans (largestComponentSize_mono hle)

/-- Clamping `clampedProb : ℝ → unitInterval` is monotone on `ℝ`. -/
theorem clampedProb_mono : Monotone clampedProb := fun _ _ h ↦ by
  change (clampedProb _ : ℝ) ≤ (clampedProb _ : ℝ)
  rw [clampedProb_def, clampedProb_def]
  exact max_le_max le_rfl (min_le_min_right 1 h)

/-- Edge probabilities `P.edgeProb p n e` are monotone in the base probability parameter `p : ℝ`. -/
theorem GraphModelParams.edgeProb_mono (P : GraphModelParams) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    (n : ℕ) (e : Sym2 (P.Vertex n)) : P.edgeProb p₁ n e ≤ P.edgeProb p₂ n e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [P.edgeProb_mk, P.edgeProb_mk]
    exact clampedProb_mono (mul_le_mul_of_nonneg_left hp (P.hc_nonneg u.type v.type))

/-- Monotonicity of `(P.measure p n).real A` on upward-closed events when `p₁ n ≤ p₂ n`. -/
theorem GraphModelParams.measure_real_mono_of_isUpperSet (P : GraphModelParams)
    {p₁ p₂ : ℕ → ℝ} {n : ℕ} (hp : p₁ n ≤ p₂ n) {A : Set (SimpleGraph (P.Vertex n))}
    (hA : IsUpperSet A) : (P.measure p₁ n).real A ≤ (P.measure p₂ n).real A := by
  rw [P.measure_def, P.measure_def]
  exact inhomogeneousRandomMeasure_real_mono_of_isUpperSet
    (fun e _ ↦ P.edgeProb_mono hp n e) hA

/-- Monotonicity of the upper tail `{G | k ≤ largestComponentSize G}` under `P.measure` with
respect to the base edge-probability scale. -/
theorem measure_real_largestComponentSize_ge_mono (P : GraphModelParams) {p₁ p₂ : ℝ}
    (hp : p₁ ≤ p₂) (n k : ℕ) :
    (P.measure (fun _ ↦ p₁) n).real {G | k ≤ largestComponentSize G} ≤
      (P.measure (fun _ ↦ p₂) n).real {G | k ≤ largestComponentSize G} :=
  P.measure_real_mono_of_isUpperSet hp (isUpperSet_largestComponentSize_ge k)

end Monotonicity

/-! ### 2. Graph Invariants under `SimpleGraph.comap` & Homogeneous Erdős–Rényi Bridge -/

section HomogeneousBridge

/-- Graph connectivity is preserved under `SimpleGraph.comap φ` along any equivalence `φ : V ≃ W`.
-/
theorem connected_comap_iff {V W : Type*} (φ : V ≃ W) (G : SimpleGraph W) :
    (G.comap φ).Connected ↔ G.Connected :=
  (SimpleGraph.Iso.comap φ G).connected_iff

/-- Vertex reachability under `SimpleGraph.comap φ` for an equivalence `φ : V ≃ W`. -/
theorem reachable_comap_iff {V W : Type*} (φ : V ≃ W) (G : SimpleGraph W) (x y : V) :
    (G.comap φ).Reachable x y ↔ G.Reachable (φ x) (φ y) := by
  let e : G.comap φ ≃g G := SimpleGraph.Iso.comap φ G
  have hmk := (e.connectedComponentEquiv).injective.eq_iff
    (a := (G.comap φ).connectedComponentMk x) (b := (G.comap φ).connectedComponentMk y)
  simpa [SimpleGraph.ConnectedComponent.eq, e] using hmk.symm

/-- Component size is preserved under `SimpleGraph.comap φ` for an equivalence `φ : V ≃ W`. -/
@[simp]
theorem componentSize_comap {V W : Type*} (φ : V ≃ W) (G : SimpleGraph W) (x : V) :
    componentSize (G.comap φ) x = componentSize G (φ x) := by
  rw [componentSize_def, componentSize_def]
  have hsupp : ((G.comap φ).connectedComponentMk x).supp =
      φ.symm '' (G.connectedComponentMk (φ x)).supp := by
    ext y
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      reachable_comap_iff, Set.mem_image]
    exact ⟨fun h ↦ ⟨φ y, h, φ.symm_apply_apply y⟩,
      by rintro ⟨z, hz, rfl⟩; simpa [φ.apply_symm_apply] using hz⟩
  rw [hsupp, Set.ncard_image_of_injective _ φ.symm.injective]

/-- Largest component size is preserved under `SimpleGraph.comap φ` for `φ : V ≃ W`. -/
@[simp]
theorem largestComponentSize_comap {V W : Type*} [Fintype V] [Fintype W] (φ : V ≃ W)
    (G : SimpleGraph W) : largestComponentSize (G.comap φ) = largestComponentSize G := by
  refine le_antisymm ?_ ?_
  · rw [largestComponentSize_le_iff]
    intro x
    rw [componentSize_comap]
    exact componentSize_le_largestComponentSize G (φ x)
  · rw [largestComponentSize_le_iff]
    intro y
    have hy : componentSize G y = componentSize (G.comap φ) (φ.symm y) := by
      rw [componentSize_comap, φ.apply_symm_apply]
    rw [hy]
    exact componentSize_le_largestComponentSize (G.comap φ) (φ.symm y)

/-- Second-largest component size is preserved under `SimpleGraph.comap φ` for `φ : V ≃ W`. -/
@[simp]
theorem secondLargestComponentSize_comap {V W : Type*} [Fintype V] [Fintype W] (φ : V ≃ W)
    (G : SimpleGraph W) :
    secondLargestComponentSize (G.comap φ) = secondLargestComponentSize G := by
  let iso : G.comap φ ≃g G := SimpleGraph.Iso.comap φ G
  let eC : (G.comap φ).ConnectedComponent ≃ G.ConnectedComponent := iso.connectedComponentEquiv
  have hcard : ∀ C : (G.comap φ).ConnectedComponent, (eC C).supp.ncard = C.supp.ncard := by
    refine SimpleGraph.ConnectedComponent.ind fun x ↦ ?_
    change (G.connectedComponentMk (φ x)).supp.ncard =
      ((G.comap φ).connectedComponentMk x).supp.ncard
    rw [← componentSize_def, ← componentSize_def, componentSize_comap]
  rw [secondLargestComponentSize_def, secondLargestComponentSize_def, largestComponentSize_comap]
  congr 1
  ext m
  constructor
  · rintro ⟨C₁, C₂, hne, h1, rfl⟩
    exact ⟨eC C₁, eC C₂, eC.injective.ne hne, (hcard C₁).trans h1, (hcard C₂).symm⟩
  · rintro ⟨D₁, D₂, hne, h1, rfl⟩
    refine ⟨eC.symm D₁, eC.symm D₂, eC.symm.injective.ne hne, ?_, ?_⟩
    · rw [← hcard, eC.apply_symm_apply, h1]
    · rw [← hcard, eC.apply_symm_apply]

/-- Canonical 1-type homogeneous parameters (`m = 1`, `a = 1`, `c = 1`) recovering the
Erdős–Rényi random graph model `G(n, p)`. -/
@[expose] def homogeneousParams : GraphModelParams where
  m := 1
  hm := Nat.one_pos
  a := fun _ ↦ 1
  ha := fun _ ↦ one_pos
  c := Matrix.of fun _ _ ↦ 1
  hc_symm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  hc_nonneg := fun _ _ ↦ zero_le_one

/-- Number of vertex types in `homogeneousParams` is `1`. -/
@[simp] theorem homogeneousParams_m : homogeneousParams.m = 1 := rfl

/-- Type proportion `homogeneousParams.a k` equals `1`. -/
@[simp] theorem homogeneousParams_a (k : Fin homogeneousParams.m) : homogeneousParams.a k = 1 := rfl

/-- Interaction weight `homogeneousParams.c k l` equals `1`. -/
@[simp]
theorem homogeneousParams_c (k l : Fin homogeneousParams.m) : homogeneousParams.c k l = 1 := rfl

private instance instSubsingletonFinHomogeneous : Subsingleton (Fin homogeneousParams.m) :=
  ⟨fun i j ↦ Fin.ext (by
    have hi : (i : ℕ) < 1 := homogeneousParams_m ▸ i.2
    have hj : (j : ℕ) < 1 := homogeneousParams_m ▸ j.2
    omega)⟩

/-- The collapsed type graph of `homogeneousParams` (a single vertex) is connected. -/
theorem isConnectedCollapsed_homogeneousParams : homogeneousParams.IsConnectedCollapsed := by
  have : Nonempty (Fin homogeneousParams.m) := homogeneousParams.nonempty_fin
  rw [homogeneousParams.isConnectedCollapsed_def]
  exact ⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩

/-- Every entry of `homogeneousParams.lambdaMatrix` is `1`. -/
theorem lambdaMatrix_homogeneousParams (k l : Fin homogeneousParams.m) :
    homogeneousParams.lambdaMatrix k l = 1 := by
  simp

/-- Every coordinate of the normalized Perron eigenvector of `homogeneousParams` equals `1`. -/
@[simp]
theorem perronVec_homogeneousParams (k : Fin homogeneousParams.m) :
    homogeneousParams.perronVec k = 1 := by
  obtain ⟨k₀, _, hk₀⟩ :=
    Finset.exists_mem_eq_sup' homogeneousParams.univ_nonempty homogeneousParams.perronVec
  rw [homogeneousParams.sup'_perronVec_eq_one] at hk₀
  exact Subsingleton.elim k k₀ ▸ hk₀.symm

/-- The Perron root `μ` of `homogeneousParams` equals `1`. -/
@[simp]
theorem perronRoot_homogeneousParams : homogeneousParams.perronRoot = 1 := by
  let k₀ : Fin homogeneousParams.m := ⟨0, homogeneousParams.hm⟩
  have hrow := congrFun homogeneousParams.lambdaMatrix_mulVec_perronVec k₀
  have huniv : (Finset.univ : Finset (Fin homogeneousParams.m)) = {k₀} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim j k₀
  simp only [Matrix.mulVec, dotProduct, lambdaMatrix_homogeneousParams,
    perronVec_homogeneousParams, mul_one, Pi.smul_apply, smul_eq_mul, huniv,
    Finset.sum_singleton] at hrow
  exact hrow.symm

/-- Minimum Perron eigenvector coordinate `uMin` of `homogeneousParams` equals `1`. -/
@[simp]
theorem uMin_homogeneousParams : homogeneousParams.uMin = 1 := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_inf' homogeneousParams.univ_nonempty homogeneousParams.perronVec
  rw [homogeneousParams.uMin_def, hk, perronVec_homogeneousParams]

/-- Expected degree coefficient `bVec k` of `homogeneousParams` equals `1`. -/
@[simp]
theorem bVec_homogeneousParams (k : Fin homogeneousParams.m) :
    homogeneousParams.bVec k = 1 := by
  let k₀ : Fin homogeneousParams.m := ⟨0, homogeneousParams.hm⟩
  have huniv : (Finset.univ : Finset (Fin homogeneousParams.m)) = {k₀} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim j k₀
  rw [homogeneousParams.bVec_def, huniv, Finset.sum_singleton, homogeneousParams_a,
    homogeneousParams_c, mul_one]

/-- Minimum expected degree coefficient `bMin` of `homogeneousParams` equals `1`. -/
@[simp]
theorem bMin_homogeneousParams : homogeneousParams.bMin = 1 := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_inf' homogeneousParams.univ_nonempty homogeneousParams.bVec
  rw [homogeneousParams.bMin_def, hk, bVec_homogeneousParams]

private lemma floor_homogeneousParams_a_mul (n : ℕ) (k : Fin homogeneousParams.m) :
    ⌊homogeneousParams.a k * (n : ℝ)⌋₊ = n := by
  rw [homogeneousParams_a, one_mul, Nat.floor_natCast]

/-- The single vertex type of `homogeneousParams` at scale `n` has exact cardinality `n`. -/
@[simp]
theorem typeCard_homogeneousParams (n : ℕ) (k : Fin homogeneousParams.m) :
    homogeneousParams.typeCard n k = n := by
  rw [homogeneousParams.typeCard_def, floor_homogeneousParams_a_mul]

/-- Total vertex count `homogeneousParams.totalVerts n` at scale `n` equals `n`. -/
@[simp]
theorem totalVerts_homogeneousParams (n : ℕ) : homogeneousParams.totalVerts n = n := by
  let k₀ : Fin homogeneousParams.m := ⟨0, homogeneousParams.hm⟩
  have huniv : (Finset.univ : Finset (Fin homogeneousParams.m)) = {k₀} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim j k₀
  rw [homogeneousParams.totalVerts_def, huniv, Finset.sum_singleton, typeCard_homogeneousParams]

/-- Canonical bijection between `homogeneousParams.Vertex n` and `Fin n`. -/
noncomputable def homogeneousVertexEquiv (n : ℕ) : homogeneousParams.Vertex n ≃ Fin n where
  toFun v := v.idx.cast (floor_homogeneousParams_a_mul n v.type)
  invFun i := homogeneousParams.mkVertex n ⟨0, homogeneousParams.hm⟩
    (i.cast (floor_homogeneousParams_a_mul n ⟨0, homogeneousParams.hm⟩).symm)
  left_inv v := by
    rcases v with ⟨k, j⟩
    have hk : k = ⟨0, homogeneousParams.hm⟩ := Subsingleton.elim _ _
    subst hk; rfl
  right_inv i := by ext; rfl

/-- Equivalence of simple-graph spaces induced by `homogeneousVertexEquiv n`. -/
@[expose] noncomputable def homogeneousGraphEquiv (n : ℕ) :
    SimpleGraph (homogeneousParams.Vertex n) ≃ SimpleGraph (Fin n) where
  toFun := SimpleGraph.comap (homogeneousVertexEquiv n).symm
  invFun := SimpleGraph.comap (homogeneousVertexEquiv n)
  left_inv G := by ext u v; simp
  right_inv G := by ext u v; simp

/-- Forward action of `homogeneousGraphEquiv n` via `SimpleGraph.comap`. -/
@[simp]
theorem homogeneousGraphEquiv_apply (n : ℕ) (G : SimpleGraph (homogeneousParams.Vertex n)) :
    homogeneousGraphEquiv n G = G.comap (homogeneousVertexEquiv n).symm := rfl

/-- Inverse action of `homogeneousGraphEquiv n` via `SimpleGraph.comap`. -/
@[simp]
theorem homogeneousGraphEquiv_symm_apply (n : ℕ) (G : SimpleGraph (Fin n)) :
    (homogeneousGraphEquiv n).symm G = G.comap (homogeneousVertexEquiv n) := rfl

/-- Graph isomorphism between `G` on `homogeneousParams.Vertex n` and its relabeling on `Fin n`. -/
noncomputable def homogeneousGraphIso (n : ℕ) (G : SimpleGraph (homogeneousParams.Vertex n)) :
    G ≃g G.comap (homogeneousVertexEquiv n).symm :=
  (SimpleGraph.Iso.comap (homogeneousVertexEquiv n).symm G).symm

/-- On `homogeneousParams.Vertex n`, `homogeneousParams.measure p n` equals the homogeneous
binomial random graph law `G(homogeneousParams.Vertex n, clampedProb (p n))`. -/
theorem homogeneousParams_measure_eq_binomialRandom (p : ℕ → ℝ) (n : ℕ) :
    homogeneousParams.measure p n = G(homogeneousParams.Vertex n, clampedProb (p n)) := by
  have hedge : homogeneousParams.edgeProb (p n) n = fun _ ↦ clampedProb (p n) := by
    funext e; induction e using Sym2.ind with | _ u v => simp
  rw [homogeneousParams.measure_def, hedge,
    SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- Pushforward of `homogeneousParams.measure p n` along
`SimpleGraph.comap (homogeneousVertexEquiv n).symm` equals `G(Fin n, clampedProb (p n))`. -/
theorem homogeneousParams_measure_map_comap (p : ℕ → ℝ) (n : ℕ) :
    (homogeneousParams.measure p n).map (SimpleGraph.comap (homogeneousVertexEquiv n).symm) =
      G(Fin n, clampedProb (p n)) := by
  rw [homogeneousParams_measure_eq_binomialRandom]
  exact SimpleGraph.map_comap_binomialRandom (homogeneousVertexEquiv n).symm.injective
    (clampedProb (p n))

/-- Pushforward of `G(Fin n, clampedProb (p n))` along
`SimpleGraph.comap (homogeneousVertexEquiv n)` equals `homogeneousParams.measure p n`. -/
theorem binomialRandom_map_comap_homogeneousVertexEquiv (p : ℕ → ℝ) (n : ℕ) :
    (G(Fin n, clampedProb (p n))).map (SimpleGraph.comap (homogeneousVertexEquiv n)) =
      homogeneousParams.measure p n := by
  rw [homogeneousParams_measure_eq_binomialRandom]
  exact SimpleGraph.map_comap_binomialRandom (homogeneousVertexEquiv n).injective
    (clampedProb (p n))

/-- Real probability of any event `E` under `G(Fin n, clampedProb (p n))` agrees with its
preimage probability under `homogeneousParams.measure p n`. -/
theorem binomialRandom_real_eq_homogeneousParams (p : ℕ → ℝ) (n : ℕ)
    (E : Set (SimpleGraph (Fin n))) :
    (G(Fin n, clampedProb (p n))).real E =
      (homogeneousParams.measure p n).real
        {G | G.comap (homogeneousVertexEquiv n).symm ∈ E} := by
  rw [← homogeneousParams_measure_map_comap p n, measureReal_def, measureReal_def,
    Measure.map_apply (SimpleGraph.measurable_comap _) (Set.toFinite E).measurableSet]
  rfl

/-- Equivalence of `Whp` on `G(Fin n, clampedProb (p n))` and `Whp` on
`homogeneousParams.measure p`. -/
theorem whp_binomialRandom_iff_homogeneousParams (p : ℕ → ℝ)
    (E : ∀ n, Set (SimpleGraph (Fin n))) :
    Whp (fun n ↦ G(Fin n, clampedProb (p n))) E ↔
      Whp (homogeneousParams.measure p)
        (fun n ↦ {G | G.comap (homogeneousVertexEquiv n).symm ∈ E n}) := by
  simp_rw [whp_def, binomialRandom_real_eq_homogeneousParams]

end HomogeneousBridge

/-! ### 3. Subcritical Optional-Stopping Expectation & Exponential Component Tail -/

section SubcriticalTail

private lemma sum_singleton_typeSet_perronVec (P : GraphModelParams) {n : ℕ} (x : P.Vertex n) :
    ∑ l : Fin P.m, P.perronVec l * ((({x} : Finset (P.Vertex n)) ∩ P.typeSet n l).card : ℝ) =
      P.perronVec x.type := by
  have hcard : ∀ l : Fin P.m,
      (({x} : Finset (P.Vertex n)) ∩ P.typeSet n l).card = if l = x.type then 1 else 0 := fun l ↦ by
    by_cases hl : l = x.type
    · subst hl
      have heq : ({x} : Finset (P.Vertex n)) ∩ P.typeSet n x.type = {x} := by
        ext y; simp only [Finset.mem_inter, Finset.mem_singleton, P.mem_typeSet_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩
      rw [heq]; simp
    · have heq : ({x} : Finset (P.Vertex n)) ∩ P.typeSet n l = ∅ := by
        ext y; simp only [Finset.mem_inter, Finset.mem_singleton, P.mem_typeSet_iff,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl h; exact hl h.symm
      rw [heq]; simp [hl]
  simp_rw [hcard]
  simp

private lemma stopped_upperMartingale_integral_le (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ∫ ω, upperMartingale P A₀ p ω (min (upperStopTime ω.1 A₀) N) ∂(exploreMeasure P p n) ≤
      ∫ ω, upperMartingale P A₀ p ω 0 ∂(exploreMeasure P p n) := by
  let Y : ℕ → ExploreSample P n → ℝ := fun k ω ↦
    upperMartingale P A₀ p ω (min (upperStopTime ω.1 A₀) k)
  have hsm_stop : ∀ k, ∀ ω₁ ω₂ : ExploreSample P n,
      exploreHist upperCond id A₀ k ω₁ = exploreHist upperCond id A₀ k ω₂ →
      min (upperStopTime ω₁.1 A₀) k = min (upperStopTime ω₂.1 A₀) k := fun k ω₁ ω₂ h ↦ by
    have hle : ∀ j ≤ k, upperStopTime ω₁.1 A₀ ≤ j ↔ upperStopTime ω₂.1 A₀ ≤ j := fun j hj ↦ by
      have htr : upperExplore ω₁.1 A₀ j = upperExplore ω₂.1 A₀ j :=
        congrFun (congrArg Prod.fst h) ⟨j, Nat.lt_succ_of_le hj⟩
      rw [← upperActive_eq_empty_iff, ← upperActive_eq_empty_iff, upperActive_def,
        upperActive_def, htr]
    rcases le_total (upperStopTime ω₁.1 A₀) k with h1 | h1
    · have h2 := (hle (upperStopTime ω₁.1 A₀) h1).mp le_rfl
      have h1' := (hle (upperStopTime ω₂.1 A₀) (h2.trans h1)).mpr le_rfl
      simp [le_antisymm h1' h2]
    · have h2 : k ≤ upperStopTime ω₂.1 A₀ := by
        by_contra hk; have := (hle (upperStopTime ω₂.1 A₀) (not_le.mp hk).le).mpr le_rfl; omega
      simp [min_eq_right h1, min_eq_right h2]
  have hY_sm : ∀ k, StronglyMeasurable[(upperFiltration P A₀ k)] (Y k) := fun k ↦
    (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
      have hm := hsm_stop k ω₁ ω₂ h
      dsimp only [Y]
      rw [← hm, upperMartingale_def, upperMartingale_def, uDotS_def, uDotS_def,
        upperWalk_eq_of_exploreHist h _ (min_le_right _ _)]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [upperStepType_eq_of_exploreHist h
          ((Finset.mem_range.mp hi).le.trans (min_le_right _ _))]).stronglyMeasurable
  induction N with
  | zero => simp
  | succ k ih =>
    refine le_trans ?_ ih
    let g : ExploreSample P n → ℝ := fun ω ↦ if k < upperStopTime ω.1 A₀ then 1 else 0
    let r : ExploreSample P n → ℝ := fun ω ↦ if upperStopTime ω.1 A₀ ≤ k then Y k ω else 0
    have hiff_le : ∀ ω₁ ω₂ : ExploreSample P n,
        exploreHist upperCond id A₀ k ω₁ = exploreHist upperCond id A₀ k ω₂ →
        (upperStopTime ω₁.1 A₀ ≤ k ↔ upperStopTime ω₂.1 A₀ ≤ k) := fun ω₁ ω₂ h ↦ by
      have htr : upperExplore ω₁.1 A₀ k = upperExplore ω₂.1 A₀ k :=
        congrFun (congrArg Prod.fst h) (Fin.last k)
      rw [← upperActive_eq_empty_iff, ← upperActive_eq_empty_iff, upperActive_def,
        upperActive_def, htr]
    have hg_sm : StronglyMeasurable[(upperFiltration P A₀ k)] g :=
      (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
        have hlt : k < upperStopTime ω₁.1 A₀ ↔ k < upperStopTime ω₂.1 A₀ :=
          not_le.symm.trans ((not_congr (hiff_le ω₁ ω₂ h)).trans not_le)
        simp [g, hlt]).stronglyMeasurable
    have hr_sm : StronglyMeasurable[(upperFiltration P A₀ k)] r :=
      (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
        have hm := hsm_stop k ω₁ ω₂ h
        have hM : Y k ω₁ = Y k ω₂ := by
          dsimp only [Y]
          rw [← hm, upperMartingale_def, upperMartingale_def, uDotS_def, uDotS_def,
            upperWalk_eq_of_exploreHist h _ (min_le_right _ _)]
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [upperStepType_eq_of_exploreHist h
              ((Finset.mem_range.mp hi).le.trans (min_le_right _ _))]
        simp [r, hiff_le ω₁ ω₂ h, hM]).stronglyMeasurable
    have hY1 : ∀ ω, Y (k + 1) ω = r ω + g ω * upperMartingale P A₀ p ω (k + 1) := fun ω ↦ by
      by_cases h : k < upperStopTime ω.1 A₀
      · have hmin : min (upperStopTime ω.1 A₀) (k + 1) = k + 1 :=
          min_eq_right (Nat.succ_le_of_lt h)
        simp only [Y, r, g, not_le.mpr h, h, hmin, ↓reduceIte, zero_add, one_mul]
      · have hle := not_lt.mp h
        have hmin1 : min (upperStopTime ω.1 A₀) (k + 1) = upperStopTime ω.1 A₀ :=
          min_eq_left (hle.trans k.le_succ)
        have hmin0 : min (upperStopTime ω.1 A₀) k = upperStopTime ω.1 A₀ := min_eq_left hle
        simp only [Y, r, g, hle, h, hmin1, hmin0, ↓reduceIte, zero_mul, add_zero]
    have hY0 : ∀ ω, Y k ω = r ω + g ω * upperMartingale P A₀ p ω k := fun ω ↦ by
      by_cases h : k < upperStopTime ω.1 A₀
      · have hmin : min (upperStopTime ω.1 A₀) k = k := min_eq_right h.le
        simp only [Y, r, g, not_le.mpr h, h, hmin, ↓reduceIte, zero_add, one_mul]
      · have hle := not_lt.mp h
        simp only [Y, r, g, hle, h, ↓reduceIte, zero_mul, add_zero]
    have hfilt : upperFiltration P A₀ k ≤ upperFiltration P A₀ (k + 1) := fun _ hS ↦ by
      obtain ⟨T, -, rfl⟩ := hS
      refine ⟨(fun h ↦ (fun i ↦ h.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ k.le_succ)⟩,
        fun i ↦ h.2 ⟨i.1, lt_of_lt_of_le i.2 k.le_succ⟩)) ⁻¹' T, trivial, rfl⟩
    have hint_r := integrable_of_exploreFiltration hr_sm p
    have hint_g1 : Integrable (fun ω ↦ g ω * upperMartingale P A₀ p ω (k + 1))
        (exploreMeasure P p n) :=
      integrable_of_exploreFiltration
        ((hg_sm.mono hfilt).mul (upperMartingale_adapted P A₀ p (k + 1))) p
    have hint_g0 : Integrable (fun ω ↦ g ω * upperMartingale P A₀ p ω k)
        (exploreMeasure P p n) :=
      integrable_of_exploreFiltration (hg_sm.mul (upperMartingale_adapted P A₀ p k)) p
    change ∫ ω, Y (k + 1) ω ∂(exploreMeasure P p n) ≤ ∫ ω, Y k ω ∂(exploreMeasure P p n)
    simp_rw [hY1, hY0]
    rw [integral_add hint_r hint_g1, integral_add hint_r hint_g0]
    exact add_le_add le_rfl
      (upperMartingale_step_le P A₀ hp k hg_sm fun ω ↦ by simp only [g]; split_ifs <;> norm_num)

/-- Subcritical optional-stopping expectation bound for the upper exploration stopping time:
for `0 ≤ lam` and `lam * P.perronRoot < 1`, the expected stopping time starting from `{x}` is at
most `u_k / ((1 - μ * lam) * uMin)`. -/
theorem integral_upperStopTime_singleton_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 ≤ lam) (hsub : lam * P.perronRoot < 1) {n : ℕ} (hn : 1 ≤ n)
    (x : P.Vertex n) :
    ∫ ω, (upperStopTime ω.1 {x} : ℝ) ∂(exploreMeasure P (lam / n) n) ≤
      P.perronVec x.type / ((1 - P.perronRoot * lam) * P.uMin) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 ≤ lam / (n : ℝ) := div_nonneg hlam hn_pos.le
  have hnp : (n : ℝ) * (lam / (n : ℝ)) = lam := mul_div_cancel₀ lam hn_pos.ne'
  have hgap : 0 < 1 - P.perronRoot * lam := by linarith
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  have hden : 0 < (1 - P.perronRoot * lam) * P.uMin := mul_pos hgap huMin
  let N : ℕ := Fintype.card (P.Vertex n)
  have hstop := stopped_upperMartingale_integral_le P {x} hp N
  have h0 : ∫ ω, upperMartingale P {x} (lam / n) ω 0 ∂(exploreMeasure P (lam / n) n) =
      P.perronVec x.type := by
    have hpt : ∀ ω, upperMartingale P {x} (lam / n) ω 0 = P.perronVec x.type := fun ω ↦ by
      rw [upperMartingale_def, Finset.sum_range_zero, sub_zero, uDotS_def, upperWalk_def,
        uDotVec_def]
      simp_rw [walkFromOffspring_zero, Int.cast_natCast]
      exact sum_singleton_typeSet_perronVec P x
    simp_rw [hpt]
    simp [Measure.real]
  have hpoint : ∀ ω : ExploreSample P n,
      (1 - P.perronRoot * lam) * P.uMin * (upperStopTime ω.1 {x} : ℝ) ≤
        upperMartingale P {x} (lam / n) ω (min (upperStopTime ω.1 {x}) N) := fun ω ↦ by
    set τ := upperStopTime ω.1 {x}
    have hmin : min τ N = τ := min_eq_left (upperStopTime_le_card ω.1 {x})
    rw [hmin, upperMartingale_def]
    have hudot : 0 ≤ uDotS P {x} ω τ := by
      rw [uDotS_def, uDotVec_def]
      refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.perronVec_nonneg l) ?_
      exact_mod_cast (Int.natCast_nonneg _).trans (upperActive_card_le_upperWalk {x} ω le_rfl l)
    have hsum : (1 - P.perronRoot * lam) * P.uMin * (τ : ℝ) ≤
        -∑ i ∈ Finset.range τ,
          ((n : ℝ) * (lam / (n : ℝ)) * P.perronRoot - 1) *
            P.perronVec (upperStepType ω.1 {x} i) := by
      rw [← Finset.sum_neg_distrib]
      have hconst : (1 - P.perronRoot * lam) * P.uMin * (τ : ℝ) =
          ∑ _i ∈ Finset.range τ, (1 - P.perronRoot * lam) * P.uMin := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [hconst]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hnp]
      have hle := mul_le_mul_of_nonneg_left (P.uMin_le_perronVec (upperStepType ω.1 {x} i)) hgap.le
      linarith
    linarith
  have hint_lhs : Integrable
      (fun ω : ExploreSample P n ↦ (1 - P.perronRoot * lam) * P.uMin * (upperStopTime ω.1 {x} : ℝ))
      (exploreMeasure P (lam / n) n) := by
    have hsm : StronglyMeasurable[(upperFiltration P {x} N)]
        (fun ω : ExploreSample P n ↦ (upperStopTime ω.1 {x} : ℝ)) :=
      (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
        have htr : upperExplore ω₁.1 {x} N = upperExplore ω₂.1 {x} N :=
          congrFun (congrArg Prod.fst h) (Fin.last N)
        have h1 : upperRemoved ω₁.1 {x} (upperStopTime ω₁.1 {x}) =
            upperRemoved ω₂.1 {x} (upperStopTime ω₂.1 {x}) := by
          rw [upperRemoved_def, upperRemoved_def,
            ← upperExplore_eq_of_le ω₁.1 {x} (upperStopTime_le_card ω₁.1 {x}),
            ← upperExplore_eq_of_le ω₂.1 {x} (upperStopTime_le_card ω₂.1 {x}), htr]
        have hcard := congrArg Finset.card h1
        rw [card_upperRemoved_stopTime, card_upperRemoved_stopTime] at hcard
        exact congrArg Nat.cast hcard).stronglyMeasurable
    exact (integrable_of_exploreFiltration hsm (lam / n)).const_mul _
  have hint_rhs : Integrable
      (fun ω : ExploreSample P n ↦
        upperMartingale P {x} (lam / n) ω (min (upperStopTime ω.1 {x}) N))
      (exploreMeasure P (lam / n) n) := by
    have hsm : StronglyMeasurable[(upperFiltration P {x} N)]
        (fun ω : ExploreSample P n ↦
          upperMartingale P {x} (lam / n) ω (min (upperStopTime ω.1 {x}) N)) :=
      (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
        have htr : upperExplore ω₁.1 {x} N = upperExplore ω₂.1 {x} N :=
          congrFun (congrArg Prod.fst h) (Fin.last N)
        have hτ : upperStopTime ω₁.1 {x} = upperStopTime ω₂.1 {x} := by
          rw [← card_upperRemoved_stopTime ω₁.1 {x}, ← card_upperRemoved_stopTime ω₂.1 {x},
            upperRemoved_def, upperRemoved_def,
            ← upperExplore_eq_of_le ω₁.1 {x} (upperStopTime_le_card ω₁.1 {x}),
            ← upperExplore_eq_of_le ω₂.1 {x} (upperStopTime_le_card ω₂.1 {x}), htr]
        rw [hτ, upperMartingale_def, upperMartingale_def, uDotS_def, uDotS_def,
          upperWalk_eq_of_exploreHist h _ (min_le_right _ _)]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [upperStepType_eq_of_exploreHist h
            ((Finset.mem_range.mp hi).le.trans (min_le_right _ _))]).stronglyMeasurable
    exact integrable_of_exploreFiltration hsm (lam / n)
  have hint_le : ((1 - P.perronRoot * lam) * P.uMin) *
      ∫ ω, (upperStopTime ω.1 {x} : ℝ) ∂(exploreMeasure P (lam / n) n) ≤ P.perronVec x.type := by
    rw [← integral_const_mul]
    exact (integral_mono hint_lhs hint_rhs hpoint).trans (hstop.trans h0.le)
  rw [le_div_iff₀ hden]
  linarith

/-- Subcritical expected component-size bound under `P.measure`: for `0 ≤ lam`,
`lam * P.perronRoot < 1`, and `1 ≤ n`, the expected size of the connected component of `x` is at
most `u_k / ((1 - μ * lam) * uMin)`. -/
theorem integral_componentSize_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 ≤ lam) (hsub : lam * P.perronRoot < 1) {n : ℕ} (hn : 1 ≤ n)
    (x : P.Vertex n) :
    ∫ G, (componentSize G x : ℝ) ∂(P.measure (fun m ↦ lam / m) n) ≤
      P.perronVec x.type / ((1 - P.perronRoot * lam) * P.uMin) := by
  have hm : P.measure (fun m ↦ lam / m) n = (exploreMeasure P (lam / n) n).map Prod.fst := by
    rw [exploreMeasure_map_fst, P.measure_def, P.measure_def]
  rw [hm, integral_map measurable_fst.aemeasurable
    (Integrable.of_finite (f := fun G : SimpleGraph (P.Vertex n) ↦ (componentSize G x : ℝ))
      (μ := (exploreMeasure P (lam / n) n).map Prod.fst)).aestronglyMeasurable]
  simp_rw [← upperStopTime_singleton_eq_componentSize]
  exact integral_upperStopTime_singleton_le P hconn hlam hsub hn x

/-- Exponential decay rate parameter `α = μ * lam - 1 - log(μ * lam)` in the subcritical regime.
-/
@[expose] noncomputable def subcriticalAlpha (P : GraphModelParams) (lam : ℝ) : ℝ :=
  P.perronRoot * lam - 1 - Real.log (P.perronRoot * lam)

/-- Definitional unfolding of `subcriticalAlpha`. -/
theorem subcriticalAlpha_def (P : GraphModelParams) (lam : ℝ) :
    subcriticalAlpha P lam = P.perronRoot * lam - 1 - Real.log (P.perronRoot * lam) := rfl

/-- Strict positivity of `subcriticalAlpha P lam` when `0 < P.perronRoot`, `0 < lam`, and
`lam * P.perronRoot < 1`. -/
theorem subcriticalAlpha_pos (P : GraphModelParams) (hμ : 0 < P.perronRoot) {lam : ℝ}
    (hlam : 0 < lam) (hsub : lam * P.perronRoot < 1) : 0 < subcriticalAlpha P lam := by
  have hx0 : 0 < P.perronRoot * lam := mul_pos hμ hlam
  have hx1 : P.perronRoot * lam < 1 := by linarith
  have hlog := Real.log_lt_sub_one_of_pos hx0 hx1.ne
  rw [subcriticalAlpha_def]
  linarith

/-- Quantitative single-vertex subcritical component tail bound: for `0 < P.perronRoot`,
`0 < lam`, `lam * P.perronRoot < 1`, and `1 ≤ n`, the probability that `componentSize G x ≥ k` is
at most `(μ * lam)⁻¹ * exp(-α * uMin * k)`. -/
theorem prob_componentSize_ge_le (P : GraphModelParams)
    (hμ : 0 < P.perronRoot) {lam : ℝ} (hlam : 0 < lam) (hsub : lam * P.perronRoot < 1)
    {n : ℕ} (hn : 1 ≤ n) (x : P.Vertex n) (k : ℕ) :
    (P.measure (fun m ↦ lam / m) n).real {G | k ≤ componentSize G x} ≤
      (P.perronRoot * lam)⁻¹ * Real.exp (-subcriticalAlpha P lam * P.uMin * (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 ≤ lam / (n : ℝ) := div_nonneg hlam.le hn_pos.le
  have hnp : (n : ℝ) * (lam / (n : ℝ)) = lam := mul_div_cancel₀ lam hn_pos.ne'
  have hμlam_pos : 0 < P.perronRoot * lam := mul_pos hμ hlam
  have hμlam_lt : P.perronRoot * lam < 1 := by linarith
  set θ₀ : ℝ := -Real.log (P.perronRoot * lam)
  have hθ₀_pos : 0 < θ₀ := neg_pos.mpr (Real.log_neg hμlam_pos hμlam_lt)
  have hexp_θ₀ : Real.exp θ₀ = (P.perronRoot * lam)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hμlam_pos]
  set C : ℝ := Real.exp (-subcriticalAlpha P lam * P.uMin)
  have hα_pos : 0 < subcriticalAlpha P lam := subcriticalAlpha_pos P hμ hlam hsub
  have hC : ∀ j : Fin P.m,
      Real.exp (P.perronVec j * (-θ₀ + (n : ℝ) * (lam / (n : ℝ)) * P.perronRoot *
        (Real.exp θ₀ - 1))) ≤ C := fun j ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hrate : -θ₀ + (n : ℝ) * (lam / (n : ℝ)) * P.perronRoot * (Real.exp θ₀ - 1) =
        -subcriticalAlpha P lam := by
      rw [hnp, hexp_θ₀, subcriticalAlpha_def]
      have hmul : lam * P.perronRoot * ((P.perronRoot * lam)⁻¹ - 1) = 1 - P.perronRoot * lam := by
        calc lam * P.perronRoot * ((P.perronRoot * lam)⁻¹ - 1)
            = (P.perronRoot * lam) * (P.perronRoot * lam)⁻¹ - P.perronRoot * lam := by ring
          _ = 1 - P.perronRoot * lam := by rw [mul_inv_cancel₀ hμlam_pos.ne']
      rw [hmul]; dsimp [θ₀]; ring
    rw [hrate]
    have hle := mul_le_mul_of_nonpos_right (P.uMin_le_perronVec j) (neg_nonpos.mpr hα_pos.le)
    linarith
  have hprob := prob_upperStopTime_ge_le P {x} hp hθ₀_pos.le (Real.exp_pos _) hC k
  have hlift : (P.measure (fun m ↦ lam / m) n).real {G | k ≤ componentSize G x} =
      (exploreMeasure P (lam / n) n).real {ω | k ≤ upperStopTime ω.1 {x}} := by
    have hm : P.measure (fun m ↦ lam / m) n = (exploreMeasure P (lam / n) n).map Prod.fst := by
      rw [exploreMeasure_map_fst, P.measure_def, P.measure_def]
    rw [hm, measureReal_def, measureReal_def,
      Measure.map_apply measurable_fst (Set.toFinite _).measurableSet]
    congr 2; ext ω; simp [upperStopTime_singleton_eq_componentSize]
  rw [hlift]
  refine hprob.trans ?_
  rw [sum_singleton_typeSet_perronVec]
  have hinit : Real.exp (θ₀ * P.perronVec x.type) ≤ (P.perronRoot * lam)⁻¹ := by
    rw [← hexp_θ₀]
    exact Real.exp_le_exp.mpr (by nlinarith [P.perronVec_le_one x.type])
  have hpow : C ^ k = Real.exp (-subcriticalAlpha P lam * P.uMin * (k : ℝ)) := by
    dsimp [C]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hinit (Real.exp_pos _).le

private lemma largestComponentSize_ge_iff_exists_of_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) :
    r ≤ (largestComponentSize G : ℝ) ↔ ∃ x : V, r ≤ (componentSize G x : ℝ) := by
  constructor
  · intro hle
    by_cases hne : Nonempty V
    · obtain ⟨x, hx⟩ := exists_componentSize_eq_largestComponentSize G
      exact ⟨x, by simpa [hx] using hle⟩
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have h0 : largestComponentSize G = 0 := by
        rw [largestComponentSize_def]; simp [Finset.univ_eq_empty]
      rw [h0, Nat.cast_zero] at hle
      linarith
  · rintro ⟨x, hx⟩
    exact hx.trans (Nat.cast_le.mpr (componentSize_le_largestComponentSize G x))

/-- Subcritical logarithmic largest-component tail: if `0 < P.perronRoot`, `0 < lam`,
`lam * P.perronRoot < 1`, and `1 / (subcriticalAlpha P lam * P.uMin) < a`, then
`ℙ(largestComponentSize G ≥ a * log n) → 0` as `n → ∞`. -/
theorem thm_subcritical (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hμ : 0 < P.perronRoot) {lam : ℝ} (hlam : 0 < lam) (hsub : lam * P.perronRoot < 1)
    {a : ℝ} (ha : 1 / (subcriticalAlpha P lam * P.uMin) < a) :
    Tendsto (fun n : ℕ ↦ (P.measure (fun m ↦ lam / m) n).real
      {G | a * Real.log n ≤ (largestComponentSize G : ℝ)}) atTop (𝓝 0) := by
  have hα : 0 < subcriticalAlpha P lam := subcriticalAlpha_pos P hμ hlam hsub
  have hu : 0 < P.uMin := P.uMin_pos hconn
  have hαu : 0 < subcriticalAlpha P lam * P.uMin := mul_pos hα hu
  have ha_pos : 0 < a := (div_pos one_pos hαu).trans ha
  have h1lt : 1 < a * (subcriticalAlpha P lam * P.uMin) := (div_lt_iff₀ hαu).mp ha
  set ε : ℝ := a * (subcriticalAlpha P lam * P.uMin) - 1
  have hε : 0 < ε := sub_pos.mpr h1lt
  set K : ℝ := (∑ k : Fin P.m, P.a k) * (P.perronRoot * lam)⁻¹
  have hlim : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hr_pos : 0 < a * Real.log (n : ℝ) := mul_pos ha_pos hlog_pos
  set kn : ℕ := ⌈a * Real.log (n : ℝ)⌉₊
  have hevent : {G : SimpleGraph (P.Vertex n) | a * Real.log (n : ℝ) ≤ (largestComponentSize G : ℝ)}
      = ⋃ x ∈ (Finset.univ : Finset (P.Vertex n)), {G | kn ≤ componentSize G x} := by
    ext G
    simp only [Set.mem_ofPred_eq, largestComponentSize_ge_iff_exists_of_pos G hr_pos,
      Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    exact exists_congr fun x ↦ by dsimp [kn]; exact Nat.ceil_le.symm
  rw [hevent]
  have hunion : (P.measure (fun m ↦ lam / m) n).real
        (⋃ x ∈ (Finset.univ : Finset (P.Vertex n)), {G | kn ≤ componentSize G x}) ≤
      ∑ x : P.Vertex n, (P.measure (fun m ↦ lam / m) n).real {G | kn ≤ componentSize G x} :=
    measureReal_biUnion_finset_le Finset.univ fun x ↦ {G | kn ≤ componentSize G x}
  have hsum_le : ∑ x : P.Vertex n,
        (P.measure (fun m ↦ lam / m) n).real {G | kn ≤ componentSize G x} ≤
      (Fintype.card (P.Vertex n) : ℝ) *
        ((P.perronRoot * lam)⁻¹ * Real.exp (-subcriticalAlpha P lam * P.uMin * (kn : ℝ))) := by
    calc ∑ x : P.Vertex n, (P.measure (fun m ↦ lam / m) n).real {G | kn ≤ componentSize G x}
        ≤ ∑ _x : P.Vertex n,
            (P.perronRoot * lam)⁻¹ * Real.exp (-subcriticalAlpha P lam * P.uMin * (kn : ℝ)) :=
          Finset.sum_le_sum fun x _ ↦ prob_componentSize_ge_le P hμ hlam hsub hn1 x kn
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hverts : (Fintype.card (P.Vertex n) : ℝ) ≤ (∑ k : Fin P.m, P.a k) * (n : ℝ) := by
    rw [P.card_vertex, P.totalVerts_def, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [P.typeCard_def]
    exact Nat.floor_le (mul_nonneg (P.ha k).le hn_pos.le)
  have hexp_le : Real.exp (-subcriticalAlpha P lam * P.uMin * (kn : ℝ)) ≤
      (n : ℝ) ^ (-(a * (subcriticalAlpha P lam * P.uMin))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hkn : a * Real.log (n : ℝ) ≤ (kn : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonpos_left hkn (by nlinarith : -subcriticalAlpha P lam * P.uMin ≤ 0)
    linarith
  have hμlam_inv_nn : 0 ≤ (P.perronRoot * lam)⁻¹ := inv_nonneg.mpr (mul_pos hμ hlam).le
  calc (P.measure (fun m ↦ lam / m) n).real
        (⋃ x ∈ (Finset.univ : Finset (P.Vertex n)), {G | kn ≤ componentSize G x})
      ≤ (Fintype.card (P.Vertex n) : ℝ) *
          ((P.perronRoot * lam)⁻¹ * Real.exp (-subcriticalAlpha P lam * P.uMin * (kn : ℝ))) :=
        hunion.trans hsum_le
    _ ≤ ((∑ k : Fin P.m, P.a k) * (n : ℝ)) *
          ((P.perronRoot * lam)⁻¹ * (n : ℝ) ^ (-(a * (subcriticalAlpha P lam * P.uMin)))) :=
        mul_le_mul hverts (mul_le_mul_of_nonneg_left hexp_le hμlam_inv_nn)
          (mul_nonneg hμlam_inv_nn (Real.exp_pos _).le)
          (mul_nonneg (Finset.sum_nonneg fun k _ ↦ (P.ha k).le) hn_pos.le)
    _ = K * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(a * (subcriticalAlpha P lam * P.uMin)))) := by
        rw [Real.rpow_one]; dsimp [K]; ring
    _ = K * (n : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add hn_pos]; congr 2; dsimp [ε]; ring

/-- Vertex-maximum formulation of `thm_subcritical`: for
`1 / (subcriticalAlpha P lam * P.uMin) < a`, `ℙ(∃ x, componentSize G x ≥ a * log n) → 0` as
`n → ∞`. -/
theorem thm_subcritical_exists_componentSize (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) (hμ : 0 < P.perronRoot) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam * P.perronRoot < 1) {a : ℝ}
    (ha : 1 / (subcriticalAlpha P lam * P.uMin) < a) :
    Tendsto (fun n : ℕ ↦ (P.measure (fun m ↦ lam / m) n).real
      {G | ∃ x : P.Vertex n, a * Real.log n ≤ (componentSize G x : ℝ)}) atTop (𝓝 0) := by
  have hαu : 0 < subcriticalAlpha P lam * P.uMin :=
    mul_pos (subcriticalAlpha_pos P hμ hlam hsub) (P.uMin_pos hconn)
  have ha_pos : 0 < a := (div_pos one_pos hαu).trans ha
  refine (thm_subcritical P hconn hμ hlam hsub ha).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hr_pos : 0 < a * Real.log (n : ℝ) :=
    mul_pos ha_pos (Real.log_pos (by exact_mod_cast hn))
  congr 1; ext G
  exact largestComponentSize_ge_iff_exists_of_pos G hr_pos

end SubcriticalTail

/-! ### 4. Subcritical Phase-Transition Theorems (Inhomogeneous & Homogeneous Erdős–Rényi) -/

section SubcriticalPhaseTransition

private lemma largestComponentSize_bot_le_one {V : Type*} [Fintype V] :
    largestComponentSize (⊥ : SimpleGraph V) ≤ 1 := by
  rw [largestComponentSize_le_iff]
  intro x
  have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk x).supp = {x} := by
    ext y
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨w⟩ ↦ (by cases w with | nil => rfl | cons h _ => cases h),
      fun h ↦ by subst h; exact SimpleGraph.Reachable.refl _⟩
  rw [componentSize_def, hsupp, Set.ncard_singleton]

/-- Subcritical largest-component bound for connected-type inhomogeneous random graphs:
for `0 < lam` with `lam * P.perronRoot < 1`, there exists `C > 0` such that
`largestComponentSize G ≤ C * log n` with high probability. -/
theorem main_thm_component_subcritical (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 < lam) (hsub : lam * P.perronRoot < 1) :
    ∃ C : ℝ, 0 < C ∧ Whp (P.measure (fun n ↦ lam / n))
      (fun n ↦ {G | (largestComponentSize G : ℝ) ≤ C * Real.log n}) := by
  rcases eq_or_lt_of_le P.perronRoot_nonneg with hμ0 | hμ_pos
  · have hc0 : ∀ k l : Fin P.m, P.c k l = 0 := fun k l ↦ by
      by_contra hne
      have hpos : 0 < P.c k l := lt_of_le_of_ne (P.hc_nonneg k l) (Ne.symm hne)
      exact (P.perronRoot_pos hconn ⟨k, l, hpos⟩).ne hμ0
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨1 / Real.log 2, div_pos one_pos hlog2, ?_⟩
    rw [whp_def]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hedge : P.edgeProb (lam / n) n = fun _ ↦ 0 := by
      funext e; induction e using Sym2.ind with | _ u v => simp [hc0]
    have hmeas : P.measure (fun m ↦ lam / m) n = Measure.dirac ⊥ := by
      rw [P.measure_def, hedge,
        SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure,
        SimpleGraph.binomialRandomMeasure_zero]
    have hbot : ((largestComponentSize (⊥ : SimpleGraph (P.Vertex n)) : ℝ)) ≤
        (1 / Real.log 2) * Real.log (n : ℝ) := by
      have h1 : ((largestComponentSize (⊥ : SimpleGraph (P.Vertex n)) : ℝ)) ≤ 1 := by
        exact_mod_cast largestComponentSize_bot_le_one
      have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast hn)
      calc ((largestComponentSize (⊥ : SimpleGraph (P.Vertex n)) : ℝ)) ≤ 1 := h1
        _ = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (1 / Real.log 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlogn (div_pos one_pos hlog2).le
    rw [hmeas, measureReal_def,
      Measure.dirac_apply' ⊥ (Set.toFinite _).measurableSet,
      Set.indicator_of_mem hbot, Pi.one_apply, ENNReal.toReal_one]
  · have hαu : 0 < subcriticalAlpha P lam * P.uMin :=
      mul_pos (subcriticalAlpha_pos P hμ_pos hlam hsub) (P.uMin_pos hconn)
    let C : ℝ := 1 / (subcriticalAlpha P lam * P.uMin) + 1
    have hC_pos : 0 < C := add_pos (div_pos one_pos hαu) one_pos
    refine ⟨C, hC_pos, ?_⟩
    refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet) ?_
      (thm_subcritical P hconn hμ_pos hlam hsub (lt_add_one _))
    exact Filter.Eventually.of_forall fun n ↦
      measureReal_mono (fun G (hG : ¬ ((largestComponentSize G : ℝ) ≤ C * Real.log n)) ↦
        (not_le.mp hG).le) (measure_ne_top _ _)

/-- Homogeneous Erdős–Rényi subcritical largest-component bound: for `0 < c < 1`, there exists
`C > 0` such that `largestComponentSize G < C * log n` with high probability in `G(Fin n, c / n)`.
-/
theorem erdos_renyi_largestComponentSize_subcritical {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ Whp (fun n ↦ G(Fin n, clampedProb (c / n)))
      (fun n ↦ {G | (largestComponentSize G : ℝ) < C * Real.log n}) := by
  have hsub : c * homogeneousParams.perronRoot < 1 := by
    rw [perronRoot_homogeneousParams, mul_one]; exact hc1
  obtain ⟨C₀, hC₀, hwhp₀⟩ :=
    main_thm_component_subcritical homogeneousParams isConnectedCollapsed_homogeneousParams hc0 hsub
  refine ⟨C₀ + 1, add_pos hC₀ one_pos, ?_⟩
  rw [whp_binomialRandom_iff_homogeneousParams]
  refine hwhp₀.mono ?_
  filter_upwards [eventually_ge_atTop 2] with n hn G hG
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  change (largestComponentSize (G.comap (homogeneousVertexEquiv n).symm) : ℝ) <
    (C₀ + 1) * Real.log (n : ℝ)
  rw [largestComponentSize_comap]
  have hle : (largestComponentSize G : ℝ) ≤ C₀ * Real.log (n : ℝ) := hG
  linarith

/-- Homogeneous Erdős–Rényi subcritical phase transition: for `0 < c < 1`, there exists `C > 0`
such that every connected component of `G(Fin n, c / n)` has size strictly less than `C * log n`
with high probability. -/
theorem erdos_renyi_component_subcritical {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ Whp (fun n ↦ G(Fin n, clampedProb (c / n)))
      (fun n ↦ {G | ∀ x : Fin n, (componentSize G x : ℝ) < C * Real.log n}) := by
  obtain ⟨C, hC, hwhp⟩ := erdos_renyi_largestComponentSize_subcritical hc0 hc1
  refine ⟨C, hC, hwhp.mono <| Filter.Eventually.of_forall fun n G hG x ↦ ?_⟩
  exact (Nat.cast_le.mpr (componentSize_le_largestComponentSize G x)).trans_lt hG

end SubcriticalPhaseTransition

end Papers.arxiv_2411_02898
