module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Reza Hosseini Dolatabadi,
   Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, "On the Δ-edge stability number of
   graphs", arXiv:2403.05254 (v2), https://arxiv.org/abs/2403.05254, DOI:
   https://doi.org/10.1016/j.ejc.2025.104167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2403_05254.Defs
public import Papers.arxiv_2403_05254.FourRegularTight
public import Papers.arxiv_2403_05254.Regularization

import PaperLib.Combinatorics.SimpleGraph.Matching.RegularBounds
import PaperLib.Combinatorics.SimpleGraph.Matching.RegularTightness
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Regular Case and Asymptotic Maximum-Degree Bounds

This module formalizes Section 4 (`\label{sec:regular}`, lines 276–495 of `main.tex`) of Akbari,
Hosseini Dolatabadi, Jamaali, Klavžar, and Movarraei (`arXiv:2403.05254v2`) on canonical `Mathlib`
and `PaperLib` `SimpleGraph` carriers under standard Lean axioms:

- **Theorem 4.1 (`\label{thm:mike&anders}`, Henning–Yeo 2007)**: matching lower bounds and
  tightness for connected `k`-regular graphs (`henning_yeo_even_maxMatchingSize`,
  `henning_yeo_odd_maxMatchingSize`, `exists_connected_regular_henning_yeo_even_tight`,
  `exists_connected_regular_henning_yeo_odd_tight`).
- **Corollary 4.2 (`\label{cor: es for regulars}`)**: Δ-edge stability upper bounds and tightness
  for connected `k`-regular graphs (`edgeStability_add_maxMatchingSize_of_isRegularOfDegree`,
  `edgeStability_le_of_connected_regular_even`, `edgeStability_le_of_connected_regular_odd`,
  `exists_connected_regular_edgeStability_even_tight`,
  `exists_connected_regular_edgeStability_odd_tight`).
- **Corollary 4.3 (`\label{cor: es for even regulars at least 4}`) & Figure 1 (`G_k`)**: small
  odd-order regular counterexample on `K_5` (`counterexample_even_maxDegree_ge_four_small_odd`),
  complete characterization of the small odd-order regular exceptions
  (`not_edgeStability_le_of_regular_odd_card_lt`), necessary and sufficient repaired bound
  (`edgeStability_le_of_connected_even_maxDegree`,
  `edgeStability_le_iff_of_connected_even_maxDegree`,
  `edgeStability_le_of_connected_even_maxDegree_of_order_ge`), and Figure 1 sharpness on
  `fourRegularTightGraph` (`fourRegularTightGraph_attains_even_maxDegree_bound`).
- **Properties of `f(k)` (`oddMaxDegreeCoeff`)**: evaluation at `k = 3`, antitonicity across odd
  degrees `k ≥ 3`, and limit `1 / 2` as `k → ∞` (`oddMaxDegreeCoeff`, `oddMaxDegreeCoeff_def`,
  `oddMaxDegreeCoeff_three`, `oddMaxDegreeCoeff_antitone_odd`,
  `tendsto_oddMaxDegreeCoeff_atTop`).
- **Corollary 4.4 (`\label{cor: es for odd delta}`)**: arbitrarily large `3`-regular disconnected
  counterexample family (`counterexample_odd_maxDegree_disconnected`) and uniform asymptotic bound
  for connected graphs of odd maximum degree (`edgeStability_le_odd_maxDegree_asymptotic`).
- **Corollary 4.5**: asymptotic `(5 / 9 + ε) * n` upper bound for connected graphs
  (`edgeStability_le_five_ninths_add_eps`).

## Source correspondence

- Theorem 4.1, `\label{thm:mike&anders}` (`main.tex`,
  lines 282–293): `henning_yeo_even_maxMatchingSize`, `henning_yeo_odd_maxMatchingSize`,
  `exists_connected_regular_henning_yeo_even_tight`,
  `exists_connected_regular_henning_yeo_odd_tight`.
- Corollary 4.2, `\label{cor: es for regulars}` (`main.tex`,
  lines 297–319): `edgeStability_le_of_connected_regular_even`,
  `edgeStability_le_of_connected_regular_odd`,
  `exists_connected_regular_edgeStability_even_tight`,
  `exists_connected_regular_edgeStability_odd_tight`.
- Corollary 4.3, `\label{cor: es for even regulars at least 4}` and Figure 1, `\label{fig:Gk}`
  (`main.tex`, lines 323–465):
  `counterexample_even_maxDegree_ge_four_small_odd`,
  `not_edgeStability_le_of_regular_odd_card_lt`, `edgeStability_le_of_connected_even_maxDegree`,
  `edgeStability_le_iff_of_connected_even_maxDegree`,
  `edgeStability_le_of_connected_even_maxDegree_of_order_ge`,
  `fourRegularTightGraph_attains_even_maxDegree_bound`.
- Corollary 4.4, `\label{cor: es for odd delta}` (`main.tex`,
  lines 468–473): `counterexample_odd_maxDegree_disconnected`,
  `edgeStability_le_odd_maxDegree_asymptotic`.
- Monotonicity and limit of `f(k)` and Corollary 4.5 (`main.tex`,
  lines 475–494): `oddMaxDegreeCoeff`, `oddMaxDegreeCoeff_three`,
  `oddMaxDegreeCoeff_antitone_odd`, `tendsto_oddMaxDegreeCoeff_atTop`,
  `edgeStability_le_five_ninths_add_eps`.

## Formalization notes

- **Corollary 4.3** (`main.tex`, lines 323–328, `arXiv:2403.05254v2`) omits the small odd-order
  regular exceptions where `(n + 1) / 2` strictly exceeds `(1 - (k^2 + 4)/(2(k^2 + k + 2))) * n`:
  on `K_5` (`k = 4`, `n = 5`), `edgeStability = 3 > 30 / 11`
  (`counterexample_even_maxDegree_ge_four_small_odd`). Adding the necessary and sufficient side
  condition `¬ G.IsRegularOfDegree k ∨ Even n ∨ k^2 + k + 2 ≤ (k - 2) * n` repairs the corollary
  (`edgeStability_le_of_connected_even_maxDegree`, `not_edgeStability_le_of_regular_odd_card_lt`).
- **Corollary 4.4** (`main.tex`, lines 468–473, `arXiv:2403.05254v2`) omits connectedness: disjoint
  unions of `m` copies of the `16`-vertex connected `3`-regular Henning–Yeo tight graph violate
  `(f(3) + ε) * n` for arbitrarily large `n` (`counterexample_odd_maxDegree_disconnected`). Adding
  `G.Connected` yields the uniform asymptotic bound (`edgeStability_le_odd_maxDegree_asymptotic`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_05254

open Finset SimpleGraph

universe u

/-! ### 1. Theorem 4.1: Henning–Yeo Matching Bounds and Tightness -/

/-- **Henning–Yeo matching bound (even degree)**: for every finite connected `k`-regular simple
graph `G` with `2 ≤ k` and `Even k`,
`min (((k ^ 2 + 4) * |V|) / (2 * (k ^ 2 + k + 2))) ((|V| - 1) / 2) ≤ G.maxMatchingSize`. -/
theorem henning_yeo_even_maxMatchingSize {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hk : 2 ≤ k) (heven : Even k) :
    min (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2)))
        (((Fintype.card V : ℝ) - 1) / 2) ≤
      (G.maxMatchingSize : ℝ) :=
  hreg.henning_yeo_even hconn heven hk

/-- **Henning–Yeo matching bound (odd degree)**: for every finite connected `k`-regular simple
graph `G` with `2 ≤ k` and `Odd k`,
`((k ^ 3 - k ^ 2 - 2) * |V| - 2 * k + 2) / (2 * (k ^ 3 - 3 * k)) ≤ G.maxMatchingSize`. -/
theorem henning_yeo_odd_maxMatchingSize {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hk : 2 ≤ k) (hodd : Odd k) :
    (((k ^ 3 - k ^ 2 - 2 : ℝ) * Fintype.card V - 2 * k + 2) / (2 * (k ^ 3 - 3 * k))) ≤
      (G.maxMatchingSize : ℝ) := by
  have hk3 : 3 ≤ k := by obtain ⟨_, rfl⟩ := hodd; omega
  exact hreg.henning_yeo_odd hconn hodd hk3

/-- **Henning–Yeo tightness (even degree)**: for every even `k ≥ 2`, there exists a finite
connected `k`-regular simple graph attaining equality in `henning_yeo_even_maxMatchingSize`. -/
theorem exists_connected_regular_henning_yeo_even_tight {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree k ∧
        (G.maxMatchingSize : ℝ) =
          min (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2)))
            (((Fintype.card V : ℝ) - 1) / 2) := by
  classical
  obtain ⟨V, hfin, G, hlf, hconn, hreg, heq⟩ :=
    SimpleGraph.exists_connected_regular_henning_yeo_even_eq.{u} heven hk
  refine ⟨V, hfin, G, inferInstance, hconn, ?_, heq⟩
  convert hreg

/-- **Henning–Yeo tightness (odd degree)**: for every odd `k` with `2 ≤ k`, there exists a finite
connected `k`-regular simple graph attaining equality in `henning_yeo_odd_maxMatchingSize`. -/
theorem exists_connected_regular_henning_yeo_odd_tight {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree k ∧
        (G.maxMatchingSize : ℝ) =
          (((k ^ 3 - k ^ 2 - 2 : ℝ) * Fintype.card V - 2 * k + 2) / (2 * (k ^ 3 - 3 * k))) := by
  classical
  have hk3 : 3 ≤ k := by obtain ⟨_, rfl⟩ := hodd; omega
  obtain ⟨V, hfin, G, hlf, hconn, hreg, heq⟩ :=
    SimpleGraph.exists_connected_regular_henning_yeo_odd_eq.{u} hodd hk3
  refine ⟨V, hfin, G, inferInstance, hconn, ?_, heq⟩
  convert hreg

/-! ### 2. Corollary 4.2: Δ-Edge Stability Bounds and Tightness for Regular Graphs -/

/-- For every finite `k`-regular simple graph `G` with `1 ≤ k`, `edgeStability G` and
`G.maxMatchingSize` sum to `Fintype.card V`. -/
theorem edgeStability_add_maxMatchingSize_of_isRegularOfDegree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hreg : G.IsRegularOfDegree k) :
    edgeStability G + G.maxMatchingSize = Fintype.card V := by
  cases isEmpty_or_nonempty V with
  | inl hE =>
    have hm : G.maxMatchingSize = 0 := by
      have h2 := G.two_mul_maxMatchingSize_le_card
      rw [Fintype.card_eq_zero] at h2
      omega
    have hes : edgeStability G = 0 :=
      Nat.eq_zero_of_le_zero (edgeStability_le_card_of_isMitigatingSet (S := ∅)
        (isMitigatingSet_iff.mpr ⟨by simp, fun v ↦ hE.elim v⟩))
    rw [hes, hm, Fintype.card_eq_zero]
  | inr hne =>
    obtain ⟨v₀⟩ := hne
    have hdeg_pos : 0 < G.degree v₀ := by rw [hreg v₀]; omega
    obtain ⟨w₀, hw₀⟩ := G.degree_pos_iff_nonempty.mp hdeg_pos
    have hG : G ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨v₀, w₀, hw₀⟩
    have hcore : core G = Finset.univ := core_eq_univ_of_isRegularOfDegree hreg
    let hiso : G.induce (core G : Set V) ≃g G :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (hcore ▸ Finset.mem_univ v)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    have hadd := edgeStability_add_maxMatchingSize_core hG
    rwa [maxMatchingSize_congr hiso, hcore, Finset.card_univ] at hadd

private lemma edgeStability_real_eq_of_isRegularOfDegree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hreg : G.IsRegularOfDegree k) :
    (edgeStability G : ℝ) = (Fintype.card V : ℝ) - (G.maxMatchingSize : ℝ) := by
  have h : (edgeStability G : ℝ) + (G.maxMatchingSize : ℝ) = Fintype.card V := by
    exact_mod_cast edgeStability_add_maxMatchingSize_of_isRegularOfDegree hk hreg
  linarith

private lemma odd_denom_pos {k : ℕ} (hk : 2 ≤ k) :
    (0 : ℝ) < 2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  rw [show (k : ℝ) ^ 3 - 3 * (k : ℝ) = (k : ℝ) * ((k : ℝ) ^ 2 - 3) by ring]
  exact mul_pos zero_lt_two (mul_pos (by linarith) (by linarith))

/-- **Regular Δ-edge stability upper bound (even degree)**: for every finite connected `k`-regular
simple graph `G` with `2 ≤ k` and `Even k`,
`edgeStability G ≤ max ((1 - (k ^ 2 + 4) / (2 * (k ^ 2 + k + 2))) * |V|) ((|V| + 1) / 2)`. -/
theorem edgeStability_le_of_connected_regular_even {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hk : 2 ≤ k) (heven : Even k) :
    (edgeStability G : ℝ) ≤
      max ((1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V)
        (((Fintype.card V : ℝ) + 1) / 2) := by
  rw [edgeStability_real_eq_of_isRegularOfDegree (by omega) hreg]
  have hhy := henning_yeo_even_maxMatchingSize hconn hreg hk heven
  rcases min_cases (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2)))
      (((Fintype.card V : ℝ) - 1) / 2) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hhy
    refine le_trans ?_ (le_max_left _ _)
    have hid : (Fintype.card V : ℝ) -
        (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2))) =
        (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V := by ring
    linarith
  · rw [hmin] at hhy
    exact le_trans (by linarith) (le_max_right _ _)

/-- **Regular Δ-edge stability upper bound (odd degree)**: for every finite connected `k`-regular
simple graph `G` with `3 ≤ k` and `Odd k`,
`edgeStability G ≤ ((k ^ 3 + k ^ 2 - 6 * k + 2) * |V| + 2 * k - 2) / (2 * (k ^ 3 - 3 * k))`. -/
theorem edgeStability_le_of_connected_regular_odd {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hk : 3 ≤ k) (hodd : Odd k) :
    (edgeStability G : ℝ) ≤
      (((k ^ 3 + k ^ 2 - 6 * k + 2 : ℝ) * Fintype.card V + 2 * k - 2) /
        (2 * (k ^ 3 - 3 * k))) := by
  rw [edgeStability_real_eq_of_isRegularOfDegree (by omega) hreg]
  have hhy := henning_yeo_odd_maxMatchingSize hconn hreg (by omega) hodd
  have hden : (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) ≠ 0 := (odd_denom_pos (by omega)).ne'
  have hid : (Fintype.card V : ℝ) -
      (((k ^ 3 - k ^ 2 - 2 : ℝ) * Fintype.card V - 2 * k + 2) / (2 * (k ^ 3 - 3 * k))) =
      (((k ^ 3 + k ^ 2 - 6 * k + 2 : ℝ) * Fintype.card V + 2 * k - 2) /
        (2 * (k ^ 3 - 3 * k))) := by
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    ring
  linarith

/-- **Tightness of the even-degree regular Δ-edge stability bound**: for every even `k ≥ 2`, there
exists a finite connected `k`-regular simple graph attaining equality in
`edgeStability_le_of_connected_regular_even`. -/
theorem exists_connected_regular_edgeStability_even_tight {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree k ∧
        (edgeStability G : ℝ) =
          max ((1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V)
            (((Fintype.card V : ℝ) + 1) / 2) := by
  obtain ⟨V, hfin, G, hdec, hconn, hreg, hmax⟩ :=
    exists_connected_regular_henning_yeo_even_tight.{u} hk heven
  refine ⟨V, hfin, G, hdec, hconn, hreg, ?_⟩
  rw [edgeStability_real_eq_of_isRegularOfDegree (by omega) hreg, hmax]
  rcases min_cases (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2)))
      (((Fintype.card V : ℝ) - 1) / 2) with ⟨hmin, hle⟩ | ⟨hmin, hlt⟩
  · rw [hmin, max_eq_left]
    · ring
    · linarith [show (Fintype.card V : ℝ) -
        (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2))) =
        (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V by ring]
  · rw [hmin, max_eq_right]
    · ring
    · linarith [show (Fintype.card V : ℝ) -
        (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2))) =
        (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V by ring]

/-- **Tightness of the odd-degree regular Δ-edge stability bound**: for every odd `k ≥ 3`, there
exists a finite connected `k`-regular simple graph attaining equality in
`edgeStability_le_of_connected_regular_odd`. -/
theorem exists_connected_regular_edgeStability_odd_tight {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree k ∧
        (edgeStability G : ℝ) =
          (((k ^ 3 + k ^ 2 - 6 * k + 2 : ℝ) * Fintype.card V + 2 * k - 2) /
            (2 * (k ^ 3 - 3 * k))) := by
  obtain ⟨V, hfin, G, hdec, hconn, hreg, hmax⟩ :=
    exists_connected_regular_henning_yeo_odd_tight.{u} (by omega) hodd
  refine ⟨V, hfin, G, hdec, hconn, hreg, ?_⟩
  have hden : (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) ≠ 0 := (odd_denom_pos (by omega)).ne'
  rw [edgeStability_real_eq_of_isRegularOfDegree (by omega) hreg, hmax, eq_div_iff hden,
    sub_mul, div_mul_cancel₀ _ hden]
  ring

/-! ### 3. Corollary 4.3: Small Odd-Order Regular Counterexample, Sharp Repair, and Figure 1 -/

private lemma even_coeff_sub_half {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) ≤ 1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2)) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < 2 * ((k : ℝ) ^ 2 + k + 2) := by positivity
  have hid : (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) - 1 / 2 =
      ((k : ℝ) - 2) / (2 * ((k : ℝ) ^ 2 + k + 2)) := by
    field_simp [hden.ne']
    ring
  linarith [div_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 2) hden.le]

private lemma even_bound_sub_half_card_add_one {k n : ℕ} :
    (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * (n : ℝ) - ((n : ℝ) + 1) / 2 =
      (((k : ℝ) - 2) * (n : ℝ) - ((k : ℝ) ^ 2 + k + 2)) / (2 * ((k : ℝ) ^ 2 + k + 2)) := by
  have hden : (2 * ((k : ℝ) ^ 2 + k + 2)) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- **Small odd-order regular counterexample on `K_5`**: the complete graph
`⊤ : SimpleGraph (Fin 5)` is connected of order `5` with even maximum degree `4`, yet
`edgeStability K_5 = 3 > 30 / 11 = (1 - (4^2 + 4) / (2 * (4^2 + 4 + 2))) * 5`. -/
theorem counterexample_even_maxDegree_ge_four_small_odd :
    let G : SimpleGraph (Fin 5) := ⊤
    G.Connected ∧
      G.maxDegree = 4 ∧
      Even G.maxDegree ∧
      4 ≤ G.maxDegree ∧
      edgeStability G = 3 ∧
      (1 - ((G.maxDegree : ℝ) ^ 2 + 4) /
          (2 * ((G.maxDegree : ℝ) ^ 2 + G.maxDegree + 2))) * Fintype.card (Fin 5) <
        (edgeStability G : ℝ) := by
  intro G
  have hreg : G.IsRegularOfDegree 4 := by
    simpa [G] using (IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree _)
  have hmax : G.maxDegree = 4 := hreg.maxDegree_eq
  have hm : G.maxMatchingSize = 2 := by
    apply le_antisymm
    · have h2 := G.two_mul_maxMatchingSize_le_card
      rw [Fintype.card_fin] at h2
      omega
    · let M : Finset (Sym2 (Fin 5)) := {s(0, 1), s(2, 3)}
      have hM : G.IsMatchingSet (M : Set (Sym2 (Fin 5))) := by
        refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
        · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl <;> decide
        · simp only [M, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
          · exact False.elim (hne rfl)
          · rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
          · rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
          · exact False.elim (hne rfl)
      have hcard : M.card = 2 := by decide
      exact hcard ▸ hM.card_le_maxMatchingSize
  have hes : edgeStability G = 3 := by
    have hadd := edgeStability_add_maxMatchingSize_of_isRegularOfDegree (k := 4) (by decide) hreg
    rw [hm, Fintype.card_fin] at hadd
    omega
  refine ⟨connected_top, hmax, hmax ▸ ⟨2, rfl⟩, by omega, hes, ?_⟩
  rw [hmax, hes, Fintype.card_fin]
  norm_num

/-- **Characterization of small odd-order regular exceptions**: for every finite `k`-regular
graph `G` (`2 ≤ k`) of odd order `n = Fintype.card V` satisfying `(k - 2) * n < k ^ 2 + k + 2`,
the quantity `(1 - (k^2 + 4) / (2 * (k^2 + k + 2))) * n` is strictly smaller than
`edgeStability G`. -/
theorem not_edgeStability_le_of_regular_odd_card_lt {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 2 ≤ k) (hodd : Odd (Fintype.card V))
    (hlt : (k - 2) * Fintype.card V < k ^ 2 + k + 2) :
    (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V <
      (edgeStability G : ℝ) := by
  have hadd := edgeStability_add_maxMatchingSize_of_isRegularOfDegree (by omega) hreg
  have h2m := G.two_mul_maxMatchingSize_le_card
  obtain ⟨m, hm_odd⟩ := hodd
  have hes_ge : Fintype.card V + 1 ≤ 2 * edgeStability G := by omega
  have hes_real : ((Fintype.card V : ℝ) + 1) / 2 ≤ (edgeStability G : ℝ) := by
    have hcast : (Fintype.card V : ℝ) + 1 ≤ 2 * (edgeStability G : ℝ) := by exact_mod_cast hes_ge
    linarith
  have hlt_real : ((k : ℝ) - 2) * (Fintype.card V : ℝ) < (k : ℝ) ^ 2 + k + 2 := by
    have hcast : (((k - 2) * Fintype.card V : ℕ) : ℝ) < ((k ^ 2 + k + 2 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    push_cast [Nat.cast_sub hk] at hcast
    exact hcast
  have hden : (0 : ℝ) < 2 * ((k : ℝ) ^ 2 + k + 2) := by positivity
  have hdiff := even_bound_sub_half_card_add_one (k := k) (n := Fintype.card V)
  have hneg : (((k : ℝ) - 2) * (Fintype.card V : ℝ) - ((k : ℝ) ^ 2 + k + 2)) /
      (2 * ((k : ℝ) ^ 2 + k + 2)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden
  linarith

/-- **Connected even-maximum-degree upper bound**: for every finite connected simple graph `G` of
even maximum degree `k ≥ 4`, if `G` is not `k`-regular, has even order, or has order satisfying
`k ^ 2 + k + 2 ≤ (k - 2) * |V|`, then
`edgeStability G ≤ (1 - (k ^ 2 + 4) / (2 * (k ^ 2 + k + 2))) * |V|`. -/
theorem edgeStability_le_of_connected_even_maxDegree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected)
    (hk_eq : G.maxDegree = k) (hk : 4 ≤ k) (heven : Even k)
    (hcond : ¬ G.IsRegularOfDegree k ∨ Even (Fintype.card V) ∨
      k ^ 2 + k + 2 ≤ (k - 2) * Fintype.card V) :
    (edgeStability G : ℝ) ≤
      (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V := by
  have hk2 : 2 ≤ k := by omega
  have hG_ne : G ≠ ⊥ := G.maxDegree_eq_zero_iff.not.mp (by omega)
  let c : ℝ := 1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))
  have hc_half : (1 / 2 : ℝ) ≤ c := even_coeff_sub_half hk2
  by_cases hpar : ¬ G.IsRegularOfDegree k ∨ Even (Fintype.card V)
  · have hEvenR : Even (Fintype.card (regularizationVerts G)) := by
      rcases hpar with hnotreg | hevenV
      · exact even_card_regularization_of_not_isRegular (hk_eq ▸ hnotreg)
      · rw [card_regularizationVerts]
        exact hevenV.mul_left _
    have hconnR : (regularization G).Connected := connected_regularization hconn
    have hregR : (regularization G).IsRegularOfDegree k :=
      hk_eq ▸ isRegularOfDegree_regularization G
    have hcorR := edgeStability_le_of_connected_regular_even hconnR hregR hk2 heven
    have hR_le : (edgeStability (regularization G) : ℝ) ≤
        c * Fintype.card (regularizationVerts G) := by
      rcases le_max_iff.mp hcorR with hleft | hright
      · exact hleft
      · have h2R : 2 * edgeStability (regularization G) ≤
            Fintype.card (regularizationVerts G) + 1 := by
          have h2R_real : (2 : ℝ) * (edgeStability (regularization G) : ℝ) ≤
              (Fintype.card (regularizationVerts G) : ℝ) + 1 := by linarith
          exact_mod_cast h2R_real
        obtain ⟨m, hm⟩ := hEvenR
        have h2R_even : 2 * edgeStability (regularization G) ≤
            Fintype.card (regularizationVerts G) := by omega
        have hhalfR : (edgeStability (regularization G) : ℝ) ≤
            (1 / 2 : ℝ) * Fintype.card (regularizationVerts G) := by
          have hcast : (2 : ℝ) * (edgeStability (regularization G) : ℝ) ≤
              Fintype.card (regularizationVerts G) := by exact_mod_cast h2R_even
          linarith
        exact hhalfR.trans (mul_le_mul_of_nonneg_right hc_half (Nat.cast_nonneg _))
    exact edgeStability_le_of_regularization_le hG_ne hR_le
  · push Not at hpar
    obtain ⟨hregG, hnotEven⟩ := hpar
    have hord : k ^ 2 + k + 2 ≤ (k - 2) * Fintype.card V := by
      rcases hcond with h1 | h2 | h3
      · exact False.elim (h1 hregG)
      · exact False.elim (Nat.not_even_iff_odd.mpr hnotEven h2)
      · exact h3
    have hcorG := edgeStability_le_of_connected_regular_even hconn hregG hk2 heven
    have hord_real : (k : ℝ) ^ 2 + k + 2 ≤ ((k : ℝ) - 2) * (Fintype.card V : ℝ) := by
      have hcast : ((k ^ 2 + k + 2 : ℕ) : ℝ) ≤ (((k - 2) * Fintype.card V : ℕ) : ℝ) := by
        exact_mod_cast hord
      push_cast [Nat.cast_sub hk2] at hcast
      exact hcast
    have hden : (0 : ℝ) < 2 * ((k : ℝ) ^ 2 + k + 2) := by positivity
    have hdiff := even_bound_sub_half_card_add_one (k := k) (n := Fintype.card V)
    have hnonneg : 0 ≤ (((k : ℝ) - 2) * (Fintype.card V : ℝ) - ((k : ℝ) ^ 2 + k + 2)) /
        (2 * ((k : ℝ) ^ 2 + k + 2)) :=
      div_nonneg (by linarith) hden.le
    have hmax_le : ((Fintype.card V : ℝ) + 1) / 2 ≤ c * Fintype.card V := by
      dsimp [c]
      linarith
    exact hcorG.trans (max_le le_rfl hmax_le)

/-- **Necessary and sufficient criterion for the even-maximum-degree bound**: for a connected
finite simple graph `G` of even maximum degree `k ≥ 4`, the bound
`edgeStability G ≤ (1 - (k ^ 2 + 4) / (2 * (k ^ 2 + k + 2))) * |V|` holds if and only if `G` is
non-regular, has even order, or satisfies `k ^ 2 + k + 2 ≤ (k - 2) * |V|`. -/
theorem edgeStability_le_iff_of_connected_even_maxDegree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected)
    (hk_eq : G.maxDegree = k) (hk : 4 ≤ k) (heven : Even k) :
    (edgeStability G : ℝ) ≤
        (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V ↔
      (¬ G.IsRegularOfDegree k ∨ Even (Fintype.card V) ∨
        k ^ 2 + k + 2 ≤ (k - 2) * Fintype.card V) := by
  refine ⟨fun hle ↦ ?_, edgeStability_le_of_connected_even_maxDegree hconn hk_eq hk heven⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hreg, hnotEven, hlt⟩ := hnot
  have hgt := not_edgeStability_le_of_regular_odd_card_lt hreg (by omega)
    hnotEven hlt
  linarith

/-- **Order-threshold form of the connected even-maximum-degree bound**: for every finite connected
simple graph `G` of even maximum degree `k ≥ 4` and order satisfying
`k ^ 2 + k + 2 ≤ (k - 2) * |V|`,
`edgeStability G ≤ (1 - (k ^ 2 + 4) / (2 * (k ^ 2 + k + 2))) * |V|`. -/
theorem edgeStability_le_of_connected_even_maxDegree_of_order_ge {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected)
    (hk_eq : G.maxDegree = k) (hk : 4 ≤ k) (heven : Even k)
    (hord : k ^ 2 + k + 2 ≤ (k - 2) * Fintype.card V) :
    (edgeStability G : ℝ) ≤
      (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) * Fintype.card V :=
  edgeStability_le_of_connected_even_maxDegree hconn hk_eq hk heven (Or.inr (Or.inr hord))

/-- **Attainment of the `4`-regular bound on `fourRegularTightGraph m`**: for every `m ≥ 2`,
`fourRegularTightGraph m` is `2`-vertex-connected of maximum degree `4`, satisfies the order
threshold `4 ^ 2 + 4 + 2 ≤ (4 - 2) * |V|`, attains exact equality in
`edgeStability_le_of_connected_even_maxDegree`, and strictly exceeds `(|V| + 1) / 2`. -/
theorem fourRegularTightGraph_attains_even_maxDegree_bound {m : ℕ} (hm : 2 ≤ m) :
    let G := fourRegularTightGraph m
    let n := Fintype.card (Fin m ⊕ (Fin m × Bool × Fin 5))
    G.IsVertexConnected 2 ∧
      G.maxDegree = 4 ∧
      4 ^ 2 + 4 + 2 ≤ (4 - 2) * n ∧
      (edgeStability G : ℝ) =
        (1 - (4 ^ 2 + 4 : ℝ) / (2 * (4 ^ 2 + 4 + 2))) * (n : ℝ) ∧
      ((n : ℝ) + 1) / 2 < (edgeStability G : ℝ) := by
  intro G n
  have _ : Nonempty (Fin m ⊕ (Fin m × Bool × Fin 5)) := ⟨.inl ⟨0, by omega⟩⟩
  have hmax : G.maxDegree = 4 := (isRegularOfDegree_fourRegularTightGraph m).maxDegree_eq
  have hn : n = 11 * m := card_fourRegularTightVerts m
  have hes : edgeStability G = 6 * m := edgeStability_fourRegularTightGraph m
  refine ⟨isVertexConnected_two_fourRegularTightGraph hm, hmax, by omega, ?_, ?_⟩
  · rw [hes, hn]
    push_cast
    ring
  · have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hes, hn]
    push_cast
    linarith

/-! ### 4. Properties of `f(k)` (`oddMaxDegreeCoeff`) -/

/-- The asymptotic coefficient
`f(k) = (k ^ 3 + k ^ 2 - 6 * k + 2) / (2 * (k ^ 3 - 3 * k))` in the Δ-edge stability bound for
connected graphs of odd maximum degree `k` (for `k ≥ 2`, and in particular every odd `k ≥ 3`, the
denominator `2 * (k ^ 3 - 3 * k)` is strictly positive). -/
noncomputable def oddMaxDegreeCoeff (k : ℕ) : ℝ :=
  ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) / (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ)))

/-- Definitional unfolding of `oddMaxDegreeCoeff`. -/
lemma oddMaxDegreeCoeff_def (k : ℕ) :
    oddMaxDegreeCoeff k =
      ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) /
        (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) := by
  rfl

/-- At `k = 3`, `oddMaxDegreeCoeff 3 = 5 / 9`. -/
@[simp]
theorem oddMaxDegreeCoeff_three : oddMaxDegreeCoeff 3 = 5 / 9 := by
  rw [oddMaxDegreeCoeff_def]
  norm_num

private lemma oddMaxDegreeCoeff_sub_half {k : ℕ} (hk : 2 ≤ k) :
    oddMaxDegreeCoeff k - 1 / 2 =
      (((k : ℝ) - 1) * ((k : ℝ) - 2)) / (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) := by
  have hden : (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) ≠ 0 := (odd_denom_pos hk).ne'
  rw [oddMaxDegreeCoeff_def, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- **Antitonicity of `oddMaxDegreeCoeff` across odd degrees `k ≥ 3`**: for odd `k₁, k₂` with
`3 ≤ k₁` and `k₁ ≤ k₂`, `oddMaxDegreeCoeff k₂ ≤ oddMaxDegreeCoeff k₁`. -/
theorem oddMaxDegreeCoeff_antitone_odd {k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (hodd₁ : Odd k₁)
    (hodd₂ : Odd k₂) (hle : k₁ ≤ k₂) :
    oddMaxDegreeCoeff k₂ ≤ oddMaxDegreeCoeff k₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hden₁ : (0 : ℝ) < 2 * ((k₁ : ℝ) ^ 3 - 3 * (k₁ : ℝ)) := odd_denom_pos (by omega)
    have hden₂ : (0 : ℝ) < 2 * ((k₂ : ℝ) ^ 3 - 3 * (k₂ : ℝ)) := odd_denom_pos (by omega)
    have hdiff : oddMaxDegreeCoeff k₁ - oddMaxDegreeCoeff k₂ =
        (oddMaxDegreeCoeff k₁ - 1 / 2) - (oddMaxDegreeCoeff k₂ - 1 / 2) := by ring
    rw [oddMaxDegreeCoeff_sub_half (by omega), oddMaxDegreeCoeff_sub_half (by omega)] at hdiff
    have hfrac : (((k₁ : ℝ) - 1) * ((k₁ : ℝ) - 2)) / (2 * ((k₁ : ℝ) ^ 3 - 3 * (k₁ : ℝ))) -
        (((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 2)) / (2 * ((k₂ : ℝ) ^ 3 - 3 * (k₂ : ℝ))) =
        (2 * (((k₁ : ℝ) - 1) * ((k₁ : ℝ) - 2) * ((k₂ : ℝ) ^ 3 - 3 * (k₂ : ℝ)) -
          ((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 2) * ((k₁ : ℝ) ^ 3 - 3 * (k₁ : ℝ)))) /
          ((2 * ((k₁ : ℝ) ^ 3 - 3 * (k₁ : ℝ))) * (2 * ((k₂ : ℝ) ^ 3 - 3 * (k₂ : ℝ)))) := by
      rw [div_sub_div _ _ hden₁.ne' hden₂.ne']
      ring
    have hnum_nonneg : 0 ≤ ((k₁ : ℝ) - 1) * ((k₁ : ℝ) - 2) * ((k₂ : ℝ) ^ 3 - 3 * (k₂ : ℝ)) -
        ((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 2) * ((k₁ : ℝ) ^ 3 - 3 * (k₁ : ℝ)) := by
      by_cases hk1_eq : k₁ = 3
      · subst hk1_eq
        have hk2_ge : 5 ≤ k₂ := by
          obtain ⟨t, rfl⟩ := hodd₂
          omega
        let w : ℝ := (k₂ : ℝ) - 5
        have hw : 0 ≤ w := by dsimp [w]; exact sub_nonneg.mpr (by exact_mod_cast hk2_ge)
        have hpoly : ((3 : ℝ) - 1) * ((3 : ℝ) - 2) * ((k₂ : ℝ) ^ 3 - 3 * (k₂ : ℝ)) -
            ((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 2) * ((3 : ℝ) ^ 3 - 3 * (3 : ℝ)) =
            (w + 2) * (2 + 8 * w + 2 * w ^ 2) := by
          dsimp [w]
          ring
        push_cast
        rw [hpoly]
        positivity
      · have hk1_ge : 5 ≤ k₁ := by
          obtain ⟨t, rfl⟩ := hodd₁
          omega
        let u : ℝ := (k₁ : ℝ) - 4
        let w : ℝ := (k₂ : ℝ) - 4
        have hu : 0 ≤ u := by
          dsimp [u]; exact sub_nonneg.mpr (by exact_mod_cast (by omega : 4 ≤ k₁))
        have hw : 0 ≤ w := by
          dsimp [w]; exact sub_nonneg.mpr (by exact_mod_cast (by omega : 4 ≤ k₂))
        have hsub : 0 ≤ w - u := by
          dsimp [u, w]
          linarith [show (k₁ : ℝ) ≤ (k₂ : ℝ) by exact_mod_cast hle]
        have hpoly : ((k₁ : ℝ) - 1) * ((k₁ : ℝ) - 2) * ((k₂ : ℝ) ^ 3 - 3 * (k₂ : ℝ)) -
            ((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 2) * ((k₁ : ℝ) ^ 3 - 3 * (k₁ : ℝ)) =
            (w - u) * (10 + 20 * (u + w) + 6 * (u + w) ^ 2 + 9 * u * w +
              5 * (u + w) * u * w + u ^ 2 * w ^ 2) := by
          dsimp [u, w]
          ring
        rw [hpoly]
        positivity
    have hnonneg : 0 ≤ oddMaxDegreeCoeff k₁ - oddMaxDegreeCoeff k₂ := by
      rw [hdiff, hfrac]
      exact div_nonneg (mul_nonneg zero_le_two hnum_nonneg) (mul_pos hden₁ hden₂).le
    linarith

/-- **Asymptotic limit of `oddMaxDegreeCoeff`**: `lim_{k → ∞} oddMaxDegreeCoeff k = 1 / 2`. -/
theorem tendsto_oddMaxDegreeCoeff_atTop :
    Filter.Tendsto oddMaxDegreeCoeff Filter.atTop (nhds (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (⌈1 / ε⌉₊ + 1), fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk_ceil : ⌈1 / ε⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hden : (0 : ℝ) < 2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ)) := odd_denom_pos hk2
  have hsub := oddMaxDegreeCoeff_sub_half hk2
  have hnonneg : 0 ≤ oddMaxDegreeCoeff k - 1 / 2 := by
    rw [hsub]
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have hle_inv : oddMaxDegreeCoeff k - 1 / 2 ≤ 1 / (k : ℝ) := by
    rw [hsub, div_le_div_iff₀ hden hk_pos]
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  have hinv_lt : 1 / (k : ℝ) < ε := by
    have hlt : 1 / ε < (k : ℝ) := by
      calc 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
        _ ≤ (k : ℝ) := by exact_mod_cast hk_ceil
    exact (div_lt_iff₀ hk_pos).mpr ((div_lt_iff₀ hε).mp hlt |>.trans_eq (mul_comm _ _))
  rw [Real.dist_eq, abs_of_nonneg hnonneg]
  exact hle_inv.trans_lt hinv_lt

/-! ### 5. Corollary 4.4: Disconnected Counterexample and Connected Asymptotic Bound -/

private def disjointCopies {V₀ : Type*} (m : ℕ) (H : SimpleGraph V₀) :
    SimpleGraph (Fin m × V₀) where
  Adj p q := p.1 = q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ H.irrefl h.2⟩

private instance instDecidableRelDisjointCopies {V₀ : Type*} (m : ℕ) (H : SimpleGraph V₀)
    [DecidableRel H.Adj] : DecidableRel (disjointCopies m H).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ H.Adj p.2 q.2))

private lemma isRegularOfDegree_disjointCopies {V₀ : Type*} [Fintype V₀] (m : ℕ)
    {H : SimpleGraph V₀} [DecidableRel H.Adj] {k : ℕ} (hreg : H.IsRegularOfDegree k) :
    (disjointCopies m H).IsRegularOfDegree k := by
  rintro ⟨i, v⟩
  rw [← card_neighborFinset_eq_degree, ← hreg v, ← card_neighborFinset_eq_degree]
  let emb : V₀ ↪ Fin m × V₀ := ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hset : (disjointCopies m H).neighborFinset (i, v) = (H.neighborFinset v).map emb := by
    ext ⟨j, w⟩
    simp only [mem_neighborFinset, Finset.mem_map]
    exact ⟨fun ⟨hij, hadj⟩ ↦ ⟨w, hadj, Prod.ext hij rfl⟩,
      fun ⟨w', hadj, heq⟩ ↦ by cases heq; exact ⟨rfl, hadj⟩⟩
  rw [hset, Finset.card_map]

private lemma mul_edgeStability_le_disjointCopies {V₀ : Type*} [Fintype V₀] (m : ℕ)
    {H : SimpleGraph V₀} [DecidableRel H.Adj] {k : ℕ} (hH : H ≠ ⊥)
    (hreg : H.IsRegularOfDegree k) :
    m * edgeStability H ≤ edgeStability (disjointCopies m H) := by
  by_cases hm : m = 0
  · subst hm; simp
  · classical
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨u₀, v₀, hadj₀⟩ := ne_bot_iff_exists_adj.mp hH
    have hGm_ne : disjointCopies m H ≠ ⊥ :=
      ne_bot_iff_exists_adj.mpr ⟨(⟨0, hm_pos⟩, u₀), (⟨0, hm_pos⟩, v₀), ⟨rfl, hadj₀⟩⟩
    obtain ⟨S, hS, hScard⟩ := exists_isMitigatingSet_card_eq_edgeStability hGm_ne
    have hcoreGm : core (disjointCopies m H) = Finset.univ :=
      core_eq_univ_of_isRegularOfDegree (isRegularOfDegree_disjointCopies m hreg)
    let emb (i : Fin m) : V₀ ↪ Fin m × V₀ := ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let Si (i : Fin m) : Finset (Sym2 V₀) :=
      Finset.univ.filter fun e ↦ (emb i).sym2Map e ∈ S
    have hSi_mit : ∀ i : Fin m, IsMitigatingSet H (Si i : Set (Sym2 V₀)) := fun i ↦ by
      have hsub : (Si i : Set (Sym2 V₀)) ⊆ H.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        exact (hS.subset_edgeSet (Finset.mem_filter.mp he).2).2
      refine (isMitigatingSet_iff_exists_incidence hH hsub).mpr fun v _ ↦ ?_
      obtain ⟨e', he'S, hve'⟩ := (isMitigatingSet_iff_exists_incidence hGm_ne hS.subset_edgeSet).mp
        hS (i, v) (hcoreGm ▸ Finset.mem_univ _)
      obtain ⟨⟨j, w⟩, rfl⟩ := Sym2.mem_iff_exists.mp hve'
      have hedge : (disjointCopies m H).Adj (i, v) (j, w) := hS.subset_edgeSet he'S
      obtain ⟨hij, hadj⟩ : i = j ∧ H.Adj v w := hedge
      subst hij
      exact ⟨s(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'S⟩, Sym2.mem_mk_left v w⟩
    let T (i : Fin m) : Finset (Sym2 (Fin m × V₀)) := (Si i).map (emb i).sym2Map
    have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint T :=
      fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun e' h₁ h₂ ↦ by
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h₁
        obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h₂
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        have hin : (i₁, a₁) ∈ ((emb i₂).sym2Map s(a₂, b₂)) := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hin with h | h <;> exact hne (Prod.mk.inj h).1
    have hbiUnion_sub : Finset.univ.biUnion T ⊆ S := fun e' he' ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp he).2
    calc m * edgeStability H
        = ∑ _i : Fin m, edgeStability H := by simp
      _ ≤ ∑ i : Fin m, (T i).card := Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.card_map]; exact edgeStability_le_card_of_isMitigatingSet (hSi_mit i)
      _ = (Finset.univ.biUnion T).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hbiUnion_sub
      _ = edgeStability (disjointCopies m H) := hScard

/-- **Disconnected `3`-regular counterexample family**: there exists `ε > 0` such that for every
`N₀ : ℕ`, there is a finite disconnected `3`-regular graph `G` of order `≥ N₀` with odd maximum
degree `3` satisfying `(oddMaxDegreeCoeff G.maxDegree + ε) * |V| < edgeStability G`. -/
theorem counterexample_odd_maxDegree_disconnected :
    ∃ ε > (0 : ℝ), ∀ N₀ : ℕ,
      ∃ (W : Type u) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
        N₀ ≤ Fintype.card W ∧ G ≠ ⊥ ∧ ¬ G.Connected ∧ G.maxDegree = 3 ∧ Odd G.maxDegree ∧
          (oddMaxDegreeCoeff G.maxDegree + ε) * Fintype.card W < (edgeStability G : ℝ) := by
  classical
  obtain ⟨V₀, hfin₀, H, hdec₀, hconnH, hregH, hesH⟩ :=
    exists_connected_regular_edgeStability_odd_tight.{0} (k := 3) (by decide) (by decide)
  let M : ℕ := Fintype.card V₀
  obtain ⟨v₀⟩ := hconnH.nonempty
  have _ : Nonempty V₀ := ⟨v₀⟩
  have hM_pos : 0 < M := Fintype.card_pos
  have hdeg_pos : 0 < H.degree v₀ := by rw [hregH v₀]; decide
  obtain ⟨w₀, hw₀⟩ := H.degree_pos_iff_nonempty.mp hdeg_pos
  have hH_ne : H ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨v₀, w₀, hw₀⟩
  have hesH' : (edgeStability H : ℝ) = (5 / 9 : ℝ) * (M : ℝ) + 1 / 9 := by
    change (edgeStability H : ℝ) = _ at hesH
    rw [hesH]
    dsimp [M]
    norm_num
    ring
  refine ⟨1 / (18 * (M : ℝ)), by positivity, fun N₀ ↦ ?_⟩
  let m : ℕ := N₀ + 2
  let G₀ := disjointCopies m H
  let G : SimpleGraph (ULift.{u} (Fin m × V₀)) := G₀.comap ULift.down
  let iso : G ≃g G₀ :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  have hregG₀ : G₀.IsRegularOfDegree 3 := isRegularOfDegree_disjointCopies m hregH
  have hregG : G.IsRegularOfDegree 3 := fun x ↦ (iso.degree_eq x).symm.trans (hregG₀ (iso x))
  have _ : Nonempty (ULift.{u} (Fin m × V₀)) := ⟨ULift.up (⟨0, by omega⟩, v₀)⟩
  have hmaxG : G.maxDegree = 3 := hregG.maxDegree_eq
  have hcardW : Fintype.card (ULift.{u} (Fin m × V₀)) = m * M := by
    rw [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
  have hN₀_le : N₀ ≤ Fintype.card (ULift.{u} (Fin m × V₀)) := by
    rw [hcardW]
    calc N₀ ≤ m := by omega
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * M := Nat.mul_le_mul_left m hM_pos
  have hG_ne : G ≠ ⊥ := G.maxDegree_eq_zero_iff.not.mp (by omega)
  have hnot_connG₀ : ¬ G₀.Connected := by
    intro hc
    obtain ⟨p⟩ := hc.preconnected (⟨0, by omega⟩, v₀) (⟨1, by omega⟩, v₀)
    have hwalk : ∀ {x y : Fin m × V₀}, G₀.Walk x y → x.1 = y.1 := by
      intro x y q
      induction q with
      | nil => rfl
      | cons hab _ ih => exact hab.1.trans ih
    exact absurd (congrArg Fin.val (hwalk p)) (by simp)
  have hnot_connG : ¬ G.Connected := fun hc ↦ hnot_connG₀ (iso.connected_iff.mp hc)
  have hes_ge : (m : ℝ) * (edgeStability H : ℝ) ≤ (edgeStability G : ℝ) := by
    rw [edgeStability_congr iso]
    exact_mod_cast mul_edgeStability_le_disjointCopies m hH_ne hregH
  refine ⟨ULift.{u} (Fin m × V₀), inferInstance, G, inferInstance, hN₀_le, hG_ne, hnot_connG,
    hmaxG, hmaxG ▸ ⟨1, rfl⟩, ?_⟩
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hm_pos_real : (0 : ℝ) < m := by positivity
  rw [hmaxG, oddMaxDegreeCoeff_three, hcardW, Nat.cast_mul]
  have hlhs : (5 / 9 + 1 / (18 * (M : ℝ))) * ((m : ℝ) * (M : ℝ)) =
      (5 / 9 : ℝ) * ((m : ℝ) * (M : ℝ)) + (m : ℝ) / 18 := by
    field_simp [hM_ne]
  rw [hlhs]
  rw [hesH'] at hes_ge
  linarith

private lemma card_le_two_of_connected_of_maxDegree_le_one {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hmax : G.maxDegree ≤ 1) :
    Fintype.card V ≤ 2 := by
  have htree : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Nat.card_coe_set_eq,
      Set.ncard_coe_finset] at h
  have hhand : 2 * G.edgeFinset.card ≤ Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v
        ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ (G.degree_le_maxDegree v).trans hmax
      _ = Fintype.card V := by simp
  omega

/-- **Asymptotic upper bound for connected graphs of odd maximum degree**: for every `ε > 0`,
there exists `N₀ : ℕ` such that every finite connected simple graph `G` of order `|V| ≥ N₀` with
odd maximum degree satisfies `edgeStability G ≤ (oddMaxDegreeCoeff G.maxDegree + ε) * |V|`. -/
theorem edgeStability_le_odd_maxDegree_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.Connected → Odd G.maxDegree →
        (edgeStability G : ℝ) ≤ (oddMaxDegreeCoeff G.maxDegree + ε) * Fintype.card V := by
  refine ⟨max 3 (⌈1 / (9 * ε)⌉₊ + 1), fun {V} _ G _ hn hconn hodd ↦ ?_⟩
  have hn3 : 3 ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hn_ceil : ⌈1 / (9 * ε)⌉₊ + 1 ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  have hk2 : 2 ≤ G.maxDegree := by
    by_contra hlt
    have := card_le_two_of_connected_of_maxDegree_le_one hconn (by omega)
    omega
  have hk3 : 3 ≤ G.maxDegree := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hG_ne : G ≠ ⊥ := G.maxDegree_eq_zero_iff.not.mp (by omega)
  let k := G.maxDegree
  let N := Fintype.card (regularizationVerts G)
  have hn_le_N : Fintype.card V ≤ N := card_le_card_regularizationVerts G
  have hN_pos : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by omega) hn_le_N
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have hcorR := edgeStability_le_of_connected_regular_odd (connected_regularization hconn)
    (isRegularOfDegree_regularization G) hk3 hodd
  have hden : (0 : ℝ) < 2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ)) := odd_denom_pos (by omega)
  have hsplit : (((k ^ 3 + k ^ 2 - 6 * k + 2 : ℝ) * (N : ℝ) + 2 * k - 2) /
      (2 * (k ^ 3 - 3 * k))) =
      (oddMaxDegreeCoeff k + ((k : ℝ) - 1) / (((k : ℝ) ^ 3 - 3 * (k : ℝ)) * (N : ℝ))) *
        (N : ℝ) := by
    rw [oddMaxDegreeCoeff_def]
    have hden' : ((k : ℝ) ^ 3 - 3 * (k : ℝ)) ≠ 0 := by linarith
    have hden2 : (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) ≠ 0 := hden.ne'
    rw [div_eq_iff hden2]
    have hcanc : ((k : ℝ) - 1) / (((k : ℝ) ^ 3 - 3 * (k : ℝ)) * (N : ℝ)) * (N : ℝ) =
        ((k : ℝ) - 1) / ((k : ℝ) ^ 3 - 3 * (k : ℝ)) := by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hN_pos.ne']
    have ht1 : (((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) /
          (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ)))) * (N : ℝ) * (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) =
        ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) * (N : ℝ) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hden2]
    have ht2 : (((k : ℝ) - 1) / ((k : ℝ) ^ 3 - 3 * (k : ℝ))) *
          (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) = 2 * ((k : ℝ) - 1) := by
      rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, div_mul_cancel₀ _ hden']
    have hsum : (((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) /
          (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) +
          ((k : ℝ) - 1) / (((k : ℝ) ^ 3 - 3 * (k : ℝ)) * (N : ℝ))) * (N : ℝ) *
          (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) =
        (((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) /
          (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ)))) * (N : ℝ) * (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) +
        (((k : ℝ) - 1) / ((k : ℝ) ^ 3 - 3 * (k : ℝ))) * (2 * ((k : ℝ) ^ 3 - 3 * (k : ℝ))) := by
      rw [add_mul, hcanc, add_mul]
    linarith [hsum, ht1, ht2]
  have hk_rem : ((k : ℝ) - 1) / ((k : ℝ) ^ 3 - 3 * (k : ℝ)) ≤ 1 / 9 := by
    have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hden_half : (0 : ℝ) < (k : ℝ) ^ 3 - 3 * (k : ℝ) := by linarith
    rw [div_le_div_iff₀ hden_half (by positivity)]
    have hfac : ((k : ℝ) ^ 3 - 3 * (k : ℝ)) * 1 - ((k : ℝ) - 1) * 9 =
        ((k : ℝ) - 3) * ((k : ℝ) ^ 2 + 3 * (k : ℝ) - 3) := by ring
    have hquad : (0 : ℝ) ≤ (k : ℝ) ^ 2 + 3 * (k : ℝ) - 3 := by nlinarith
    nlinarith
  have herr_le : ((k : ℝ) - 1) / (((k : ℝ) ^ 3 - 3 * (k : ℝ)) * (N : ℝ)) ≤ ε := by
    rw [div_mul_eq_div_div]
    have h1 : ((k : ℝ) - 1) / ((k : ℝ) ^ 3 - 3 * (k : ℝ)) / (N : ℝ) ≤
        (1 / 9 : ℝ) / (Fintype.card V : ℝ) := by
      have hN_ge : (Fintype.card V : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le_N
      exact (div_le_div_of_nonneg_right hk_rem hN_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hn_pos hN_ge)
    have hlt : 1 / (9 * ε) < (Fintype.card V : ℝ) := by
      calc 1 / (9 * ε) ≤ (⌈1 / (9 * ε)⌉₊ : ℝ) := Nat.le_ceil _
        _ < ((⌈1 / (9 * ε)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
        _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_ceil
    have h2 : (1 / 9 : ℝ) / (Fintype.card V : ℝ) ≤ ε := by
      rw [div_div, div_le_iff₀ (mul_pos (by positivity) hn_pos)]
      have h3 : 1 < ε * (9 * (Fintype.card V : ℝ)) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 9 * ε)).mp hlt
        linarith
      linarith
    exact h1.trans h2
  have hR_le : (edgeStability (regularization G) : ℝ) ≤ (oddMaxDegreeCoeff k + ε) * (N : ℝ) := by
    change (edgeStability (regularization G) : ℝ) ≤ _ at hcorR
    rw [hsplit] at hcorR
    exact hcorR.trans (mul_le_mul_of_nonneg_right (by linarith) hN_pos.le)
  exact edgeStability_le_of_regularization_le hG_ne hR_le

/-! ### 6. Corollary 4.5: Asymptotic `(5 / 9 + ε) * n` Bound for Connected Graphs -/

private lemma even_coeff_le_five_ninths (k : ℕ) :
    1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2)) ≤ 5 / 9 := by
  have hden : (0 : ℝ) < 18 * ((k : ℝ) ^ 2 + k + 2) := by positivity
  have hid : (5 / 9 : ℝ) - (1 - (k ^ 2 + 4 : ℝ) / (2 * (k ^ 2 + k + 2))) =
      (((k : ℝ) - 4) ^ 2 + 4) / (18 * ((k : ℝ) ^ 2 + k + 2)) := by
    have hden2 : (2 * ((k : ℝ) ^ 2 + k + 2)) ≠ 0 := by positivity
    field_simp [hden2]
    ring
  linarith [div_pos (by positivity : (0 : ℝ) < ((k : ℝ) - 4) ^ 2 + 4) hden]

/-- **Asymptotic `(5 / 9 + ε) * |V|` upper bound for connected graphs**: for every `ε > 0`, there
exists `N₀ : ℕ` such that every finite connected simple graph `G` of order `|V| ≥ N₀` satisfies
`edgeStability G ≤ (5 / 9 + ε) * |V|`. -/
theorem edgeStability_le_five_ninths_add_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.Connected →
        (edgeStability G : ℝ) ≤ (5 / 9 + ε) * Fintype.card V := by
  obtain ⟨N₁, hN₁⟩ := edgeStability_le_odd_maxDegree_asymptotic.{u} hε
  refine ⟨max 12 N₁, fun {V} _ G _ hn hconn ↦ ?_⟩
  have hn12 : 12 ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  have hk2 : 2 ≤ G.maxDegree := by
    by_contra hlt
    have := card_le_two_of_connected_of_maxDegree_le_one hconn (by omega)
    omega
  rcases Nat.even_or_odd G.maxDegree with heven | hodd
  · have hG_ne : G ≠ ⊥ := G.maxDegree_eq_zero_iff.not.mp (by omega)
    let N := Fintype.card (regularizationVerts G)
    have hN12 : 12 ≤ N := le_trans hn12 (card_le_card_regularizationVerts G)
    have hN_real : (12 : ℝ) ≤ N := by exact_mod_cast hN12
    have hcorR := edgeStability_le_of_connected_regular_even (connected_regularization hconn)
      (isRegularOfDegree_regularization G) hk2 heven
    have hR_five_ninths : (edgeStability (regularization G) : ℝ) ≤ (5 / 9 : ℝ) * (N : ℝ) := by
      rcases le_max_iff.mp hcorR with hleft | hright
      · exact hleft.trans (mul_le_mul_of_nonneg_right
          (even_coeff_le_five_ninths G.maxDegree) (Nat.cast_nonneg _))
      · linarith
    have hG_five_ninths : (edgeStability G : ℝ) ≤ (5 / 9 : ℝ) * Fintype.card V :=
      edgeStability_le_of_regularization_le hG_ne hR_five_ninths
    exact hG_five_ninths.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · have hk3 : 3 ≤ G.maxDegree := by
      obtain ⟨t, ht⟩ := hodd
      omega
    have hodd_bound := hN₁ G hnN₁ hconn hodd
    have hanti := oddMaxDegreeCoeff_antitone_odd (k₁ := 3) (k₂ := G.maxDegree)
      le_rfl (by decide) hodd hk3
    rw [oddMaxDegreeCoeff_three] at hanti
    exact hodd_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end Papers.arxiv_2403_05254
