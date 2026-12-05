module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zejun Huang and Zhenhua Lyu, "Extremal
   digraphs containing at most $t$ paths of length 2 with the same endpoints", arXiv:2406.16101
   (v1), https://arxiv.org/abs/2406.16101v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2406.16101/README.md.
-/

public import Papers.arxiv_2406_16101.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Degree, Complement Out-Degree, and Reciprocity Bounds Above $\phi(n, t)$

This module formalizes the structural bootstrap analysis of Zejun Huang and Zhenhua Lyu,
*Extremal digraphs containing at most $t$ paths of length 2 with the same endpoints*
(`arXiv:2406.16101v1`), for finite loopless `multiTwoPath (t + 1)`-free digraphs `D` of order `n`
satisfying `2 ≤ t`, `mainThreshold n t`, `phiBound n t ≤ D.arcCount`, and
`D.maxInDegree ≤ D.maxOutDegree`:

1. **Iterative bootstrap bounds on local parameters**:
   starting from a rough quadratic estimate on `Δ = maxTotalDegree D`, we establish successively
   sharper bounds on `α₂(v)`, the maximum non-out-neighbor outdegree `β(v)`, the reciprocity count
   `τ(v) = reciprocityCount D v ≤ 2 * t`, and `α₁(v)`, concluding `complementOutMax D v ≤ t` for
   every vertex `v` of outdegree `Δ`.
2. **Exact maximum-degree determination**:
   bounding high-outdegree vertices inside `outNeighborFinset D v` and counting incoming arcs into
   the remaining out-neighbors forces a vertex of indegree at least `n - Δ + t`, yielding the exact
   equality `maxTotalDegree D = (n + t + 1) / 2 = ⌈((n : ℚ) + t) / 2⌉₊` and tightening the cut
   slack `a + b + c ≤ t`.
3. **Minimum reciprocity bound among maximum-outdegree vertices**:
   counting two-step directed paths inside `V \ outNeighborFinset D v` together with common
   intermediates in `outNeighborFinset D v` refutes `∀ u, D.outDegree u = Δ → t + 2 ≤ τ(u)`,
   proving `min_{d^+(u) = Δ} τ(u) ≤ t + 1`.

Stating these results under the arc-count hypothesis `phiBound (Fintype.card V) t ≤ D.arcCount`
rather than full Turán extremality yields strictly stronger structural theorems that combine
directly with the lower-bound constructions to deduce the main extremal theorem.

## Main declarations

- `Papers.arxiv_2406_16101.reciprocityCount_le_two_mul_of_phiBound_le`
- `Papers.arxiv_2406_16101.complementOutMax_le_of_phiBound_le`
- `Papers.arxiv_2406_16101.maxTotalDegree_eq_of_phiBound_le`,
  `Papers.arxiv_2406_16101.maxTotalDegree_eq_natCeil_of_phiBound_le`
- `Papers.arxiv_2406_16101.reciprocityCount_le_of_isMin_of_phiBound_le`,
  `Papers.arxiv_2406_16101.exists_reciprocityCount_le_of_phiBound_le`
- `Papers.arxiv_2406_16101.crucial_of_phiBound_le`

## Source correspondence

- `pk20240623.tex` (`arXiv:2406.16101v1`):
  - Section 2, Lemma 6 (`\label{le12}`, lines 276–575), including intermediate Eqs.
    `\label{equ:3.3}`, `\label{eq8}`, `\label{eq2}`, `\label{equ3}`, `\label{eq7}`, `\label{eq6}`,
    `\label{eq11}`, `\label{eq9}`, `\label{eq14}`, `\label{equ11}`, `\label{equ7}`, `\label{equ4}`,
    `\label{equ667}`, `\label{equ14}`, `\label{equ15}`, `\label{eq13}`, `\label{eq624}`, and
    `\label{equ92}`:
    `Papers.arxiv_2406_16101.reciprocityCount_le_two_mul_of_phiBound_le`,
    `Papers.arxiv_2406_16101.complementOutMax_le_of_phiBound_le`,
    `Papers.arxiv_2406_16101.maxTotalDegree_eq_of_phiBound_le`,
    `Papers.arxiv_2406_16101.maxTotalDegree_eq_natCeil_of_phiBound_le`,
    `Papers.arxiv_2406_16101.reciprocityCount_le_of_isMin_of_phiBound_le`,
    `Papers.arxiv_2406_16101.exists_reciprocityCount_le_of_phiBound_le`,
    `Papers.arxiv_2406_16101.crucial_of_phiBound_le`.
-/

@[expose] public section

open Digraph Finset

namespace Papers.arxiv_2406_16101

/-! ### Section 1: Arithmetic and Cut-Slack Helpers -/

section ArithmeticHelpers

private lemma nonempty_of_mainThreshold {V : Type*} [Fintype V] {t : ℕ}
    (hth : mainThreshold (Fintype.card V) t) : Nonempty V :=
  Fintype.card_pos_iff.mp (by have := add_six_le_of_mainThreshold hth; omega)

private lemma sq_sub_le_four_mul_of_arcCount_le {n t K m : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hphi : phiBound n t ≤ m) (hm : m ≤ K + t * (n - 1)) :
    (n : ℤ) ^ 2 - (t : ℤ) ^ 2 ≤ 4 * (K : ℤ) := by
  have hn1 : 1 ≤ n := le_trans ht htn
  have hZ := phiBound_ineq_int ht htn
  have hmZ : (phiBound n t : ℤ) ≤ (K : ℤ) + (t : ℤ) * ((n : ℤ) - 1) := by
    have h1 : phiBound n t ≤ K + t * (n - 1) := hphi.trans hm
    have h2 : ((K + t * (n - 1) : ℕ) : ℤ) = (K : ℤ) + (t : ℤ) * ((n : ℤ) - 1) := by zify [hn1]
    exact h2 ▸ (by exact_mod_cast h1)
  linarith

private lemma twenty_five_mul_le_sq {n t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold n t) :
    25 * (2 * (n : ℤ) + 1 + (t : ℤ) ^ 2) ≤ (n : ℤ) ^ 2 := by
  have hq : 17 * (t : ℤ) ^ 2 + 60 * t + 54 ≤ 2 * n := by
    exact_mod_cast quad_le_of_mainThreshold hth
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  nlinarith [sq_nonneg ((t : ℤ) - 2)]

private lemma cubic_deg_lt_four_mul {n t Δ : ℕ} (ht : 2 ≤ t) (hth : mainThreshold n t)
    (hΔ : (n : ℤ) - t - 5 ≤ 2 * (Δ : ℤ)) : t ^ 3 + 13 * t ^ 2 + 12 * t < 4 * Δ := by
  have hc : (t : ℤ) ^ 3 + 4 * (t : ℤ) ^ 2 + 3 * t + 4 ≤ n := by
    exact_mod_cast cubic_le_of_mainThreshold hth
  have hq : 17 * (t : ℤ) ^ 2 + 60 * t + 54 ≤ 2 * n := by
    exact_mod_cast quad_le_of_mainThreshold hth
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hZ : (t : ℤ) ^ 3 + 13 * (t : ℤ) ^ 2 + 12 * t < 4 * (Δ : ℤ) := by
    nlinarith [sq_nonneg ((t : ℤ) - 4),
      mul_nonneg (by linarith : (0 : ℤ) ≤ t) (sq_nonneg ((t : ℤ) - 4))]
  exact_mod_cast hZ

private lemma alphaTwo_elim_ineq {n t α : ℤ} (ht : 2 ≤ t) (hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n)
    (hα : 2 * t + 4 ≤ α) (hpos : 0 ≤ n + 2 - α) :
    ((n + 2 - α) ^ 2 : ℤ) < n ^ 2 - t ^ 2 - 4 * t * (n - 1) := by
  have hle : n + 2 - α ≤ n - 2 * t - 2 := by linarith
  have hsq : (n + 2 - α) ^ 2 ≤ (n - 2 * t - 2) ^ 2 := by nlinarith
  have hdiff : (n ^ 2 - t ^ 2 - 4 * t * (n - 1)) - (n - 2 * t - 2) ^ 2 =
      4 * n - 5 * t ^ 2 - 4 * t - 4 := by ring
  nlinarith

private lemma beta_le_sub_two_ineq {n t Δ : ℤ} (ht : 2 ≤ t)
    (hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n) :
    4 * ((n - Δ - 1) * (Δ - 2) + 2 * Δ) < n ^ 2 - t ^ 2 := by
  have h1 : 4 * ((n - Δ - 1) * (Δ - 2) + 2 * Δ) =
      -(2 * Δ - (n + 3)) ^ 2 + n ^ 2 - 2 * n + 17 := by ring
  have hsq : 0 ≤ (2 * Δ - (n + 3)) ^ 2 := sq_nonneg _
  nlinarith

private lemma beta_eq_sub_one_ineq {n t Δ : ℤ} (ht : 2 ≤ t)
    (hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n) :
    4 * ((n - Δ - 1) * (Δ - 1) + Δ + (3 * t + 4)) < n ^ 2 - t ^ 2 := by
  have h1 : 4 * ((n - Δ - 1) * (Δ - 1) + Δ + (3 * t + 4)) =
      -(2 * Δ - (n + 1)) ^ 2 + n ^ 2 - 2 * n + 12 * t + 21 := by ring
  have hsq : 0 ≤ (2 * Δ - (n + 1)) ^ 2 := sq_nonneg _
  nlinarith

private lemma alphaTwo_tight_ineq {n t α τ : ℤ} (ht : 2 ≤ t)
    (hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n) (hα_lo : t + 1 ≤ α) (hα_hi : α ≤ 2 * t + 3)
    (hτ : τ ≤ 3 * t + 4) :
    (t ^ 2 + 4 * α ^ 2 + 4 * τ : ℤ) < n ^ 2 - (n + t - α) ^ 2 := by
  have hle : n + t - α ≤ n - 1 := by linarith
  have hsq : (n + t - α) ^ 2 ≤ (n - 1) ^ 2 := by nlinarith
  have hα_sq : α ^ 2 ≤ (2 * t + 3) ^ 2 := by nlinarith
  nlinarith

private lemma alphaOne_step_ineq {t Δ a : ℕ} (ht : 2 ≤ t)
    (hcub : t ^ 3 + 13 * t ^ 2 + 12 * t < 4 * Δ)
    (h4a : 4 * a ≤ t ^ 2 + 8 * t) : ¬ Δ ≤ t ^ 2 + t + 1 + a := by
  intro hle
  have h1 : 4 * Δ ≤ 4 * (t ^ 2 + t + 1 + a) := Nat.mul_le_mul_left 4 hle
  nlinarith

private lemma highOut_step_ineq {t Δ k : ℕ} (ht : 2 ≤ t)
    (hcub : t ^ 3 + 13 * t ^ 2 + 12 * t < 4 * Δ) (hpos : 12 * t + t ^ 2 ≤ 4 * Δ) (hk : t + 1 ≤ k)
    (hcomb : k * (4 * Δ - (12 * t + t ^ 2)) ≤ 4 * (t * Δ)) : False := by
  have hmul : (t + 1) * (4 * Δ - (12 * t + t ^ 2)) ≤ 4 * (t * Δ) :=
    (Nat.mul_le_mul_right _ hk).trans hcomb
  zify [hpos] at hmul
  have hcubZ : (t : ℤ) ^ 3 + 13 * (t : ℤ) ^ 2 + 12 * t < 4 * (Δ : ℤ) := by exact_mod_cast hcub
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  nlinarith

private lemma arcCountBetween_union_left' {V : Type*} [DecidableEq V] (D : Digraph V)
    {A₁ A₂ : Finset V} (h : Disjoint A₁ A₂) (B : Finset V) :
    D.arcCountBetween (A₁ ∪ A₂) B = D.arcCountBetween A₁ B + D.arcCountBetween A₂ B := by
  simp only [D.arcCountBetween_eq_sum_outNeighbor, Finset.sum_union h]

private lemma arcCountBetween_union_right' {V : Type*} [DecidableEq V] (D : Digraph V)
    (A : Finset V) {B₁ B₂ : Finset V} (h : Disjoint B₁ B₂) :
    D.arcCountBetween A (B₁ ∪ B₂) = D.arcCountBetween A B₁ + D.arcCountBetween A B₂ := by
  simp only [D.arcCountBetween_eq_sum_inNeighbor, Finset.sum_union h]

private lemma arcCountBetween_le_mul' {V : Type*} (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B ≤ #A * #B := by
  classical
  rw [D.arcCountBetween_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product A B)

end ArithmeticHelpers

section LocalCutDefs

variable {V : Type*} [Fintype V]

private noncomputable def complFinset [DecidableEq V] (D : Digraph V) (v : V) : Finset V :=
  Finset.univ \ outNeighborFinset D v

private noncomputable def alphaOne [DecidableEq V] (D : Digraph V) (v : V) : ℕ :=
  (outNeighborFinset D v).sup fun w ↦ D.arcCountBetween {w} (complFinset D v)

private noncomputable def alphaTwo [DecidableEq V] (D : Digraph V) (v : V) : ℕ :=
  (complFinset D v).sup fun w ↦ D.arcCountBetween {w} (complFinset D v)

private noncomputable def betaOut [DecidableEq V] (D : Digraph V) (v : V) : ℕ :=
  (complFinset D v \ {v}).sup D.outDegree

private noncomputable def slackA [DecidableEq V] (D : Digraph V) (v : V) : ℕ :=
  maxTotalDegree D * (Fintype.card V - maxTotalDegree D) -
    D.arcCountBetween (complFinset D v) Finset.univ

private noncomputable def slackB (D : Digraph V) (v : V) (t : ℕ) : ℕ :=
  t * maxTotalDegree D - D.arcCountBetween (outNeighborFinset D v) (outNeighborFinset D v)

private noncomputable def slackC [DecidableEq V] (D : Digraph V) (v : V) (t : ℕ) : ℕ :=
  t * (Fintype.card V - maxTotalDegree D - 1) -
    D.arcCountBetween (outNeighborFinset D v) (complFinset D v \ {v})

private lemma card_complFinset [DecidableEq V] (D : Digraph V) (v : V) :
    #(complFinset D v) = Fintype.card V - D.outDegree v := card_outNeighborFinset_compl D v

private lemma mem_complFinset_of_isLoopless [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless)
    (v : V) : v ∈ complFinset D v := mem_compl_outNeighborFinset_of_isLoopless hD v

private lemma card_complFinset_sdiff_singleton [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless)
    (v : V) : #(complFinset D v \ {v}) = Fintype.card V - D.outDegree v - 1 := by
  have hv : ({v} : Finset V) ⊆ complFinset D v :=
    Finset.singleton_subset_iff.mpr (mem_complFinset_of_isLoopless hD v)
  rw [Finset.card_sdiff_of_subset hv, card_complFinset, Finset.card_singleton]

private lemma arcCountBetween_le_alphaOne [DecidableEq V] (D : Digraph V) {v w : V}
    (hw : w ∈ outNeighborFinset D v) : D.arcCountBetween {w} (complFinset D v) ≤ alphaOne D v :=
  Finset.le_sup (f := fun z ↦ D.arcCountBetween {z} (complFinset D v)) hw

private lemma arcCountBetween_le_alphaTwo [DecidableEq V] (D : Digraph V) {v w : V}
    (hw : w ∈ complFinset D v) : D.arcCountBetween {w} (complFinset D v) ≤ alphaTwo D v :=
  Finset.le_sup (f := fun z ↦ D.arcCountBetween {z} (complFinset D v)) hw

private lemma arcCount_decomp_four [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.arcCount = D.arcCountBetween (complFinset D v) Finset.univ +
      D.arcCountBetween (outNeighborFinset D v) (outNeighborFinset D v) +
      D.arcCountBetween (outNeighborFinset D v) (complFinset D v \ {v}) +
      reciprocityCount D v := by
  have h1 := arcCount_eq_arcCountBetween_outNeighborFinset_add_compl D v
  have h2 : D.arcCountBetween (outNeighborFinset D v) Finset.univ =
      D.arcCountBetween (outNeighborFinset D v) (outNeighborFinset D v) +
        D.arcCountBetween (outNeighborFinset D v) (complFinset D v) := by
    conv_lhs => rw [← outNeighborFinset_union_compl D v]
    exact arcCountBetween_union_right' D _ (disjoint_outNeighborFinset_compl D v)
  have hv_sub : ({v} : Finset V) ⊆ complFinset D v :=
    Finset.singleton_subset_iff.mpr (mem_complFinset_of_isLoopless hD v)
  have h3 := arcCountBetween_sdiff_add_right D (outNeighborFinset D v) hv_sub
  rw [← reciprocityCount_eq_arcCountBetween D v] at h3
  change D.arcCount = D.arcCountBetween (outNeighborFinset D v) Finset.univ +
    D.arcCountBetween (complFinset D v) Finset.univ at h1
  omega

private lemma arcCount_add_slack_eq [DecidableEq V] {D : Digraph V} {t : ℕ} (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    D.arcCount + (slackA D v + slackB D v t + slackC D v t) =
      maxTotalDegree D * (Fintype.card V - maxTotalDegree D) +
        t * (Fintype.card V - 1) + reciprocityCount D v := by
  have hdec := arcCount_decomp_four hD v
  have hΔle : maxTotalDegree D ≤ Fintype.card V - 1 :=
    maxTotalDegree_le_card_sub_one_of_isLoopless hD
  have ha_le : D.arcCountBetween (complFinset D v) Finset.univ ≤
      maxTotalDegree D * (Fintype.card V - maxTotalDegree D) := by
    have h := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (complFinset D v)
    rwa [card_complFinset, hv, mul_comm] at h
  have hb_le : D.arcCountBetween (outNeighborFinset D v) (outNeighborFinset D v) ≤
      t * maxTotalDegree D := by
    simpa only [hv] using arcCountBetween_outNeighborFinset_self_le hD hfree v
  have hc_le : D.arcCountBetween (outNeighborFinset D v) (complFinset D v \ {v}) ≤
      t * (Fintype.card V - maxTotalDegree D - 1) := by
    have hv_not : v ∉ complFinset D v \ {v} := by simp
    have h := arcCountBetween_outNeighborFinset_le_mul_of_not_mem hD hfree hv_not
    rwa [card_complFinset_sdiff_singleton hD v, hv] at h
  have hmul : t * maxTotalDegree D + t * (Fintype.card V - maxTotalDegree D - 1) =
      t * (Fintype.card V - 1) := by rw [← mul_add]; congr 1; omega
  dsimp only [slackA, slackB, slackC]; omega

end LocalCutDefs

/-! ### Section 2: Bootstrap Bounds on $\Delta$, $\alpha_2$, $\beta$, $\tau$, and $\alpha_1$ -/

section BootstrapSteps

variable {V : Type*} [Fintype V]

private lemma arcCount_le_compl_add_tau [DecidableEq V] {D : Digraph V} {t : ℕ}
    (hD : D.IsLoopless) (hfree : (multiTwoPath (t + 1)).IsFree D) (v : V) :
    D.arcCount ≤ D.arcCountBetween (complFinset D v) Finset.univ +
      t * (Fintype.card V - 1) + reciprocityCount D v := by
  have h1 := arcCount_eq_arcCountBetween_outNeighborFinset_add_compl D v
  have h2 := arcCountBetween_outNeighborFinset_univ_le hD hfree v
  change D.arcCount = D.arcCountBetween (outNeighborFinset D v) Finset.univ +
    D.arcCountBetween (complFinset D v) Finset.univ at h1
  omega

/-- Rough quadratic bounds on `maxTotalDegree D`. -/
private lemma rough_maxTotalDegree_bounds {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    4 * Fintype.card V + 5 ≤ 10 * maxTotalDegree D ∧
      10 * maxTotalDegree D ≤ 6 * Fintype.card V + 5 ∧
      3 ≤ maxTotalDegree D ∧
      2 ≤ Fintype.card V - maxTotalDegree D := by
  classical
  have _ : Nonempty V := nonempty_of_mainThreshold hth
  let n := Fintype.card V; let Δ := maxTotalDegree D
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have hΔ_le : Δ ≤ n - 1 := maxTotalDegree_le_card_sub_one_of_isLoopless hD
  obtain ⟨v, hv_out⟩ := D.exists_outDegree_eq_maxOutDegree
  have hv : D.outDegree v = Δ := hv_out.trans (maxTotalDegree_eq_maxOutDegree_of_ge hdeg).symm
  have harc : D.arcCount ≤ ((n - Δ) * Δ + Δ) + t * (n - 1) := by
    have h1 := arcCount_le_compl_add_tau hD hfree v
    have h3 := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (complFinset D v)
    rw [card_complFinset, hv] at h3
    have h4 := reciprocityCount_le_maxTotalDegree D v
    dsimp only [n, Δ] at *
    omega
  have hsq : (n : ℤ) ^ 2 - (t : ℤ) ^ 2 ≤ 4 * (((n - Δ) * Δ + Δ : ℕ) : ℤ) :=
    sq_sub_le_four_mul_of_arcCount_le (by omega) (by omega) hphi harc
  have hcast : (((n - Δ) * Δ + Δ : ℕ) : ℤ) = ((n : ℤ) - Δ) * Δ + Δ := by
    zify [show Δ ≤ n by omega]
  rw [hcast] at hsq
  have hquad : (2 * (Δ : ℤ) - ((n : ℤ) + 1)) ^ 2 ≤ 2 * (n : ℤ) + 1 + (t : ℤ) ^ 2 := by nlinarith
  have h25 := twenty_five_mul_le_sq ht hth
  have h10 : (10 * (Δ : ℤ) - 5 * (n : ℤ) - 5) ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hloZ : 4 * (n : ℤ) + 5 ≤ 10 * (Δ : ℤ) := by nlinarith
  have hhiZ : 10 * (Δ : ℤ) ≤ 6 * (n : ℤ) + 5 := by nlinarith
  exact ⟨by exact_mod_cast hloZ, by exact_mod_cast hhiZ, by omega, by omega⟩

/-- Initial upper bound `α₂(v) ≤ 2 * t + 3`. -/
private lemma alphaTwo_le_two_mul_add_three [DecidableEq V] {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    {v : V} (hv : D.outDegree v = maxTotalDegree D) : alphaTwo D v ≤ 2 * t + 3 := by
  let n := Fintype.card V; let Δ := maxTotalDegree D
  let V₂ := complFinset D v; let α₂ := alphaTwo D v
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n := quad_le_of_mainThreshold hth
  have hΔ_le : Δ ≤ n - 1 := maxTotalDegree_le_card_sub_one_of_isLoopless hD
  have hV₂_ne : V₂.Nonempty := ⟨v, mem_complFinset_of_isLoopless hD v⟩
  obtain ⟨u₀, _, hu₀_eq⟩ :=
    Finset.exists_mem_eq_sup V₂ hV₂_ne (fun w ↦ D.arcCountBetween {w} V₂)
  let W : Finset V := V₂ ∩ outNeighborFinset D u₀
  have hW_card : #W = α₂ := by
    rw [← arcCountBetween_singleton_left_eq_card_inter D u₀ V₂]; exact hu₀_eq.symm
  have hα₂_compl : α₂ ≤ n - Δ := by
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := V₂)
      (s₂ := outNeighborFinset D u₀))
    rwa [hW_card, card_complFinset, hv] at hle
  have hα₂_Δ : α₂ ≤ Δ := by
    have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := V₂)
      (s₂ := outNeighborFinset D u₀))
    rw [hW_card, card_outNeighborFinset] at hle
    exact hle.trans (outDegree_le_maxTotalDegree D u₀)
  have hW_univ : D.arcCountBetween W Finset.univ ≤ t * (n - 1) + α₂ := by
    have hsp := arcCountBetween_sdiff_add_right D W (Finset.subset_univ ({u₀} : Finset V))
    have hu₀_not : u₀ ∉ Finset.univ \ ({u₀} : Finset V) := by simp
    have h1 := arcCountBetween_le_mul_of_not_mem (W := W) hD hfree hu₀_not
      Finset.inter_subset_right
    have hc1 : #(Finset.univ \ ({u₀} : Finset V)) = n - 1 := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Finset.card_singleton]
    rw [hc1] at h1
    have h2 : D.arcCountBetween W {u₀} ≤ α₂ := by
      simpa [hW_card] using arcCountBetween_le_mul' D W {u₀}
    omega
  have hV₂_W : D.arcCountBetween (V₂ \ W) Finset.univ ≤ (n - Δ - α₂) * Δ := by
    have h := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (V₂ \ W)
    have hc : #(V₂ \ W) = n - Δ - α₂ := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, card_complFinset, hv, hW_card]
    rwa [hc] at h
  have harc : D.arcCount ≤ ((n - Δ - α₂) * Δ + t * (n - 1) + α₂ + Δ) + t * (n - 1) := by
    have h1 := arcCount_le_compl_add_tau hD hfree v
    have h3 := arcCountBetween_sdiff_add_left D (A₁ := V₂) (A₂ := W)
      Finset.inter_subset_left Finset.univ
    have h4 := reciprocityCount_le_maxTotalDegree D v
    dsimp only [n, Δ, V₂, α₂] at *
    omega
  have hsq := sq_sub_le_four_mul_of_arcCount_le (by omega) (by omega) hphi harc
  have hcast : (((n - Δ - α₂) * Δ + t * (n - 1) + α₂ + Δ : ℕ) : ℤ) =
      ((n : ℤ) - Δ - α₂) * Δ + (t : ℤ) * ((n : ℤ) - 1) + α₂ + Δ := by
    zify [hα₂_compl, show Δ ≤ n by omega, show 1 ≤ n by omega]
  rw [hcast] at hsq
  have hα₂Z : (α₂ : ℤ) ≤ Δ := by exact_mod_cast hα₂_Δ
  have hquad : (n : ℤ) ^ 2 - (t : ℤ) ^ 2 - 4 * (t : ℤ) * ((n : ℤ) - 1) ≤
      ((n : ℤ) + 2 - α₂) ^ 2 := by
    have hsq1 : 0 ≤ (2 * (Δ : ℤ) - ((n : ℤ) + 2 - α₂)) ^ 2 := sq_nonneg _
    have h1 : 4 * (((n : ℤ) - Δ - α₂) * Δ + α₂ + Δ) =
        ((n : ℤ) + 2 - α₂) ^ 2 - (2 * (Δ : ℤ) - ((n : ℤ) + 2 - α₂)) ^ 2 -
          4 * α₂ * (Δ - α₂) - 4 * (Δ - α₂) + 4 * α₂ * (Δ - α₂) := by ring
    have h2 : (4 : ℤ) * (((n : ℤ) - Δ - α₂) * Δ + α₂ + Δ) + 4 * (Δ - α₂) =
        ((n : ℤ) + 2 - α₂) ^ 2 - (2 * (Δ : ℤ) - ((n : ℤ) + 2 - α₂)) ^ 2 := by ring
    have h3 : (0 : ℤ) ≤ 4 * (Δ - α₂) := by linarith
    linarith
  by_contra hgt
  have hgeZ : 2 * (t : ℤ) + 4 ≤ α₂ := by exact_mod_cast Nat.lt_iff_add_one_le.mp (not_le.mp hgt)
  have hpos : 0 ≤ (n : ℤ) + 2 - α₂ := by
    have : (α₂ : ℤ) ≤ n := by exact_mod_cast hα₂_compl.trans (Nat.sub_le _ _)
    linarith
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hqZ : 17 * (t : ℤ) ^ 2 + 60 * t + 54 ≤ 2 * n := by exact_mod_cast hq
  exact (alphaTwo_elim_ineq htZ hqZ hgeZ hpos).not_ge hquad

/-- Coupling inequality `τ(v) + β(v) ≤ Δ + α₂(v) + t`. -/
private lemma reciprocityCount_add_betaOut_le [DecidableEq V] {D : Digraph V} {t : ℕ}
    (hD : D.IsLoopless) (hfree : (multiTwoPath (t + 1)).IsFree D) {v : V}
    (hv : D.outDegree v = maxTotalDegree D) (hne : 2 ≤ Fintype.card V - maxTotalDegree D) :
    reciprocityCount D v + betaOut D v ≤ maxTotalDegree D + alphaTwo D v + t := by
  have hV₂v_ne : (complFinset D v \ {v}).Nonempty := by
    rw [← Finset.card_pos, card_complFinset_sdiff_singleton hD v, hv]; omega
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    Finset.exists_mem_eq_sup (complFinset D v \ {v}) hV₂v_ne D.outDegree
  have hu_compl : u ∈ complFinset D v := (Finset.mem_sdiff.mp hu_mem).1
  have hdeg_split := outDegree_eq_arcCountBetween_outNeighborFinset_add_compl D u v
  have h1 := arcCountBetween_outNeighborFinset_le_of_mem_compl hD hfree hu_mem
  have h2 := arcCountBetween_le_alphaTwo D hu_compl
  have h3 := reciprocityCount_le_maxTotalDegree D v
  rw [hv] at h1
  change D.outDegree u =
    D.arcCountBetween {u} (outNeighborFinset D v) + D.arcCountBetween {u} (complFinset D v)
      at hdeg_split
  have hβ : betaOut D v = D.outDegree u := hu_eq
  omega

/-- Intermediate reciprocity bound `τ(v) ≤ 3 * t + 4` and equality `β(v) = Δ`. -/
private lemma betaOut_eq_and_reciprocityCount_le [DecidableEq V] {D : Digraph V} {t : ℕ}
    (ht : 2 ≤ t) (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    betaOut D v = maxTotalDegree D ∧ reciprocityCount D v ≤ 3 * t + 4 := by
  let n := Fintype.card V; let Δ := maxTotalDegree D; let β := betaOut D v
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have htn : t ≤ n := by omega
  have ⟨_, _, hΔ3, hnΔ2⟩ := rough_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hqZ : 17 * (t : ℤ) ^ 2 + 60 * t + 54 ≤ 2 * (n : ℤ) := by
    exact_mod_cast quad_le_of_mainThreshold hth
  have hα₂ := alphaTwo_le_two_mul_add_three ht hth hD hfree hphi hv
  have hτβ := reciprocityCount_add_betaOut_le hD hfree hv hnΔ2
  have hv_sub : ({v} : Finset V) ⊆ complFinset D v :=
    Finset.singleton_subset_iff.mpr (mem_complFinset_of_isLoopless hD v)
  have hcompl_bound : D.arcCountBetween (complFinset D v) Finset.univ ≤ (n - Δ - 1) * β + Δ := by
    have hsp := arcCountBetween_sdiff_add_left D hv_sub Finset.univ
    have h1 : D.arcCountBetween (complFinset D v \ {v}) Finset.univ ≤
        #(complFinset D v \ {v}) * β := by
      refine arcCountBetween_le_card_mul_of_forall_le D fun u hu ↦ ?_
      rw [arcCountBetween_singleton_univ]; exact Finset.le_sup (f := D.outDegree) hu
    rw [card_complFinset_sdiff_singleton hD v, hv] at h1
    have h2 : D.arcCountBetween {v} Finset.univ = Δ := by rw [arcCountBetween_singleton_univ, hv]
    dsimp only [n, Δ, β] at *
    omega
  have hβ_ge : Δ - 1 ≤ β := by
    by_contra hlt
    have hβ2 : β ≤ Δ - 2 := by omega
    have hcompl2 : D.arcCountBetween (complFinset D v) Finset.univ ≤
        (n - Δ - 1) * (Δ - 2) + Δ :=
      hcompl_bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ2) Δ)
    have harc : D.arcCount ≤ ((n - Δ - 1) * (Δ - 2) + 2 * Δ) + t * (n - 1) := by
      have h1 := arcCount_le_compl_add_tau hD hfree v
      have h3 := reciprocityCount_le_maxTotalDegree D v
      linarith [h1, hcompl2, h3]
    have hsq : (n : ℤ) ^ 2 - (t : ℤ) ^ 2 ≤ 4 * (((n - Δ - 1) * (Δ - 2) + 2 * Δ : ℕ) : ℤ) :=
      sq_sub_le_four_mul_of_arcCount_le (by omega) htn hphi harc
    have hcast : (((n - Δ - 1) * (Δ - 2) + 2 * Δ : ℕ) : ℤ) =
        ((n : ℤ) - Δ - 1) * ((Δ : ℤ) - 2) + 2 * Δ := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ Δ),
        Nat.cast_sub (by omega : 1 ≤ n - Δ), Nat.cast_sub (by omega : Δ ≤ n)]
      push_cast; ring
    rw [hcast] at hsq
    exact (beta_le_sub_two_ineq htZ hqZ).not_ge hsq
  have hτ_le : reciprocityCount D v ≤ 3 * t + 4 := by omega
  have hβ_le : β ≤ Δ := Finset.sup_le fun u _ ↦ outDegree_le_maxTotalDegree D u
  have hβ_eq : β = Δ := by
    by_contra hne
    have hβ1 : β = Δ - 1 := by omega
    have hcompl1 : D.arcCountBetween (complFinset D v) Finset.univ ≤
        (n - Δ - 1) * (Δ - 1) + Δ := by
      rw [← hβ1]; exact hcompl_bound
    have harc : D.arcCount ≤ ((n - Δ - 1) * (Δ - 1) + Δ + (3 * t + 4)) + t * (n - 1) := by
      have h1 := arcCount_le_compl_add_tau hD hfree v
      linarith [h1, hcompl1, hτ_le]
    have hsq : (n : ℤ) ^ 2 - (t : ℤ) ^ 2 ≤
        4 * (((n - Δ - 1) * (Δ - 1) + Δ + (3 * t + 4) : ℕ) : ℤ) :=
      sq_sub_le_four_mul_of_arcCount_le (by omega) htn hphi harc
    have hcast : (((n - Δ - 1) * (Δ - 1) + Δ + (3 * t + 4) : ℕ) : ℤ) =
        ((n : ℤ) - Δ - 1) * ((Δ : ℤ) - 1) + Δ + (3 * t + 4) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Δ),
        Nat.cast_sub (by omega : 1 ≤ n - Δ), Nat.cast_sub (by omega : Δ ≤ n)]
      push_cast; ring
    rw [hcast] at hsq
    exact (beta_eq_sub_one_ineq htZ hqZ).not_ge hsq
  exact ⟨hβ_eq, hτ_le⟩

/-- Improved bounds `n - t - 5 ≤ 2 * Δ ≤ n + t + 5`. -/
private lemma two_mul_maxTotalDegree_bounds {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    (Fintype.card V : ℤ) - t - 5 ≤ 2 * (maxTotalDegree D : ℤ) ∧
      2 * (maxTotalDegree D : ℤ) ≤ (Fintype.card V : ℤ) + t + 5 := by
  classical
  have _ : Nonempty V := nonempty_of_mainThreshold hth
  let n := Fintype.card V; let Δ := maxTotalDegree D
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have hΔ_le : Δ ≤ n - 1 := maxTotalDegree_le_card_sub_one_of_isLoopless hD
  obtain ⟨v, hv_out⟩ := D.exists_outDegree_eq_maxOutDegree
  have hv : D.outDegree v = Δ := hv_out.trans (maxTotalDegree_eq_maxOutDegree_of_ge hdeg).symm
  have ⟨_, hτ⟩ := betaOut_eq_and_reciprocityCount_le ht hth hD hfree hphi hdeg hv
  have harc : D.arcCount ≤ ((n - Δ) * Δ + (3 * t + 4)) + t * (n - 1) := by
    have h1 := arcCount_le_compl_add_tau hD hfree v
    have h3 := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (complFinset D v)
    rw [card_complFinset, hv] at h3
    dsimp only [n, Δ] at *; omega
  have hsq := sq_sub_le_four_mul_of_arcCount_le (by omega) (by omega) hphi harc
  have hcast : (((n - Δ) * Δ + (3 * t + 4) : ℕ) : ℤ) = ((n : ℤ) - Δ) * Δ + (3 * t + 4) := by
    zify [show Δ ≤ n by omega]
  rw [hcast] at hsq
  have hlt : (2 * (Δ : ℤ) - n) ^ 2 < ((t : ℤ) + 6) ^ 2 := by nlinarith
  have ht0 : (0 : ℤ) ≤ (t : ℤ) + 6 := by positivity
  constructor <;> nlinarith

/-- Tightened bounds `α₂(v) ≤ t` and `τ(v) ≤ 2 * t`. -/
private lemma alphaTwo_le_and_reciprocityCount_le_two_mul [DecidableEq V] {D : Digraph V} {t : ℕ}
    (ht : 2 ≤ t) (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    alphaTwo D v ≤ t ∧ reciprocityCount D v ≤ 2 * t := by
  let n := Fintype.card V; let Δ := maxTotalDegree D
  let V₁ := outNeighborFinset D v; let V₂ := complFinset D v; let α₂ := alphaTwo D v
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hqZ : 17 * (t : ℤ) ^ 2 + 60 * t + 54 ≤ 2 * (n : ℤ) := by
    exact_mod_cast quad_le_of_mainThreshold hth
  have ⟨_, _, _, hnΔ2⟩ := rough_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have hα₂_hi := alphaTwo_le_two_mul_add_three ht hth hD hfree hphi hv
  have ⟨hβ_eq, hτ_hi⟩ := betaOut_eq_and_reciprocityCount_le ht hth hD hfree hphi hdeg hv
  have hτβ := reciprocityCount_add_betaOut_le hD hfree hv hnΔ2
  have hα₂_le : α₂ ≤ t := by
    by_contra hgt
    have hα₂_ge : t + 1 ≤ α₂ := Nat.lt_iff_add_one_le.mp (not_le.mp hgt)
    have hV₂_ne : V₂.Nonempty := ⟨v, mem_complFinset_of_isLoopless hD v⟩
    obtain ⟨u₀, hu₀V₂, hu₀_eq⟩ :=
      Finset.exists_mem_eq_sup V₂ hV₂_ne (fun w ↦ D.arcCountBetween {w} V₂)
    let W : Finset V := V₂ ∩ outNeighborFinset D u₀
    have hW_card : #W = α₂ := by
      rw [← arcCountBetween_singleton_left_eq_card_inter D u₀ V₂]; exact hu₀_eq.symm
    have hα₂_compl : α₂ ≤ n - Δ := by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := V₂)
        (s₂ := outNeighborFinset D u₀))
      rwa [hW_card, card_complFinset, hv] at hle
    have hu₀_notV₁ : u₀ ∉ V₁ := (Finset.mem_sdiff.mp hu₀V₂).2
    have hWV₁ : D.arcCountBetween W V₁ ≤ t * Δ := by
      have h := arcCountBetween_le_mul_of_not_mem (W := W) hD hfree hu₀_notV₁
        Finset.inter_subset_right
      rwa [card_outNeighborFinset, hv] at h
    have hWV₂ : D.arcCountBetween W V₂ ≤ α₂ ^ 2 := by
      have h := arcCountBetween_le_card_mul_of_forall_le D (A := W) (B := V₂) (k := α₂)
        fun w hw ↦ arcCountBetween_le_alphaTwo D (Finset.inter_subset_left hw)
      rwa [hW_card, ← sq] at h
    have hW_univ : D.arcCountBetween W Finset.univ ≤ t * Δ + α₂ ^ 2 := by
      have hsp : D.arcCountBetween W Finset.univ =
          D.arcCountBetween W V₁ + D.arcCountBetween W V₂ := by
        conv_lhs => rw [← outNeighborFinset_union_compl D v]
        exact arcCountBetween_union_right' D W (disjoint_outNeighborFinset_compl D v)
      omega
    have hV₂_W : D.arcCountBetween (V₂ \ W) Finset.univ ≤ (n - Δ - α₂) * Δ := by
      have h := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (V₂ \ W)
      have hc : #(V₂ \ W) = n - Δ - α₂ := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, card_complFinset, hv, hW_card]
      rwa [hc] at h
    have harc : D.arcCount ≤
        ((n - Δ - α₂) * Δ + t * Δ + α₂ ^ 2 + reciprocityCount D v) + t * (n - 1) := by
      have h1 := arcCount_le_compl_add_tau hD hfree v
      have h3 := arcCountBetween_sdiff_add_left D (A₁ := V₂) (A₂ := W)
        Finset.inter_subset_left Finset.univ
      dsimp only [n, Δ, V₂, α₂] at *; omega
    have hsq := sq_sub_le_four_mul_of_arcCount_le (by omega) (by omega) hphi harc
    have hΔ_le_n : Δ ≤ n := (maxTotalDegree_le_card_sub_one_of_isLoopless hD).trans (Nat.sub_le _ _)
    have hcast : (((n - Δ - α₂) * Δ + t * Δ + α₂ ^ 2 + reciprocityCount D v : ℕ) : ℤ) =
        ((n : ℤ) - Δ - α₂) * Δ + (t : ℤ) * Δ + (α₂ : ℤ) ^ 2 + reciprocityCount D v := by
      zify [hα₂_compl, hΔ_le_n]
    rw [hcast] at hsq
    have hquad : (n : ℤ) ^ 2 - ((n : ℤ) + t - α₂) ^ 2 ≤
        (t : ℤ) ^ 2 + 4 * (α₂ : ℤ) ^ 2 + 4 * (reciprocityCount D v : ℤ) := by
      have hsq2 : 0 ≤ (2 * (Δ : ℤ) - ((n : ℤ) + t - α₂)) ^ 2 := sq_nonneg _
      linarith [show ((n : ℤ) + t - α₂) ^ 2 - (2 * (Δ : ℤ) - ((n : ℤ) + t - α₂)) ^ 2 =
        4 * (((n : ℤ) - Δ - α₂) * Δ + (t : ℤ) * Δ) by ring]
    have hα₂_loZ : (t : ℤ) + 1 ≤ α₂ := by exact_mod_cast hα₂_ge
    have hα₂_hiZ : (α₂ : ℤ) ≤ 2 * t + 3 := by exact_mod_cast hα₂_hi
    have hτZ : (reciprocityCount D v : ℤ) ≤ 3 * t + 4 := by exact_mod_cast hτ_hi
    exact (alphaTwo_tight_ineq htZ hqZ hα₂_loZ hα₂_hiZ hτZ).not_ge hquad
  exact ⟨hα₂_le, by omega⟩

/-- Quadratic cut-slack bound `4 * (a + b + c) ≤ t ^ 2 + 8 * t`. -/
private lemma four_mul_slack_le [DecidableEq V] {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    4 * (slackA D v + slackB D v t + slackC D v t) ≤ t ^ 2 + 8 * t := by
  let n := Fintype.card V; let Δ := maxTotalDegree D
  let s := slackA D v + slackB D v t + slackC D v t
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have hΔ_le : Δ ≤ n - 1 := maxTotalDegree_le_card_sub_one_of_isLoopless hD
  have ⟨_, hτ⟩ := alphaTwo_le_and_reciprocityCount_le_two_mul ht hth hD hfree hphi hdeg hv
  have hslack := arcCount_add_slack_eq (t := t) hD hfree hv
  have hphiZ := phiBound_ineq_int (n := n) (t := t) (by omega) (by omega)
  have harcZ : (phiBound n t : ℤ) ≤ D.arcCount := by exact_mod_cast hphi
  have hslackZ : (D.arcCount : ℤ) + (s : ℤ) =
      (Δ : ℤ) * ((n : ℤ) - Δ) + (t : ℤ) * ((n : ℤ) - 1) + reciprocityCount D v := by
    have hZ : ((D.arcCount + s : ℕ) : ℤ) =
        ((Δ * (n - Δ) + t * (n - 1) + reciprocityCount D v : ℕ) : ℤ) := by
      exact_mod_cast hslack
    push_cast at hZ
    rw [Int.ofNat_sub (show Δ ≤ n by omega), Int.ofNat_sub (show 1 ≤ n by omega)] at hZ
    exact hZ
  have hτZ : (reciprocityCount D v : ℤ) ≤ 2 * t := by exact_mod_cast hτ
  have h4s : 4 * (s : ℤ) ≤ (t : ℤ) ^ 2 + 8 * t := by
    nlinarith [sq_nonneg (2 * (Δ : ℤ) - n)]
  exact_mod_cast h4s

/-- Tightened bound `α₁(v) ≤ t`. -/
private lemma alphaOne_le [DecidableEq V] {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    alphaOne D v ≤ t := by
  let n := Fintype.card V; let Δ := maxTotalDegree D
  let V₁ := outNeighborFinset D v; let V₂ := complFinset D v
  have ⟨_, _, hΔ3, _⟩ := rough_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have ⟨hΔ_lo, _⟩ := two_mul_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have hcub := cubic_deg_lt_four_mul ht hth hΔ_lo
  have ⟨hα₂, _⟩ := alphaTwo_le_and_reciprocityCount_le_two_mul ht hth hD hfree hphi hdeg hv
  have h4slack := four_mul_slack_le ht hth hD hfree hphi hdeg hv
  have h4a : 4 * slackA D v ≤ t ^ 2 + 8 * t := by omega
  by_contra hgt
  have hα₁_ge : t + 1 ≤ alphaOne D v := Nat.lt_iff_add_one_le.mp (not_le.mp hgt)
  have hV₁_ne : V₁.Nonempty := by rw [← Finset.card_pos, card_outNeighborFinset, hv]; omega
  obtain ⟨u, huV₁, hu_eq⟩ :=
    Finset.exists_mem_eq_sup V₁ hV₁_ne (fun w ↦ D.arcCountBetween {w} V₂)
  have hcard_ge : t + 1 ≤ #(V₂ ∩ outNeighborFinset D u) := by
    rw [← arcCountBetween_singleton_left_eq_card_inter D u V₂]
    exact hα₁_ge.trans_eq (show alphaOne D v = D.arcCountBetween {u} V₂ from hu_eq)
  obtain ⟨U', hU'_sub, hU'_card⟩ := Finset.exists_subset_card_eq hcard_ge
  have hU'V₂ : U' ⊆ V₂ := fun x hx ↦ (Finset.mem_inter.mp (hU'_sub hx)).1
  have hU'u : U' ⊆ outNeighborFinset D u := fun x hx ↦ (Finset.mem_inter.mp (hU'_sub hx)).2
  have ht1_le : t + 1 ≤ n - Δ := by
    have hle := Finset.card_le_card hU'V₂; rwa [hU'_card, card_complFinset, hv] at hle
  have hU'_univ_lo : (t + 1) * Δ ≤ D.arcCountBetween U' Finset.univ + slackA D v := by
    have hsp := arcCountBetween_sdiff_add_left D hU'V₂ Finset.univ
    have hrest := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (V₂ \ U')
    rw [Finset.card_sdiff_of_subset hU'V₂, card_complFinset, hv, hU'_card] at hrest
    have ha_le : D.arcCountBetween V₂ Finset.univ ≤ Δ * (n - Δ) := by
      have h := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D V₂
      rwa [card_complFinset, hv, mul_comm] at h
    have hmul : (n - Δ - (t + 1)) * Δ + (t + 1) * Δ = Δ * (n - Δ) := by
      rw [← add_mul, Nat.sub_add_cancel ht1_le, mul_comm]
    have ha_def : D.arcCountBetween V₂ Finset.univ + slackA D v = Δ * (n - Δ) := by
      have ha_le' : D.arcCountBetween V₂ Finset.univ ≤ Δ * (n - Δ) := ha_le
      have hsp' : slackA D v = Δ * (n - Δ) - D.arcCountBetween V₂ Finset.univ := rfl
      omega
    have hU'_sp := arcCountBetween_sdiff_add_left D hU'V₂ Finset.univ
    have hrest' : D.arcCountBetween (V₂ \ U') Finset.univ ≤ (n - Δ - (t + 1)) * Δ := by
      simpa only [n, Δ] using hrest
    linarith [ha_def, hU'_sp, hrest', hmul]
  have hU'_V₂ : D.arcCountBetween U' V₂ ≤ (t + 1) * t := by
    have h := arcCountBetween_le_card_mul_of_forall_le D (A := U') (B := V₂) (k := t)
      fun x hx ↦ (arcCountBetween_le_alphaTwo D (hU'V₂ hx)).trans hα₂
    rwa [hU'_card] at h
  have hU'_V₁ : D.arcCountBetween U' V₁ ≤ t * Δ + 1 := by
    have hu_sub : ({u} : Finset V) ⊆ V₁ := Finset.singleton_subset_iff.mpr huV₁
    have hsp := arcCountBetween_sdiff_add_right D U' hu_sub
    have hu_not : u ∉ V₁ \ {u} := by simp
    have h1 := arcCountBetween_le_mul_of_not_mem hD hfree hu_not hU'u
    rw [Finset.card_sdiff_of_subset hu_sub, card_outNeighborFinset, hv,
      Finset.card_singleton] at h1
    have h2 : D.arcCountBetween U' {u} ≤ t + 1 := by
      simpa [hU'_card] using arcCountBetween_le_mul' D U' {u}
    have hmul : t * (Δ - 1) + (t + 1) = t * Δ + 1 := by
      have : t * (Δ - 1) + t = t * Δ := by
        calc t * (Δ - 1) + t = t * (Δ - 1) + t * 1 := by rw [mul_one]
          _ = t * (Δ - 1 + 1) := (mul_add _ _ _).symm
          _ = t * Δ := by congr 1; omega
      omega
    change D.arcCountBetween U' (V₁ \ {u}) + D.arcCountBetween U' {u} =
      D.arcCountBetween U' V₁ at hsp
    change D.arcCountBetween U' (V₁ \ {u}) ≤ t * (Δ - 1) at h1
    omega
  have hU'_sp : D.arcCountBetween U' Finset.univ =
      D.arcCountBetween U' V₁ + D.arcCountBetween U' V₂ := by
    conv_lhs => rw [← outNeighborFinset_union_compl D v]
    exact arcCountBetween_union_right' D U' (disjoint_outNeighborFinset_compl D v)
  have hΔ_hi : Δ ≤ t ^ 2 + t + 1 + slackA D v := by
    have hmul1 : (t + 1) * Δ = t * Δ + Δ := add_one_mul t Δ
    have hmul2 : (t + 1) * t = t ^ 2 + t := by ring
    omega
  exact alphaOne_step_ineq ht hcub h4a hΔ_hi

/-- In any finite loopless `multiTwoPath (t + 1)`-free digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, `phiBound (Fintype.card V) t ≤ D.arcCount`, and
`D.maxInDegree ≤ D.maxOutDegree`, every vertex `v` of outdegree `maxTotalDegree D` has
`reciprocityCount D v ≤ 2 * t`. -/
theorem reciprocityCount_le_two_mul_of_phiBound_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    reciprocityCount D v ≤ 2 * t := by
  classical exact (alphaTwo_le_and_reciprocityCount_le_two_mul ht hth hD hfree hphi hdeg hv).2

/-- In any finite loopless `multiTwoPath (t + 1)`-free digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, `phiBound (Fintype.card V) t ≤ D.arcCount`, and
`D.maxInDegree ≤ D.maxOutDegree`, every vertex `v` of outdegree `maxTotalDegree D` satisfies
`complementOutMax D v ≤ t`. -/
theorem complementOutMax_le_of_phiBound_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    complementOutMax D v ≤ t := by
  classical
  rw [complementOutMax_eq_max_parts D v]
  exact max_le (alphaOne_le ht hth hD hfree hphi hdeg hv)
    (alphaTwo_le_and_reciprocityCount_le_two_mul ht hth hD hfree hphi hdeg hv).1

end BootstrapSteps

/-! ### Section 3: Exact Value of $\Delta$ and Tightened Slack Bound -/

section ExactMaxDegree

variable {V : Type*} [Fintype V]

/-- If `D.outDegree u = maxTotalDegree D` and `¬ D.Adj u w`, then
`4 * maxTotalDegree D ≤ 4 * D.outDegree w + 8 * t + t ^ 2`. -/
private lemma four_mul_maxTotalDegree_le_of_not_adj {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {u w : V} (hu : D.outDegree u = maxTotalDegree D)
    (huw : ¬ D.Adj u w) : 4 * maxTotalDegree D ≤ 4 * D.outDegree w + 8 * t + t ^ 2 := by
  classical
  let n := Fintype.card V; let Δ := maxTotalDegree D
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have ⟨_, _, hΔ3, hnΔ2⟩ := rough_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have hτu := reciprocityCount_le_two_mul_of_phiBound_le ht hth hD hfree hphi hdeg hu
  have hw_mem : w ∈ complFinset D u := (mem_compl_outNeighborFinset_iff (D := D)).mpr huw
  have hw_sub : ({w} : Finset V) ⊆ complFinset D u := Finset.singleton_subset_iff.mpr hw_mem
  have hcompl : D.arcCountBetween (complFinset D u) Finset.univ ≤
      (n - Δ - 1) * Δ + D.outDegree w := by
    have hsp := arcCountBetween_sdiff_add_left D hw_sub Finset.univ
    have hrest := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (complFinset D u \ {w})
    rw [Finset.card_sdiff_of_subset hw_sub, card_complFinset, hu, Finset.card_singleton] at hrest
    rw [arcCountBetween_singleton_univ] at hsp
    dsimp only [n, Δ] at *; omega
  have harc : D.arcCount ≤ ((n - Δ - 1) * Δ + D.outDegree w + 2 * t) + t * (n - 1) := by
    have h1 := arcCount_le_compl_add_tau hD hfree u
    dsimp only [n, Δ] at *; omega
  have hsq := sq_sub_le_four_mul_of_arcCount_le (by omega) (by omega) hphi harc
  have hcast : (((n - Δ - 1) * Δ + D.outDegree w + 2 * t : ℕ) : ℤ) =
      ((n : ℤ) - Δ - 1) * Δ + D.outDegree w + 2 * t := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n - Δ), Nat.cast_sub (by omega : Δ ≤ n)]
    push_cast; ring
  rw [hcast] at hsq
  have hZ : 4 * (Δ : ℤ) ≤ 4 * (D.outDegree w : ℤ) + 8 * t + (t : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (2 * (Δ : ℤ) - n)]
  exact_mod_cast hZ

/-- Bounding `#V' ≤ t` where `V' = {w ∈ V₁(v) | 4 * Δ ≤ 4 * d^+(w) + 8 * t + t^2}`. -/
private lemma card_highOut_filter_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D)
    (dp : DecidablePred fun w ↦ 4 * maxTotalDegree D ≤ 4 * D.outDegree w + 8 * t + t ^ 2) :
    #(@Finset.filter V
      (fun w ↦ 4 * maxTotalDegree D ≤ 4 * D.outDegree w + 8 * t + t ^ 2)
      dp (outNeighborFinset D v)) ≤ t := by
  classical
  let Δ := maxTotalDegree D; let V₁ := outNeighborFinset D v
  let V' := @Finset.filter V (fun w ↦
    4 * maxTotalDegree D ≤ 4 * D.outDegree w + 8 * t + t ^ 2) dp V₁
  have ⟨hΔ_lo, _⟩ := two_mul_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have hcub := cubic_deg_lt_four_mul ht hth hΔ_lo
  have hα₁ := alphaOne_le ht hth hD hfree hphi hdeg hv
  have hpos : 12 * t + t ^ 2 ≤ 4 * Δ := by nlinarith
  have hpt : ∀ w ∈ V', 4 * Δ - (12 * t + t ^ 2) ≤ 4 * D.arcCountBetween {w} V₁ := by
    intro w hw
    have hwV₁ : w ∈ V₁ := (Finset.mem_filter.mp hw).1
    have hw_ineq : 4 * Δ ≤ 4 * D.outDegree w + 8 * t + t ^ 2 := (Finset.mem_filter.mp hw).2
    have hsp := outDegree_eq_arcCountBetween_outNeighborFinset_add_compl D w v
    have hw_compl : D.arcCountBetween {w} (complFinset D v) ≤ t :=
      (arcCountBetween_le_alphaOne D hwV₁).trans hα₁
    change D.outDegree w =
      D.arcCountBetween {w} V₁ + D.arcCountBetween {w} (complFinset D v) at hsp
    omega
  have hsum : #V' * (4 * Δ - (12 * t + t ^ 2)) ≤ 4 * (t * Δ) := by
    calc #V' * (4 * Δ - (12 * t + t ^ 2))
          = ∑ _w ∈ V', (4 * Δ - (12 * t + t ^ 2)) := by simp
      _ ≤ ∑ w ∈ V', 4 * D.arcCountBetween {w} V₁ := Finset.sum_le_sum hpt
      _ = 4 * D.arcCountBetween V' V₁ := by
        rw [← Finset.mul_sum, ← arcCountBetween_eq_sum_singleton_left]
      _ ≤ 4 * D.arcCountBetween V₁ V₁ :=
        Nat.mul_le_mul_left 4 (D.arcCountBetween_mono_left (Finset.filter_subset _ _) V₁)
      _ ≤ 4 * (t * Δ) := by
        have h := arcCountBetween_outNeighborFinset_self_le hD hfree v
        rw [hv] at h; exact Nat.mul_le_mul_left 4 h
  by_contra hgt
  exact highOut_step_ineq ht hcub hpos (Nat.lt_iff_add_one_le.mp (not_le.mp hgt)) hsum

/-- Deficit identity on `U = {u ∈ V₂(v) | d^+(u) < Δ}`: `e(U, V) + a = #U * Δ` and `#U ≤ a`. -/
private lemma lowOut_compl_arcCount_and_card_le [DecidableEq V] {D : Digraph V}
    {v : V} (hv : D.outDegree v = maxTotalDegree D) (hΔ_pos : 1 ≤ maxTotalDegree D) :
    let U := (complFinset D v).filter fun u ↦ D.outDegree u < maxTotalDegree D;
    D.arcCountBetween U Finset.univ + slackA D v = #U * maxTotalDegree D ∧ #U ≤ slackA D v := by
  intro U
  let n := Fintype.card V; let Δ := maxTotalDegree D; let V₂ := complFinset D v
  have hU_sub : U ⊆ V₂ := Finset.filter_subset _ V₂
  have hU_le : #U ≤ n - Δ := by
    have hle := Finset.card_le_card hU_sub; rwa [card_complFinset, hv] at hle
  have hsp := arcCountBetween_sdiff_add_left D hU_sub Finset.univ
  have hrest_eq : D.arcCountBetween (V₂ \ U) Finset.univ = (n - Δ - #U) * Δ := by
    rw [arcCountBetween_eq_sum_singleton_left]
    have hpt : ∀ u ∈ V₂ \ U, D.arcCountBetween {u} Finset.univ = Δ := by
      intro u hu; rw [arcCountBetween_singleton_univ]
      have huV₂ := (Finset.mem_sdiff.mp hu).1; have hu_notU := (Finset.mem_sdiff.mp hu).2
      have hge : ¬ D.outDegree u < Δ := fun hlt ↦ hu_notU (Finset.mem_filter.mpr ⟨huV₂, hlt⟩)
      exact le_antisymm (outDegree_le_maxTotalDegree D u) (Nat.not_lt.mp hge)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset hU_sub, card_complFinset, hv]
  have ha_le : D.arcCountBetween V₂ Finset.univ ≤ Δ * (n - Δ) := by
    have h := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D V₂
    rwa [card_complFinset, hv, mul_comm] at h
  have hmul : (n - Δ - #U) * Δ + #U * Δ = Δ * (n - Δ) := by
    rw [← add_mul, Nat.sub_add_cancel hU_le, mul_comm]
  have ha_def : D.arcCountBetween V₂ Finset.univ + slackA D v = Δ * (n - Δ) := by
    have hsp' : slackA D v = Δ * (n - Δ) - D.arcCountBetween V₂ Finset.univ := rfl
    omega
  have heq : D.arcCountBetween U Finset.univ + slackA D v = #U * Δ := by
    have hsp' := arcCountBetween_sdiff_add_left D hU_sub Finset.univ
    linarith [ha_def, hsp', hrest_eq, hmul]
  have hU_upper : D.arcCountBetween U Finset.univ ≤ #U * (Δ - 1) := by
    refine arcCountBetween_le_card_mul_of_forall_le D fun u hu ↦ ?_
    rw [arcCountBetween_singleton_univ]
    have hlt : D.outDegree u < Δ := (Finset.mem_filter.mp hu).2; omega
  have hmul2 : #U * (Δ - 1) + #U = #U * Δ := by
    calc #U * (Δ - 1) + #U = #U * (Δ - 1) + #U * 1 := by rw [mul_one]
      _ = #U * (Δ - 1 + 1) := (mul_add _ _ _).symm
      _ = #U * Δ := by congr 1; omega
  exact ⟨heq, by omega⟩

/-- Lower bound `(Fintype.card V + t + 1) / 2 ≤ maxTotalDegree D`. -/
private lemma ceil_le_maxTotalDegree {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) : (Fintype.card V + t + 1) / 2 ≤ maxTotalDegree D := by
  classical
  have _ : Nonempty V := nonempty_of_mainThreshold hth
  let n := Fintype.card V; let Δ := maxTotalDegree D
  obtain ⟨v, hv_out⟩ := D.exists_outDegree_eq_maxOutDegree
  have hv : D.outDegree v = Δ := hv_out.trans (maxTotalDegree_eq_maxOutDegree_of_ge hdeg).symm
  let V₁ := outNeighborFinset D v; let V₂ := complFinset D v
  let V' := V₁.filter fun w ↦ 4 * Δ ≤ 4 * D.outDegree w + 8 * t + t ^ 2
  let U := V₂.filter fun u ↦ D.outDegree u < Δ
  have ⟨_, _, hΔ3, _⟩ := rough_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have ⟨hΔ_lo, _⟩ := two_mul_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have hcub := cubic_deg_lt_four_mul ht hth hΔ_lo
  have hV'_le : #V' ≤ t := card_highOut_filter_le ht hth hD hfree hphi hdeg hv _
  have ⟨hα₂, _⟩ := alphaTwo_le_and_reciprocityCount_le_two_mul ht hth hD hfree hphi hdeg hv
  have h4slack := four_mul_slack_le ht hth hD hfree hphi hdeg hv
  have ⟨hU_eq, hU_le_a⟩ := lowOut_compl_arcCount_and_card_le hv (by omega)
  have hU_sub : U ⊆ V₂ := Finset.filter_subset _ V₂
  have hV'_sub : V' ⊆ V₁ := Finset.filter_subset _ V₁
  let m := #(V₁ \ V')
  have hm_eq : m + #V' = Δ := by
    dsimp only [m]; rw [Finset.card_sdiff_of_subset hV'_sub, card_outNeighborFinset, hv]
    exact Nat.sub_add_cancel (by rw [← hv, ← card_outNeighborFinset]; exact card_le_card hV'_sub)
  have h4m_gt : t ^ 3 + 9 * t ^ 2 + 8 * t < 4 * m := by nlinarith
  have hU_cut : #U * m ≤ D.arcCountBetween U (V₁ \ V') + slackA D v + slackA D v * t := by
    have hsp1 : D.arcCountBetween U Finset.univ =
        D.arcCountBetween U V₁ + D.arcCountBetween U V₂ := by
      conv_lhs => rw [← outNeighborFinset_union_compl D v]
      exact arcCountBetween_union_right' D U (disjoint_outNeighborFinset_compl D v)
    have hsp2 := arcCountBetween_sdiff_add_right D U hV'_sub
    have hUV₂ : D.arcCountBetween U V₂ ≤ slackA D v * t := by
      calc D.arcCountBetween U V₂ ≤ #U * t :=
          arcCountBetween_le_card_mul_of_forall_le D fun u hu ↦
            (arcCountBetween_le_alphaTwo D (hU_sub hu)).trans hα₂
        _ ≤ slackA D v * t := Nat.mul_le_mul_right t hU_le_a
    have hUV' : D.arcCountBetween U V' ≤ #U * #V' := arcCountBetween_le_mul' D U V'
    have hUΔ : #U * Δ = #U * m + #U * #V' := by rw [← mul_add, hm_eq]
    change D.arcCountBetween U (V₁ \ V') + D.arcCountBetween U V' = D.arcCountBetween U V₁ at hsp2
    change D.arcCountBetween U Finset.univ + slackA D v = #U * Δ at hU_eq
    omega
  have hfull_cut : D.arcCountBetween (V₂ \ U) (V₁ \ V') = (n - Δ - #U) * m := by
    rw [arcCountBetween_eq_sum_singleton_left]
    have hpt : ∀ u ∈ V₂ \ U, D.arcCountBetween {u} (V₁ \ V') = m := by
      intro u hu
      have huV₂ := (Finset.mem_sdiff.mp hu).1; have hu_notU := (Finset.mem_sdiff.mp hu).2
      have hu_deg : D.outDegree u = Δ := le_antisymm (outDegree_le_maxTotalDegree D u)
        (Nat.not_lt.mp fun hlt ↦ hu_notU (Finset.mem_filter.mpr ⟨huV₂, hlt⟩))
      rw [arcCountBetween_singleton_left_eq_card_inter]
      have hinter : (V₁ \ V') ∩ outNeighborFinset D u = V₁ \ V' := by
        refine Finset.inter_eq_left.mpr fun w hw ↦ ?_; rw [mem_outNeighborFinset_iff]
        by_contra hnot
        have hge := four_mul_maxTotalDegree_le_of_not_adj ht hth hD hfree hphi hdeg hu_deg hnot
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hge⟩)
      rw [hinter]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset hU_sub, card_complFinset, hv]
  have hV₁_cut : t * m ≤ D.arcCountBetween V₁ (V₁ \ V') + slackB D v t := by
    have hb_le : D.arcCountBetween V₁ V₁ ≤ t * Δ := by
      simpa only [hv] using arcCountBetween_outNeighborFinset_self_le hD hfree v
    have hsp := arcCountBetween_sdiff_add_right D V₁ hV'_sub
    have hv_notV' : v ∉ V' := fun hmem ↦
      notMem_outNeighborFinset_of_isLoopless hD v (hV'_sub hmem)
    have hV₁V' := arcCountBetween_outNeighborFinset_le_mul_of_not_mem hD hfree hv_notV'
    have htΔ : t * Δ = t * m + t * #V' := by rw [← mul_add, hm_eq]
    have hb_def : D.arcCountBetween V₁ V₁ + slackB D v t = t * Δ := by
      have hb_le' : D.arcCountBetween V₁ V₁ ≤ t * Δ := hb_le
      have hb_eq' : slackB D v t = t * Δ - D.arcCountBetween V₁ V₁ := rfl
      omega
    have hsp' := arcCountBetween_sdiff_add_right D V₁ hV'_sub
    have hV₁V'_le : D.arcCountBetween V₁ V' ≤ t * #V' := hV₁V'
    linarith [hb_def, hsp', hV₁V'_le, htΔ]
  have huniv_cut : D.arcCountBetween Finset.univ (V₁ \ V') =
      D.arcCountBetween V₁ (V₁ \ V') + D.arcCountBetween U (V₁ \ V') +
        D.arcCountBetween (V₂ \ U) (V₁ \ V') := by
    have h1 : D.arcCountBetween Finset.univ (V₁ \ V') =
        D.arcCountBetween V₁ (V₁ \ V') + D.arcCountBetween V₂ (V₁ \ V') := by
      conv_lhs => rw [← outNeighborFinset_union_compl D v]
      exact arcCountBetween_union_left' D (disjoint_outNeighborFinset_compl D v) (V₁ \ V')
    have h2 := arcCountBetween_sdiff_add_left D hU_sub (V₁ \ V')
    change D.arcCountBetween (V₂ \ U) (V₁ \ V') + D.arcCountBetween U (V₁ \ V') =
      D.arcCountBetween V₂ (V₁ \ V') at h2
    omega
  have hU_le_nΔ : #U ≤ n - Δ := by
    have hle := Finset.card_le_card hU_sub; rwa [card_complFinset, hv] at hle
  have hm_sum : #U * m + (n - Δ - #U) * m + t * m = (n - Δ + t) * m := by
    rw [← add_mul, ← add_mul, Nat.add_sub_of_le hU_le_nΔ]
  have h4_total : 4 * ((n - Δ + t) * m) ≤
      4 * D.arcCountBetween Finset.univ (V₁ \ V') + (t ^ 3 + 9 * t ^ 2 + 8 * t) := by
    have hsum1 : (n - Δ + t) * m ≤
        D.arcCountBetween Finset.univ (V₁ \ V') + slackA D v * t + (slackA D v + slackB D v t) := by
      omega
    have h4ab : 4 * (slackA D v + slackB D v t) ≤ t ^ 2 + 8 * t := by omega
    have h4at : 4 * (slackA D v * t) ≤ t ^ 3 + 8 * t ^ 2 := by
      have h4a : 4 * slackA D v ≤ t ^ 2 + 8 * t := by omega
      calc 4 * (slackA D v * t) = (4 * slackA D v) * t := (mul_assoc _ _ _).symm
        _ ≤ (t ^ 2 + 8 * t) * t := Nat.mul_le_mul_right t h4a
        _ = t ^ 3 + 8 * t ^ 2 := by ring
    omega
  have hex_in : ∃ w ∈ V₁ \ V', n - Δ + t ≤ D.inDegree w := by
    by_contra hall; push Not at hall
    have hsum_in : D.arcCountBetween Finset.univ (V₁ \ V') + m ≤ (n - Δ + t) * m := by
      rw [D.arcCountBetween_univ_left]
      calc (∑ w ∈ V₁ \ V', D.inDegree w) + m
          = ∑ w ∈ V₁ \ V', (D.inDegree w + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ _w ∈ V₁ \ V', (n - Δ + t) := Finset.sum_le_sum fun w hw ↦ hall w hw
        _ = (n - Δ + t) * m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨w, _, hw_in⟩ := hex_in
  have hw_max : D.inDegree w ≤ Δ := inDegree_le_maxTotalDegree D w
  have hΔ_le_n : Δ ≤ n := (maxTotalDegree_le_card_sub_one_of_isLoopless hD).trans (Nat.sub_le _ _)
  omega

/-- In any finite loopless `multiTwoPath (t + 1)`-free digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, `phiBound (Fintype.card V) t ≤ D.arcCount`, and
`D.maxInDegree ≤ D.maxOutDegree`, the maximum degree `maxTotalDegree D` equals
`(Fintype.card V + t + 1) / 2`. -/
theorem maxTotalDegree_eq_of_phiBound_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    maxTotalDegree D = (Fintype.card V + t + 1) / 2 := by
  classical
  have _ : Nonempty V := nonempty_of_mainThreshold hth
  let n := Fintype.card V; let Δ := maxTotalDegree D; let Δ₀ := (n + t + 1) / 2
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have hlo : Δ₀ ≤ Δ := ceil_le_maxTotalDegree ht hth hD hfree hphi hdeg
  refine le_antisymm ?_ hlo
  by_contra hgt
  have hΔ_ge : Δ₀ + 1 ≤ Δ := Nat.lt_iff_add_one_le.mp (not_le.mp hgt)
  have hΔ_le : Δ ≤ n - 1 := maxTotalDegree_le_card_sub_one_of_isLoopless hD
  obtain ⟨v, hv_out⟩ := D.exists_outDegree_eq_maxOutDegree
  have hv : D.outDegree v = Δ := hv_out.trans (maxTotalDegree_eq_maxOutDegree_of_ge hdeg).symm
  have hτ := reciprocityCount_le_two_mul_of_phiBound_le ht hth hD hfree hphi hdeg hv
  have harc_hi : D.arcCount ≤ Δ * (n - Δ) + t * (n - 1) + 2 * t := by
    have h1 := arcCount_le_compl_add_tau hD hfree v
    have h3 := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (complFinset D v)
    rw [card_complFinset, hv, mul_comm] at h3
    dsimp only [n, Δ] at *; omega
  have hphi_lo : Δ₀ * (n - Δ₀) + t * n ≤ D.arcCount := by
    have h := (ceil_mul_floor_add_mul_le_phiBound n t).trans hphi
    have hsub : n - Δ₀ = (n - t) / 2 := by omega
    change Δ₀ * ((n - t) / 2) + t * n ≤ D.arcCount at h
    rwa [← hsub] at h
  have h2Δ₀ : n + t ≤ 2 * Δ₀ := by omega
  have hgapZ : ((Δ : ℤ) * ((n : ℤ) - Δ)) + (t : ℤ) + 1 ≤ (Δ₀ : ℤ) * ((n : ℤ) - Δ₀) := by
    have h1 : 1 ≤ (Δ : ℤ) - Δ₀ := by exact_mod_cast Nat.le_sub_of_add_le' hΔ_ge
    have h2 : (t : ℤ) + 1 ≤ (Δ : ℤ) + Δ₀ - n := by omega
    have hprod : 1 * ((t : ℤ) + 1) ≤ ((Δ : ℤ) - Δ₀) * ((Δ : ℤ) + Δ₀ - n) :=
      mul_le_mul h1 h2 (by positivity) (by linarith)
    linarith [show (Δ₀ : ℤ) * ((n : ℤ) - Δ₀) - (Δ : ℤ) * ((n : ℤ) - Δ) =
      ((Δ : ℤ) - Δ₀) * ((Δ : ℤ) + Δ₀ - n) by ring]
  have hgap : Δ * (n - Δ) + t + 1 ≤ Δ₀ * (n - Δ₀) := by
    zify [show Δ ≤ n by omega, show Δ₀ ≤ n by omega]; exact hgapZ
  have htn : t * (n - 1) + 2 * t = t * n + t := by
    have : t * (n - 1) + t = t * n := by
      calc t * (n - 1) + t = t * (n - 1) + t * 1 := by rw [mul_one]
        _ = t * (n - 1 + 1) := (mul_add _ _ _).symm
        _ = t * n := by congr 1; omega
    omega
  omega

/-- Rational-ceiling reformulation of `maxTotalDegree_eq_of_phiBound_le`:
`maxTotalDegree D = ⌈((Fintype.card V : ℚ) + t) / 2⌉₊`. -/
theorem maxTotalDegree_eq_natCeil_of_phiBound_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    maxTotalDegree D = ⌈((Fintype.card V : ℚ) + t) / 2⌉₊ := by
  rw [maxTotalDegree_eq_of_phiBound_le ht hth hD hfree hphi hdeg]
  let n := Fintype.card V; let q := (n + t + 1) / 2
  have hq_pos : 0 < q := by omega
  have hlo : 2 * (q : ℤ) - 2 < (n : ℤ) + t := by omega
  have hhi : (n : ℤ) + t ≤ 2 * (q : ℤ) := by omega
  refine ((Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩).symm
  · have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub hq_pos
    have hlo' : (2 : ℚ) * q - 2 < (n : ℚ) + t := by exact_mod_cast hlo
    linarith
  · have hhi' : (n : ℚ) + t ≤ (2 : ℚ) * q := by exact_mod_cast hhi
    linarith

/-- Tightened cut-slack bound `a + b + c ≤ t`. -/
private lemma slack_sum_le [DecidableEq V] {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    slackA D v + slackB D v t + slackC D v t ≤ t := by
  let n := Fintype.card V; let Δ := maxTotalDegree D
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have hΔ_eq : Δ = (n + t + 1) / 2 := maxTotalDegree_eq_of_phiBound_le ht hth hD hfree hphi hdeg
  have hτ := reciprocityCount_le_two_mul_of_phiBound_le ht hth hD hfree hphi hdeg hv
  have hslack := arcCount_add_slack_eq (t := t) hD hfree hv
  have hphi_lo : Δ * (n - Δ) + t * n ≤ D.arcCount := by
    have h := (ceil_mul_floor_add_mul_le_phiBound n t).trans hphi
    have hsub : n - Δ = (n - t) / 2 := by omega
    change ((n + t + 1) / 2) * ((n - t) / 2) + t * n ≤ D.arcCount at h
    rw [← hΔ_eq, ← hsub] at h; exact h
  have htn : t * (n - 1) + t = t * n := by
    calc t * (n - 1) + t = t * (n - 1) + t * 1 := by rw [mul_one]
      _ = t * (n - 1 + 1) := (mul_add _ _ _).symm
      _ = t * n := by congr 1; omega
  dsimp only [n, Δ] at *; omega

end ExactMaxDegree

/-! ### Section 4: Minimum Reciprocity Bound Among Maximum-Outdegree Vertices -/

section MinReciprocity

variable {V : Type*} [Fintype V]

/-- If `D.outDegree u₂ = maxTotalDegree D` and `D.outDegree u₁ + t < maxTotalDegree D`, then
`D.Adj u₂ u₁`. -/
private lemma adj_of_outDegree_eq_maxTotalDegree_of_lt {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {u₁ u₂ : V}
    (hu₂ : D.outDegree u₂ = maxTotalDegree D) (hu₁ : D.outDegree u₁ + t < maxTotalDegree D) :
    D.Adj u₂ u₁ := by
  classical
  by_contra hnot
  let n := Fintype.card V; let Δ := maxTotalDegree D
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  have hΔ_eq : Δ = (n + t + 1) / 2 := maxTotalDegree_eq_of_phiBound_le ht hth hD hfree hphi hdeg
  have hτ := reciprocityCount_le_two_mul_of_phiBound_le ht hth hD hfree hphi hdeg hu₂
  have hu₁_mem : u₁ ∈ complFinset D u₂ := (mem_compl_outNeighborFinset_iff (D := D)).mpr hnot
  have hu₁_sub : ({u₁} : Finset V) ⊆ complFinset D u₂ := Finset.singleton_subset_iff.mpr hu₁_mem
  have hcompl : D.arcCountBetween (complFinset D u₂) Finset.univ ≤
      (n - Δ - 1) * Δ + D.outDegree u₁ := by
    have hsp := arcCountBetween_sdiff_add_left D hu₁_sub Finset.univ
    have hrest := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D (complFinset D u₂ \ {u₁})
    rw [Finset.card_sdiff_of_subset hu₁_sub, card_complFinset, hu₂, Finset.card_singleton] at hrest
    rw [arcCountBetween_singleton_univ] at hsp
    dsimp only [n, Δ] at *; omega
  have harc_hi : D.arcCount ≤ t * (n - 1) + 2 * t + (n - Δ - 1) * Δ + D.outDegree u₁ := by
    have h1 := arcCount_le_compl_add_tau hD hfree u₂
    dsimp only [n, Δ] at *; omega
  have hphi_lo : Δ * (n - Δ) + t * n ≤ D.arcCount := by
    have h := (ceil_mul_floor_add_mul_le_phiBound n t).trans hphi
    have hsub : n - Δ = (n - t) / 2 := by omega
    change ((n + t + 1) / 2) * ((n - t) / 2) + t * n ≤ D.arcCount at h
    rw [← hΔ_eq, ← hsub] at h; exact h
  have hmulΔ : (n - Δ - 1) * Δ + Δ = Δ * (n - Δ) := by
    have h1 : 1 ≤ n - Δ := by omega
    calc (n - Δ - 1) * Δ + Δ = (n - Δ - 1) * Δ + 1 * Δ := by rw [one_mul]
      _ = (n - Δ - 1 + 1) * Δ := (add_mul _ _ _).symm
      _ = Δ * (n - Δ) := by rw [Nat.sub_add_cancel h1, mul_comm]
  have htn : t * (n - 1) + t = t * n := by
    calc t * (n - 1) + t = t * (n - 1) + t * 1 := by rw [mul_one]
      _ = t * (n - 1 + 1) := (mul_add _ _ _).symm
      _ = t * n := by congr 1; omega
  omega

/-- Lower bound `#V₂ ≤ #V₂* + t ^ 2 + t + 1` in the contradiction proof of part (3). -/
private lemma card_complFinset_le_card_goodIn [DecidableEq V] {D : Digraph V} {t : ℕ}
    (ht : 2 ≤ t) (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v₀ : V} (hv₀ : D.outDegree v₀ = maxTotalDegree D) :
    let V₁ := outNeighborFinset D v₀;
    let V₂ := complFinset D v₀;
    let S := V₁.filter fun u ↦ maxTotalDegree D ≤ D.outDegree u + t;
    let V₁s := V₁ \ S;
    let F := V₂.filter fun u ↦ D.outDegree u = maxTotalDegree D;
    let V₂s := (F \ {v₀}).filter fun u ↦ D.arcCountBetween V₁s {u} = t;
    #V₂ ≤ #V₂s + t ^ 2 + t + 1 ∧ #S ≤ t ∧ #(V₂ \ F) ≤ slackA D v₀ := by
  intro V₁ V₂ S V₁s F V₂s
  let Δ := maxTotalDegree D
  have ⟨_, _, hΔ3, _⟩ := rough_maxTotalDegree_bounds ht hth hD hfree hphi hdeg
  have hα₁ := alphaOne_le ht hth hD hfree hphi hdeg hv₀
  have hslack := slack_sum_le ht hth hD hfree hphi hdeg hv₀
  have hS_le : #S ≤ t := by
    let V' := V₁.filter fun w ↦ 4 * Δ ≤ 4 * D.outDegree w + 8 * t + t ^ 2
    have hsub : S ⊆ V' := by
      intro w hw; obtain ⟨hwV₁, hw_ineq⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwV₁, by omega⟩
    exact (Finset.card_le_card hsub).trans (card_highOut_filter_le ht hth hD hfree hphi hdeg hv₀ _)
  have hV₂F_eq : V₂ \ F = V₂.filter fun u ↦ D.outDegree u < Δ := by
    ext u; simp only [F, Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨hu, hnot⟩ ↦ ⟨hu, lt_of_le_of_ne (outDegree_le_maxTotalDegree D u) (hnot ⟨hu, ·⟩)⟩,
      fun ⟨hu, hlt⟩ ↦ ⟨hu, fun ⟨_, heq⟩ ↦ hlt.ne heq⟩⟩
  have hV₂F_le : #(V₂ \ F) ≤ slackA D v₀ := by
    rw [hV₂F_eq]; exact (lowOut_compl_arcCount_and_card_le hv₀ (by omega)).2
  let B := (F \ {v₀}) \ V₂s
  have hS_sub : S ⊆ V₁ := Finset.filter_subset _ V₁
  have hB_sub_F : B ⊆ F \ {v₀} := Finset.sdiff_subset
  have hFv₀_sub : F \ {v₀} ⊆ V₂ \ {v₀} :=
    Finset.sdiff_subset_sdiff (Finset.filter_subset _ V₂) Subset.rfl
  have hB_sub_V₂v₀ : B ⊆ V₂ \ {v₀} := hB_sub_F.trans hFv₀_sub
  have hpt_V₁ : ∀ u ∈ V₂ \ {v₀}, D.arcCountBetween V₁ {u} ≤ t := by
    intro u hu
    have hv₀_not : v₀ ∉ ({u} : Finset V) := by
      rw [Finset.mem_singleton]
      exact fun heq ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr heq.symm)
    simpa using arcCountBetween_outNeighborFinset_le_mul_of_not_mem hD hfree hv₀_not
  have hB_pt : ∀ u ∈ B, 1 ≤ (t - D.arcCountBetween V₁ {u}) + D.arcCountBetween S {u} := by
    intro u hu; have huFv₀ := (Finset.mem_sdiff.mp hu).1
    have hne : D.arcCountBetween V₁s {u} ≠ t := fun heq ↦
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huFv₀, heq⟩)
    have hsp := arcCountBetween_sdiff_add_left D hS_sub {u}
    have hle := hpt_V₁ u (hFv₀_sub huFv₀)
    dsimp only [V₁, S, V₁s] at *; omega
  have hsum_c : ∑ u ∈ B, (t - D.arcCountBetween V₁ {u}) ≤ slackC D v₀ t := by
    calc ∑ u ∈ B, (t - D.arcCountBetween V₁ {u})
          ≤ ∑ u ∈ V₂ \ {v₀}, (t - D.arcCountBetween V₁ {u}) :=
            Finset.sum_le_sum_of_subset hB_sub_V₂v₀
      _ = ∑ _u ∈ V₂ \ {v₀}, t - ∑ u ∈ V₂ \ {v₀}, D.arcCountBetween V₁ {u} := by
            refine Nat.eq_sub_of_add_eq ?_; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hpt_V₁ u hu)
      _ = slackC D v₀ t := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, ← arcCountBetween_eq_sum_singleton_right,
              card_complFinset_sdiff_singleton hD v₀, hv₀]; rfl
  have hsum_S : ∑ u ∈ B, D.arcCountBetween S {u} ≤ t ^ 2 := by
    rw [← arcCountBetween_eq_sum_singleton_right]
    have hB_V₂ : B ⊆ V₂ := fun u hu ↦ (Finset.mem_sdiff.mp (hB_sub_V₂v₀ hu)).1
    calc D.arcCountBetween S B ≤ D.arcCountBetween S V₂ := D.arcCountBetween_mono_right S hB_V₂
      _ ≤ #S * t := arcCountBetween_le_card_mul_of_forall_le D fun x hx ↦
          (arcCountBetween_le_alphaOne D (hS_sub hx)).trans hα₁
      _ ≤ t * t := Nat.mul_le_mul_right t hS_le
      _ = t ^ 2 := (sq t).symm
  have hB_card : #B ≤ slackC D v₀ t + t ^ 2 := by
    calc #B = ∑ _u ∈ B, 1 := by simp
      _ ≤ ∑ u ∈ B, ((t - D.arcCountBetween V₁ {u}) + D.arcCountBetween S {u}) :=
            Finset.sum_le_sum hB_pt
      _ = ∑ u ∈ B, (t - D.arcCountBetween V₁ {u}) + ∑ u ∈ B, D.arcCountBetween S {u} :=
            Finset.sum_add_distrib
      _ ≤ slackC D v₀ t + t ^ 2 := Nat.add_le_add hsum_c hsum_S
  have hv₀F : ({v₀} : Finset V) ⊆ F :=
    Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨mem_complFinset_of_isLoopless hD v₀, hv₀⟩)
  have hcard1 : #(F \ {v₀}) + 1 = #F := by
    have h := Finset.card_sdiff_add_card_eq_card hv₀F; rwa [Finset.card_singleton] at h
  have hcard2 := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun u ↦ D.outDegree u = Δ) V₂)
  have hcard3 := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun u ↦ D.arcCountBetween V₁s {u} = t) (F \ {v₀}))
  change #B + #V₂s = #(F \ {v₀}) at hcard3
  change #(V₂ \ F) + #F = #V₂ at hcard2
  refine ⟨by omega, hS_le, hV₂F_le⟩

private lemma two_mul_card_le_twoStepTriples [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {v₀ : V} {F V₂s : Finset V} (hF_sub : F ⊆ complFinset D v₀)
    (hV₂s_sub : V₂s ⊆ complFinset D v₀)
    (hin_ge : ∀ u ∈ F \ {v₀}, 2 ≤ D.arcCountBetween (complFinset D v₀) {u}) :
    2 * #(V₂s.filter fun u ↦ 2 ≤ D.arcCountBetween F {u}) ≤
      #((complFinset D v₀ ×ˢ (complFinset D v₀ ×ˢ V₂s)).filter fun x ↦
        x.1 ≠ x.2.2 ∧ D.Adj x.1 x.2.1 ∧ D.Adj x.2.1 x.2.2) := by
  let V₂ := complFinset D v₀
  let G := V₂s.filter fun u ↦ 2 ≤ D.arcCountBetween F {u}
  let P : Finset (V × V × V) :=
    (V₂ ×ˢ (V₂ ×ˢ V₂s)).filter fun x ↦ x.1 ≠ x.2.2 ∧ D.Adj x.1 x.2.1 ∧ D.Adj x.2.1 x.2.2
  have hP_eq : #P = ∑ u ∈ V₂s, ∑ w ∈ V₂, ∑ z ∈ V₂,
      if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    rw [show (∑ w ∈ V₂ ×ˢ V₂s, ∑ z ∈ V₂,
          if z ≠ w.2 ∧ D.Adj z w.1 ∧ D.Adj w.1 w.2 then 1 else 0) =
        ∑ u ∈ V₂s, ∑ w ∈ V₂, ∑ z ∈ V₂,
          if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0 by
      rw [Finset.sum_product]; exact Finset.sum_comm]
  change 2 * #G ≤ #P
  rw [hP_eq]
  have hG_sub : G ⊆ V₂s := Finset.filter_subset _ V₂s
  have hterm_u : ∀ u ∈ G, 2 ≤ ∑ w ∈ V₂, ∑ z ∈ V₂,
      if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0 := by
    intro u hu
    have huV₂ : u ∈ V₂ := hV₂s_sub (hG_sub hu)
    have hu_inF : 2 ≤ #(F ∩ inNeighborFinset D u) := by
      rw [← arcCountBetween_singleton_right_eq_card_inter D F u]
      exact (Finset.mem_filter.mp hu).2
    have hFin_sub : F ∩ inNeighborFinset D u ⊆ V₂ := Finset.inter_subset_left.trans hF_sub
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hFin_sub)
    have hterm_w : ∀ w ∈ F ∩ inNeighborFinset D u,
        1 ≤ ∑ z ∈ V₂, if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0 := by
      intro w hw
      have hwF := (Finset.mem_inter.mp hw).1
      have hwu : D.Adj w u := mem_inNeighborFinset_iff.mp (Finset.mem_inter.mp hw).2
      have hw_ne_v₀ : w ≠ v₀ := fun heq ↦
        (Finset.mem_sdiff.mp huV₂).2 (mem_outNeighborFinset_iff.mpr (heq ▸ hwu))
      have hge2 : 2 ≤ #(V₂ ∩ inNeighborFinset D w) := by
        rw [← arcCountBetween_singleton_right_eq_card_inter D V₂ w]
        exact hin_ge w (Finset.mem_sdiff.mpr ⟨hwF, Finset.notMem_singleton.mpr hw_ne_v₀⟩)
      have h1 : 1 ≤ #((V₂ ∩ inNeighborFinset D w) \ {u}) := by
        have := Finset.card_sdiff_add_card_inter (V₂ ∩ inNeighborFinset D w) {u}
        have hle1 : #((V₂ ∩ inNeighborFinset D w) ∩ {u}) ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton u)
        omega
      refine h1.trans ?_
      have hsub_z : (V₂ ∩ inNeighborFinset D w) \ {u} ⊆
          V₂.filter (fun z ↦ z ≠ u ∧ D.Adj z w ∧ D.Adj w u) := by
        intro z hz; obtain ⟨hz_in, hz_ne⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨hzV₂, hzw⟩ := Finset.mem_inter.mp hz_in
        exact Finset.mem_filter.mpr
          ⟨hzV₂, Finset.notMem_singleton.mp hz_ne, mem_inNeighborFinset_iff.mp hzw, hwu⟩
      exact (Finset.card_le_card hsub_z).trans_eq (Finset.card_filter _ _)
    calc 2 ≤ #(F ∩ inNeighborFinset D u) * 1 := by omega
      _ = ∑ _w ∈ F ∩ inNeighborFinset D u, 1 := by simp
      _ ≤ ∑ w ∈ F ∩ inNeighborFinset D u,
            ∑ z ∈ V₂, if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0 := Finset.sum_le_sum hterm_w
  calc 2 * #G = ∑ _u ∈ G, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ G, ∑ w ∈ V₂, ∑ z ∈ V₂,
          if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0 := Finset.sum_le_sum hterm_u
    _ ≤ ∑ u ∈ V₂s, ∑ w ∈ V₂, ∑ z ∈ V₂,
          if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0 := Finset.sum_le_sum_of_subset hG_sub

private lemma card_badTwoStepTriples_le [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {v₀ : V} {F V₂s : Finset V} {t : ℕ} (hV₂s_sub : V₂s ⊆ complFinset D v₀)
    (hV₂F_le : #(complFinset D v₀ \ F) ≤ t) (hα₂ : alphaTwo D v₀ ≤ t) :
    #((((complFinset D v₀ ×ˢ (complFinset D v₀ ×ˢ V₂s)).filter fun x ↦
        x.1 ≠ x.2.2 ∧ D.Adj x.1 x.2.1 ∧ D.Adj x.2.1 x.2.2)).filter fun x ↦
      x.1 ∈ complFinset D v₀ \ F) ≤ t ^ 3 := by
  let V₂ := complFinset D v₀
  let P : Finset (V × V × V) :=
    (V₂ ×ˢ (V₂ ×ˢ V₂s)).filter fun x ↦ x.1 ≠ x.2.2 ∧ D.Adj x.1 x.2.1 ∧ D.Adj x.2.1 x.2.2
  let P_bad := P.filter fun x ↦ x.1 ∈ V₂ \ F
  have hP_bad_eq : P_bad =
      ((V₂ \ F) ×ˢ (V₂ ×ˢ V₂s)).filter fun x ↦
        x.1 ≠ x.2.2 ∧ D.Adj x.1 x.2.1 ∧ D.Adj x.2.1 x.2.2 := by
    ext ⟨z, w, u⟩
    simp only [P_bad, P, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    tauto
  change #P_bad ≤ t ^ 3
  rw [hP_bad_eq, Finset.card_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]
  have hterm_z : ∀ z ∈ V₂ \ F,
      (∑ w ∈ V₂, ∑ u ∈ V₂s, if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0) ≤ t ^ 2 := by
    intro z hz; have hzV₂ := (Finset.mem_sdiff.mp hz).1
    have hterm_w : ∀ w ∈ V₂,
        (∑ u ∈ V₂s, if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0) ≤
          if D.Adj z w then t else 0 := by
      intro w hw
      by_cases hzw : D.Adj z w
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hzw).elim]
        calc (∑ u ∈ V₂s, if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0)
              ≤ ∑ u ∈ V₂s, if D.Adj w u then 1 else 0 := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                by_cases hzu : z = u <;> by_cases hwu : D.Adj w u <;> simp [hzu, hwu, hzw]
          _ ≤ ∑ u ∈ V₂, if D.Adj w u then 1 else 0 := Finset.sum_le_sum_of_subset hV₂s_sub
          _ = #(V₂ ∩ outNeighborFinset D w) := by
                rw [← Finset.card_filter]; congr 1; ext u; simp
          _ ≤ t := by
                rw [← arcCountBetween_singleton_left_eq_card_inter D w V₂]
                exact (arcCountBetween_le_alphaTwo D hw).trans hα₂
      · simp [hzw]
    calc (∑ w ∈ V₂, ∑ u ∈ V₂s, if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0)
          ≤ ∑ w ∈ V₂, if D.Adj z w then t else 0 := Finset.sum_le_sum hterm_w
      _ = #(V₂ ∩ outNeighborFinset D z) * t := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 2; ext w; simp
      _ ≤ t * t := by
            rw [← arcCountBetween_singleton_left_eq_card_inter D z V₂]
            exact Nat.mul_le_mul_right t ((arcCountBetween_le_alphaTwo D hzV₂).trans hα₂)
      _ = t ^ 2 := (sq t).symm
  calc (∑ z ∈ V₂ \ F, ∑ w ∈ V₂, ∑ u ∈ V₂s, if z ≠ u ∧ D.Adj z w ∧ D.Adj w u then 1 else 0)
        ≤ ∑ _z ∈ V₂ \ F, t ^ 2 := Finset.sum_le_sum hterm_z
    _ = #(V₂ \ F) * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ t * t ^ 2 := Nat.mul_le_mul_right (t ^ 2) hV₂F_le
    _ = t ^ 3 := by ring

/-- Refutation of `∀ u, D.outDegree u = maxTotalDegree D → t + 2 ≤ reciprocityCount D u`. -/
private lemma not_forall_reciprocityCount_ge_add_two {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    ¬ ∀ u : V, D.outDegree u = maxTotalDegree D → t + 2 ≤ reciprocityCount D u := by
  classical
  intro hall
  have _ : Nonempty V := nonempty_of_mainThreshold hth
  let n := Fintype.card V; let Δ := maxTotalDegree D
  have hcub_n : t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n := cubic_le_of_mainThreshold hth
  have hΔ_eq : Δ = (n + t + 1) / 2 := maxTotalDegree_eq_of_phiBound_le ht hth hD hfree hphi hdeg
  obtain ⟨v₀, hv₀_out⟩ := D.exists_outDegree_eq_maxOutDegree
  have hv₀ : D.outDegree v₀ = Δ := hv₀_out.trans (maxTotalDegree_eq_maxOutDegree_of_ge hdeg).symm
  let V₁ := outNeighborFinset D v₀; let V₂ := complFinset D v₀
  let S := V₁.filter fun u ↦ Δ ≤ D.outDegree u + t; let V₁s := V₁ \ S
  let F := V₂.filter fun u ↦ D.outDegree u = Δ
  let V₂s := (F \ {v₀}).filter fun u ↦ D.arcCountBetween V₁s {u} = t
  have ⟨hV₂_le_V₂s, _, hV₂F_le_a⟩ :=
    card_complFinset_le_card_goodIn ht hth hD hfree hphi hdeg hv₀
  have hslack := slack_sum_le ht hth hD hfree hphi hdeg hv₀
  have ⟨hα₂, _⟩ := alphaTwo_le_and_reciprocityCount_le_two_mul ht hth hD hfree hphi hdeg hv₀
  have hV₂F_le : #(V₂ \ F) ≤ t := hV₂F_le_a.trans (by omega)
  have hF_sub : F ⊆ V₂ := Finset.filter_subset _ V₂
  have hV₂s_sub_Fv₀ : V₂s ⊆ F \ {v₀} := Finset.filter_subset _ (F \ {v₀})
  have hV₂s_sub_V₂ : V₂s ⊆ V₂ := fun u hu ↦ hF_sub (Finset.mem_sdiff.mp (hV₂s_sub_Fv₀ hu)).1
  have hinV₂_ge_two : ∀ u ∈ F \ {v₀}, 2 ≤ D.arcCountBetween V₂ {u} := by
    intro u hu
    have huF := (Finset.mem_sdiff.mp hu).1
    have hu_deg : D.outDegree u = Δ := (Finset.mem_filter.mp huF).2
    have hin_ge : t + 2 ≤ D.inDegree u := (hall u hu_deg).trans (reciprocityCount_le_inDegree D u)
    have hsp : D.inDegree u = D.arcCountBetween V₁ {u} + D.arcCountBetween V₂ {u} := by
      rw [← arcCountBetween_univ_singleton, ← outNeighborFinset_union_compl D v₀]
      exact arcCountBetween_union_left' D (disjoint_outNeighborFinset_compl D v₀) {u}
    have hv₀_not : v₀ ∉ ({u} : Finset V) := by
      rw [Finset.mem_singleton]
      exact fun heq ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr heq.symm)
    have hV₁u : D.arcCountBetween V₁ {u} ≤ t := by
      simpa using arcCountBetween_outNeighborFinset_le_mul_of_not_mem hD hfree hv₀_not
    omega
  let G := V₂s.filter fun u ↦ 2 ≤ D.arcCountBetween F {u}
  have hV₂s_le_G : #V₂s ≤ #G + t ^ 2 := by
    let G' := V₂s \ G
    have hG'_pt : ∀ u ∈ G', 1 ≤ D.arcCountBetween (V₂ \ F) {u} := by
      intro u hu; have huV₂s := (Finset.mem_sdiff.mp hu).1
      have hlt2 : ¬ 2 ≤ D.arcCountBetween F {u} := fun hge ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huV₂s, hge⟩)
      have hge2 := hinV₂_ge_two u (hV₂s_sub_Fv₀ huV₂s)
      have hsp := arcCountBetween_sdiff_add_left D hF_sub {u}
      omega
    have hG'_card : #G' ≤ t ^ 2 := by
      calc #G' = ∑ _u ∈ G', 1 := by simp
        _ ≤ ∑ u ∈ G', D.arcCountBetween (V₂ \ F) {u} := Finset.sum_le_sum hG'_pt
        _ = D.arcCountBetween (V₂ \ F) G' := (arcCountBetween_eq_sum_singleton_right _ _ _).symm
        _ ≤ D.arcCountBetween (V₂ \ F) V₂ :=
              D.arcCountBetween_mono_right _ (Finset.sdiff_subset.trans hV₂s_sub_V₂)
        _ ≤ #(V₂ \ F) * t := arcCountBetween_le_card_mul_of_forall_le D fun x hx ↦
              (arcCountBetween_le_alphaTwo D (Finset.sdiff_subset hx)).trans hα₂
        _ ≤ t * t := Nat.mul_le_mul_right t hV₂F_le
        _ = t ^ 2 := (sq t).symm
    have hpart := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun u ↦ 2 ≤ D.arcCountBetween F {u}) V₂s)
    change #G' + #G = #V₂s at hpart; omega
  let P : Finset (V × V × V) :=
    (V₂ ×ˢ (V₂ ×ˢ V₂s)).filter fun x ↦ x.1 ≠ x.2.2 ∧ D.Adj x.1 x.2.1 ∧ D.Adj x.2.1 x.2.2
  have hP_lo : 2 * #G ≤ #P := two_mul_card_le_twoStepTriples hF_sub hV₂s_sub_V₂ hinV₂_ge_two
  let P_bad := P.filter fun x ↦ x.1 ∈ V₂ \ F
  have hP_bad_hi : #P_bad ≤ t ^ 3 := card_badTwoStepTriples_le hV₂s_sub_V₂ hV₂F_le hα₂
  have hV₂_card : #V₂ = (n - t) / 2 := by rw [card_complFinset, hv₀, hΔ_eq]; omega
  have hP_pos : #P_bad < #P := by
    have hV₂_lo : t ^ 3 + 4 * t ^ 2 + 2 * t + 3 ≤ 2 * #V₂ := by omega
    have hG_lo : 2 * #V₂ ≤ 2 * #G + 4 * t ^ 2 + 2 * t + 2 := by
      have hV₂_le_V₂s' : #V₂ ≤ #V₂s + t ^ 2 + t + 1 := hV₂_le_V₂s
      omega
    omega
  have hP_good_pos : 0 < #(P \ P_bad) := by
    have hpart := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x : V × V × V ↦ x.1 ∈ V₂ \ F) P)
    change #(P \ P_bad) + #P_bad = #P at hpart; omega
  obtain ⟨⟨z, w, u⟩, hmem⟩ := Finset.card_pos.mp hP_good_pos
  have hmemP := (Finset.mem_sdiff.mp hmem).1
  have hnotBad := (Finset.mem_sdiff.mp hmem).2
  obtain ⟨hprod, hzu, hzw, hwu⟩ := Finset.mem_filter.mp hmemP
  have hzV₂ := (Finset.mem_product.mp hprod).1
  have hwV₂ := (Finset.mem_product.mp (Finset.mem_product.mp hprod).2).1
  have huV₂s := (Finset.mem_product.mp (Finset.mem_product.mp hprod).2).2
  have hzF : z ∈ F := by
    by_contra hz_notF
    exact hnotBad (Finset.mem_filter.mpr ⟨hmemP, Finset.mem_sdiff.mpr ⟨hzV₂, hz_notF⟩⟩)
  have hz_deg : D.outDegree z = Δ := (Finset.mem_filter.mp hzF).2
  let M := V₁s ∩ inNeighborFinset D u
  have hM_card : #M = t := by
    rw [← arcCountBetween_singleton_right_eq_card_inter D V₁s u]
    exact (Finset.mem_filter.mp huV₂s).2
  have hw_notM : w ∉ M := fun hwM ↦
    (Finset.mem_sdiff.mp hwV₂).2 (Finset.sdiff_subset (Finset.inter_subset_left hwM))
  have hsub_twoStep : ((insert w M : Finset V) : Set V) ⊆ D.commonTwoStepSet z u := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_insert] at hx; rw [mem_commonTwoStepSet_iff]
    rcases hx with rfl | hxM
    · exact ⟨hzw, hwu⟩
    · obtain ⟨hxV₁s, hxu⟩ := Finset.mem_inter.mp hxM
      have hx_lt : D.outDegree x + t < Δ := Nat.lt_of_not_le fun hle ↦
        (Finset.mem_sdiff.mp hxV₁s).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxV₁s).1, hle⟩)
      exact ⟨adj_of_outDegree_eq_maxTotalDegree_of_lt ht hth hD hfree hphi hdeg hz_deg hx_lt,
        mem_inNeighborFinset_iff.mp hxu⟩
  have hncard : t + 1 ≤ (D.commonTwoStepSet z u).ncard := by
    rw [← show #(insert w M) = t + 1 by rw [Finset.card_insert_of_notMem hw_notM, hM_card],
      ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub_twoStep (Set.toFinite _)
  exact ((isFree_multiTwoPath_iff hD).mp hfree z u hzu).not_ge hncard

/-- In any finite loopless `multiTwoPath (t + 1)`-free digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, `phiBound (Fintype.card V) t ≤ D.arcCount`, and
`D.maxInDegree ≤ D.maxOutDegree`, any vertex `v` of outdegree `maxTotalDegree D` that minimizes
`reciprocityCount D` among all vertices of outdegree `maxTotalDegree D` satisfies
`reciprocityCount D v ≤ t + 1`. -/
theorem reciprocityCount_le_of_isMin_of_phiBound_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V}
    (hmin : ∀ u : V, D.outDegree u = maxTotalDegree D →
      reciprocityCount D v ≤ reciprocityCount D u) : reciprocityCount D v ≤ t + 1 := by
  by_contra hgt
  have hge : t + 2 ≤ reciprocityCount D v := Nat.lt_iff_add_one_le.mp (not_le.mp hgt)
  exact not_forall_reciprocityCount_ge_add_two ht hth hD hfree hphi hdeg
    fun u hu ↦ hge.trans (hmin u hu)

/-- In any finite loopless `multiTwoPath (t + 1)`-free digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, `phiBound (Fintype.card V) t ≤ D.arcCount`, and
`D.maxInDegree ≤ D.maxOutDegree`, there exists a vertex `v` with `D.outDegree v = maxTotalDegree D`
and `reciprocityCount D v ≤ t + 1`. -/
theorem exists_reciprocityCount_le_of_phiBound_le {D : Digraph V}
    {t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    ∃ v : V, D.outDegree v = maxTotalDegree D ∧ reciprocityCount D v ≤ t + 1 := by
  have _ : Nonempty V := nonempty_of_mainThreshold hth
  obtain ⟨v, hv, hmin⟩ := exists_outDegree_eq_maxTotalDegree_and_reciprocityCount_le hdeg
  exact ⟨v, hv, reciprocityCount_le_of_isMin_of_phiBound_le ht hth hD hfree hphi hdeg hmin⟩

/-- Combined structural theorem for finite loopless `multiTwoPath (t + 1)`-free digraphs `D`
satisfying `2 ≤ t`, `mainThreshold (Fintype.card V) t`, `phiBound (Fintype.card V) t ≤ D.arcCount`,
and `D.maxInDegree ≤ D.maxOutDegree`:
1. every vertex `v` with `D.outDegree v = maxTotalDegree D` has `complementOutMax D v ≤ t`;
2. `maxTotalDegree D = (Fintype.card V + t + 1) / 2`;
3. some vertex `v` of outdegree `maxTotalDegree D` minimizes `reciprocityCount D` over
   `{u | D.outDegree u = maxTotalDegree D}` and satisfies `reciprocityCount D v ≤ t + 1`. -/
theorem crucial_of_phiBound_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hD : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hphi : phiBound (Fintype.card V) t ≤ D.arcCount)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    (∀ v : V, D.outDegree v = maxTotalDegree D → complementOutMax D v ≤ t) ∧
      maxTotalDegree D = (Fintype.card V + t + 1) / 2 ∧
      ∃ v : V, D.outDegree v = maxTotalDegree D ∧
        (∀ u : V, D.outDegree u = maxTotalDegree D →
          reciprocityCount D v ≤ reciprocityCount D u) ∧ reciprocityCount D v ≤ t + 1 := by
  have _ : Nonempty V := nonempty_of_mainThreshold hth
  obtain ⟨v, hv, hmin⟩ := exists_outDegree_eq_maxTotalDegree_and_reciprocityCount_le hdeg
  exact ⟨fun u hu ↦ complementOutMax_le_of_phiBound_le ht hth hD hfree hphi hdeg hu,
    maxTotalDegree_eq_of_phiBound_le ht hth hD hfree hphi hdeg,
    v, hv, hmin, reciprocityCount_le_of_isMin_of_phiBound_le ht hth hD hfree hphi hdeg hmin⟩

end MinReciprocity

end Papers.arxiv_2406_16101
