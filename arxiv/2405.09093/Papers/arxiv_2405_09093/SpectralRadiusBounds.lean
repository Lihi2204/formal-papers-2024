module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Irena M. Jovanović, Johnny
   Lim, "Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs", arXiv:2405.09093,
   https://arxiv.org/abs/2405.09093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.Hofmeister
public import Papers.arxiv_2405_09093.EigenvalueEnergyBounds

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius Upper, Lower, and Nordhaus-Gaddum-Type Bounds for Self-Loop Graphs

Cauchy–Schwarz upper bounds, Nordhaus–Gaddum-type inequalities, Zhou's row-sum quadratic-mean
matrix inequality and its irreducible equality characterization, and first-Zagreb / minimum-degree
lower bounds for the adjacency spectral radius of self-loop graphs under standard Lean axioms
from `arXiv:2405.09093` (*Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs*, by
Saieed Akbari, Irena M. Jovanović, and Johnny Lim).

## Main declarations

- **Cauchy–Schwarz spectral-radius upper bound & Nosal's corollary**:
  `selfLoopSpectralRadius_le_loopDensity_add_sqrt`,
  `selfLoopSpectralRadius_le_loopDensity_add_sqrt_of_card_edgeFinset_pos`,
  `adjSpectralRadius_le_nosal`.
- **Self-loop complement spectral radius, Nordhaus–Gaddum bounds & degree-spread comparison**:
  `loopedSpectralRadius_selfLoopCompl`, `nordhaus_gaddum_selfLoopSpectralRadius_lower`,
  `nordhaus_gaddum_selfLoopSpectralRadius_upper`, `nordhaus_gaddum_selfLoopSpectralRadius_bounds`,
  `Connected.nordhaus_gaddum_selfLoopSpectralRadius_bounds`,
  `nordhaus_gaddum_adjSpectralRadius_nosal`,
  `selfLoopSpectralRadius_add_compl_le_card_add_one_add_degSpread`,
  `add_one_add_lt_sqrt_two_mul_sub_one`, `card_add_one_add_degSpread_lt_sqrt_two`.
- **Zhou's row-sum quadratic-mean matrix bound & reducible counterexample**:
  `sqrt_sum_rowSum_sq_div_le_maxEigenvalue`, `sqrt_sum_rowSum_sq_div_le_realSpectralRadius`,
  `realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_of_regular_or_semiregular`,
  `IsIrreducible.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_iff`,
  `counterexample_thm4_8_reducible`.
- **First-Zagreb / minimum-degree lower bound, attainment & Shetty–Bhat comparison**:
  `sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius`,
  `Connected.sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius`,
  `selfLoopSpectralRadius_top_univ_eq_zagreb_bound`,
  `selfLoopSpectralRadius_eq_zagreb_bound_of_iso_top_univ`,
  `selfLoopSpectralRadius_bidegreed_eq_zagreb_bound`,
  `IsSemiRegularBipartiteWith.selfLoopSpectralRadius_eq_zagreb_bound`,
  `sqrt_firstZagreb_div_le_adjSpectralRadius`, `shetty_bhat_bound_le_zagreb_minDegree_bound`,
  `Connected.shetty_bhat_bound_le_zagreb_minDegree_bound`,
  `selfLoopSpectralRadius_bot_univ_eq_zagreb_bound`.
- **Intended-domain non-vacuity witnesses**:
  `pathGraph_four_endpoints_nordhaus_gaddum_and_zagreb_witness`,
  `completeBipartite_three_two_semiregular_zagreb_witness`.

## Source correspondence

Corresponds to `main5.5_accepted_ver_May2024.tex`, Section 4
(`\label{Sec4}`, lines 785–1059):
- Theorem 4.1: `selfLoopSpectralRadius_le_loopDensity_add_sqrt`,
  `selfLoopSpectralRadius_le_loopDensity_add_sqrt_of_card_edgeFinset_pos`.
- Corollary 4.2: `adjSpectralRadius_le_nosal`.
- Definition 4.3 & Theorem 4.4:
  `loopedSpectralRadius_selfLoopCompl`, `nordhaus_gaddum_selfLoopSpectralRadius_lower`,
  `nordhaus_gaddum_selfLoopSpectralRadius_upper`, `nordhaus_gaddum_selfLoopSpectralRadius_bounds`,
  `Connected.nordhaus_gaddum_selfLoopSpectralRadius_bounds`.
- Remark 4.5:
  `nordhaus_gaddum_adjSpectralRadius_nosal`.
- Theorem 4.6:
  `selfLoopSpectralRadius_add_compl_le_card_add_one_add_degSpread`.
- Remark 4.7: `add_one_add_lt_sqrt_two_mul_sub_one`, `card_add_one_add_degSpread_lt_sqrt_two`.
- Theorem 4.8: `sqrt_sum_rowSum_sq_div_le_maxEigenvalue`,
  `sqrt_sum_rowSum_sq_div_le_realSpectralRadius`,
  `realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_of_regular_or_semiregular`,
  `IsIrreducible.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_iff`,
  `counterexample_thm4_8_reducible`.
- Theorem 4.9:
  `sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius`,
  `Connected.sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius`,
  `selfLoopSpectralRadius_top_univ_eq_zagreb_bound`,
  `selfLoopSpectralRadius_eq_zagreb_bound_of_iso_top_univ`,
  `selfLoopSpectralRadius_bidegreed_eq_zagreb_bound`,
  `IsSemiRegularBipartiteWith.selfLoopSpectralRadius_eq_zagreb_bound`.
- Remark 4.10: `sqrt_firstZagreb_div_le_adjSpectralRadius`,
  `shetty_bhat_bound_le_zagreb_minDegree_bound`,
  `Connected.shetty_bhat_bound_le_zagreb_minDegree_bound`.
- Remark 4.11: `selfLoopSpectralRadius_bot_univ_eq_zagreb_bound`.

## Formalization Notes

- **Theorem 4.8 (`\label{Zhou}`, lines 948–951 of `main5.5_accepted_ver_May2024.tex`,
  `arXiv:2405.09093v1`)**: When quoting Theorem 3.2 of B. Zhou (*On the spectral radius of
  nonnegative matrices*, Australas. J. Combin. **22** (2000), 301–306), the statement omits the
  hypothesis that the $n \times n$ nonnegative symmetric matrix $A$ is irreducible. Both the lower
  bound $\lambda_1(A) \ge \sqrt{\sum_{i=1}^n r_i^2 / n}$
  (`sqrt_sum_rowSum_sq_div_le_realSpectralRadius`) and the sufficiency of regularity or
  semiregularity (`realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_of_regular_or_semiregular`) hold
  for all nonnegative symmetric matrices, and the equivalence holds whenever `A.IsIrreducible`
  (`IsIrreducible.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_iff`). For reducible nonnegative
  symmetric matrices with strictly positive row sums, equality can hold even when `A` is neither
  regular nor semiregular, as demonstrated by the $7 \times 7$ self-loop adjacency matrix of
  $(K_{1, 4} \sqcup K_2)_{\{5, 6\}}$ (`counterexample_thm4_8_reducible`), which has row sums
  $(4, 1, 1, 1, 1, 2, 2) > 0$, spectral radius $2 = \sqrt{28 / 7}$, non-constant row sums, and
  nonzero trace $\mathrm{tr}(A) = 2 \ne 0$.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2405_09093

/-! ### 1. Cauchy–Schwarz Spectral-Radius Upper Bound and Nosal's Inequality -/

section CauchySchwarzUpperBound

private lemma sq_selfLoopSpectralRadius_sub_loopDensity_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (hn : 2 ≤ Fintype.card V) :
    (selfLoopSpectralRadius G S - (S.ncard : ℝ) / (Fintype.card V : ℝ)) ^ 2 ≤
      (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
        2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let T : Finset (Fin (Fintype.card V)) := ({i₀} : Finset (Fin (Fintype.card V)))ᶜ
  let eig : Fin (Fintype.card V) → ℝ := (G.withLoops S).adjEigenvalues
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set σ : ℝ := (S.ncard : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hT_card : (T.card : ℝ) = n - 1 := by
    have hcard : T.card = Fintype.card V - 1 := by simp [T, Finset.card_compl, Fintype.card_fin]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum1 : eig i₀ + ∑ i ∈ T, eig i = σ := by
    have h := Finset.sum_add_sum_compl ({i₀} : Finset _) eig
    rwa [Finset.sum_singleton, sum_adjEigenvalues_withLoops G S] at h
  have hsum2 : eig i₀ ^ 2 + ∑ i ∈ T, eig i ^ 2 = 2 * m + σ := by
    have h := Finset.sum_add_sum_compl ({i₀} : Finset _) (fun i ↦ eig i ^ 2)
    rwa [Finset.sum_singleton, sum_sq_adjEigenvalues_withLoops G S] at h
  have hquad : (σ - eig i₀) ^ 2 ≤ (n - 1) * (2 * m + σ - eig i₀ ^ 2) := by
    have hcs : (∑ i ∈ T, eig i) ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, eig i ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [show ∑ i ∈ T, eig i = σ - eig i₀ by linarith,
      show ∑ i ∈ T, eig i ^ 2 = 2 * m + σ - eig i₀ ^ 2 by linarith, hT_card] at hcs
    exact hcs
  have hmul : (n * eig i₀ - σ) ^ 2 ≤ σ * (n - 1) * (n - σ) + 2 * m * (n - 1) * n := by
    have hstep : (σ - eig i₀) ^ 2 + (n - 1) * eig i₀ ^ 2 ≤ (n - 1) * (2 * m + σ) := by linarith
    have hstep_n := mul_le_mul_of_nonneg_left hstep hn_pos.le
    linarith [show (n * eig i₀ - σ) ^ 2 =
        n * ((σ - eig i₀) ^ 2 + (n - 1) * eig i₀ ^ 2) - (n - 1) * σ ^ 2 by ring,
      show n * ((n - 1) * (2 * m + σ)) - (n - 1) * σ ^ 2 =
        σ * (n - 1) * (n - σ) + 2 * m * (n - 1) * n by ring]
  rw [selfLoopSpectralRadius_eq_adjEigenvalues_zero G S]
  change (eig i₀ - σ / n) ^ 2 ≤ σ * (n - 1) * (n - σ) / n ^ 2 + 2 * m * (n - 1) / n
  rw [show (eig i₀ - σ / n) ^ 2 = (n * eig i₀ - σ) ^ 2 / n ^ 2 by field_simp [hn_ne],
    show σ * (n - 1) * (n - σ) / n ^ 2 + 2 * m * (n - 1) / n =
      (σ * (n - 1) * (n - σ) + 2 * m * (n - 1) * n) / n ^ 2 by field_simp [hn_ne]]
  exact div_le_div_of_nonneg_right hmul (sq_nonneg n)

private lemma ncard_le_fintype_card {V : Type*} [Fintype V] (S : Set V) :
    S.ncard ≤ Fintype.card V :=
  (Set.ncard_le_ncard (Set.subset_univ S)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Cauchy–Schwarz upper bound for the spectral radius of a self-loop graph `G.withLoops S` of
order `n ≥ 2`, size `m = G.edgeFinset.card`, and `σ = S.ncard` loops:
`ρ(G_S) ≤ σ / n + √(σ (n - 1) (n - σ) / n^2 + 2 m (n - 1) / n)`. -/
theorem selfLoopSpectralRadius_le_loopDensity_add_sqrt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (hn : 2 ≤ Fintype.card V) :
    selfLoopSpectralRadius G S ≤
      (S.ncard : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt ((S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
          ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
          2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) := by
  have hsq := sq_selfLoopSpectralRadius_sub_loopDensity_le G S hn
  have hsub := (le_abs_self _).trans
    ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))
  linarith

/-- Positive-size Cauchy–Schwarz upper bound for the spectral radius of `G.withLoops S` when
`2 ≤ Fintype.card V` and `1 ≤ G.edgeFinset.card`, where the quadratic discriminant is strictly
positive. -/
theorem selfLoopSpectralRadius_le_loopDensity_add_sqrt_of_card_edgeFinset_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ G.edgeFinset.card) :
    selfLoopSpectralRadius G S ≤
      (S.ncard : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt ((S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
          ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
          2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) := by
  have hsq := sq_selfLoopSpectralRadius_sub_loopDensity_le G S hn
  have hn_ge : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hm_ge : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.one_le_cast.mpr hm
  have hσ_le : (S.ncard : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (ncard_le_fintype_card S)
  have hterm1 : 0 ≤ (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
      ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith))
      (sq_nonneg _)
  have hterm2 : 0 < 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) /
      (Fintype.card V : ℝ) := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hD_pos : 0 < (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
      ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
      2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
    linarith
  have hle := (abs_le_of_sq_le_sq' (hsq.trans_eq (Real.sq_sqrt hD_pos.le).symm)
    (Real.sqrt_pos.mpr hD_pos).le).2
  linarith

/-- **Nosal's inequality** (1970): for any finite simple graph `G` of order `n ≥ 2` and size `m`,
`ρ(G) ≤ √(2 m (n - 1) / n)`. -/
theorem adjSpectralRadius_le_nosal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.adjSpectralRadius ≤
      Real.sqrt (2 * (G.edgeFinset.card : ℝ) *
        ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) := by
  simpa [selfLoopSpectralRadius_empty] using selfLoopSpectralRadius_le_loopDensity_add_sqrt G ∅ hn

end CauchySchwarzUpperBound

/-! ### 2. Nordhaus–Gaddum Spectral-Radius Bounds and Degree-Spread Comparison -/

section NordhausGaddumBounds

/-- The spectral radius of the self-loop complement `selfLoopCompl G S` equals
`selfLoopSpectralRadius Gᶜ S`. -/
theorem loopedSpectralRadius_selfLoopCompl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set V) :
    loopedSpectralRadius (selfLoopCompl G S) = selfLoopSpectralRadius Gᶜ S := by
  rw [selfLoopCompl_eq, selfLoopSpectralRadius_def]

private lemma two_mul_add_card_edgeFinset_compl {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    2 * ((G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have hdeg : ∀ v : V, (G.degree v : ℝ) + (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 :=
    fun v ↦ by
      rw [G.degree_compl, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)),
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
  have h1 : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h2 : (∑ v : V, (Gᶜ.degree v : ℝ)) = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
    exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, ((G.degree v : ℝ) + (Gᶜ.degree v : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, h1, h2] at hsum
  linarith

private lemma add_sqrt_le_sqrt_two_mul_sqrt_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x + Real.sqrt y ≤ Real.sqrt 2 * Real.sqrt (x + y) := by
  have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (x + y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (add_nonneg hx hy)]
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

private lemma combine_compl_upper_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (S : Set V)
    (hn : 2 ≤ Fintype.card V)
    (h1 : selfLoopSpectralRadius G S ≤
      (S.ncard : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt ((S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
          ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
          2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)))
    (h2 : selfLoopSpectralRadius Gᶜ S ≤
      (S.ncard : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt ((S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
          ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
          2 * (Gᶜ.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ))) :
    selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
      2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt 2 *
          Real.sqrt (2 * (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
            ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
            ((Fintype.card V : ℝ) - 1) ^ 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hm := two_mul_add_card_edgeFinset_compl G
  set n : ℝ := (Fintype.card V : ℝ)
  set σ : ℝ := (S.ncard : ℝ)
  have hn_ge : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_ne : n ≠ 0 := by linarith
  have hσ_le : σ ≤ n := Nat.cast_le.mpr (ncard_le_fintype_card S)
  let x : ℝ := σ * (n - 1) * (n - σ) / n ^ 2 + 2 * (G.edgeFinset.card : ℝ) * (n - 1) / n
  let y : ℝ := σ * (n - 1) * (n - σ) / n ^ 2 + 2 * (Gᶜ.edgeFinset.card : ℝ) * (n - 1) / n
  have hx : 0 ≤ x := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith))
      (sq_nonneg n))
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hy : 0 ≤ y := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith))
      (sq_nonneg n))
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hxy : x + y = 2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2 := by
    dsimp only [x, y]
    have hedg : 2 * (G.edgeFinset.card : ℝ) * (n - 1) / n +
        2 * (Gᶜ.edgeFinset.card : ℝ) * (n - 1) / n = (n - 1) ^ 2 := by
      rw [← add_div, show 2 * (G.edgeFinset.card : ℝ) * (n - 1) +
          2 * (Gᶜ.edgeFinset.card : ℝ) * (n - 1) =
          2 * ((G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ)) * (n - 1) by ring, hm]
      field_simp [hn_ne]
    linarith [show σ * (n - 1) * (n - σ) / n ^ 2 + σ * (n - 1) * (n - σ) / n ^ 2 =
      2 * σ * (n - 1) * (n - σ) / n ^ 2 by ring]
  have hsqrt := add_sqrt_le_sqrt_two_mul_sqrt_add hx hy
  rw [loopedSpectralRadius_selfLoopCompl, ← hxy]
  change selfLoopSpectralRadius G S + selfLoopSpectralRadius Gᶜ S ≤
    2 * σ / n + Real.sqrt 2 * Real.sqrt (x + y)
  have h1' : selfLoopSpectralRadius G S ≤ σ / n + Real.sqrt x := h1
  have h2' : selfLoopSpectralRadius Gᶜ S ≤ σ / n + Real.sqrt y := h2
  linarith [show σ / n + σ / n = 2 * σ / n by ring]

private lemma one_le_card_edgeFinset_of_connected {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ H.edgeFinset.card := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hH u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ b _ hab _ => exact Finset.one_le_card.mpr ⟨s(u, b), H.mem_edgeFinset.mpr hab⟩

/-- Nordhaus–Gaddum lower bound for the spectral radius of a self-loop graph `G.withLoops S` and
its complement `selfLoopCompl G S` on `n ≥ 2` vertices:
`n - 1 + 2 |S| / n ≤ ρ(G_S) + ρ(Gᶜ_S)`. -/
theorem nordhaus_gaddum_selfLoopSpectralRadius_lower {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 + 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
      selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG := avgDegree_add_loopDensity_le_selfLoopSpectralRadius G S
  have hGc := avgDegree_add_loopDensity_le_selfLoopSpectralRadius Gᶜ S
  rw [loopedSpectralRadius_selfLoopCompl]
  have hsum : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
      2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [← add_div, ← mul_add, two_mul_add_card_edgeFinset_compl G, mul_div_cancel_left₀ _ hn_ne]
  linarith [show (S.ncard : ℝ) / (Fintype.card V : ℝ) +
    (S.ncard : ℝ) / (Fintype.card V : ℝ) = 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) by ring]

/-- Nordhaus–Gaddum upper bound for the spectral radius of a self-loop graph `G.withLoops S` and
its complement `selfLoopCompl G S` on `n ≥ 2` vertices:
`ρ(G_S) + ρ(Gᶜ_S) ≤ 2 |S| / n + √2 * √(2 |S| (n - 1) (n - |S|) / n^2 + (n - 1)^2)`. -/
theorem nordhaus_gaddum_selfLoopSpectralRadius_upper {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
      2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt 2 *
          Real.sqrt (2 * (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
            ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
            ((Fintype.card V : ℝ) - 1) ^ 2) := by
  classical
  exact combine_compl_upper_bounds G S hn
    (selfLoopSpectralRadius_le_loopDensity_add_sqrt G S hn)
    (selfLoopSpectralRadius_le_loopDensity_add_sqrt Gᶜ S hn)

/-- Two-sided Nordhaus–Gaddum bounds for `selfLoopSpectralRadius G S` and
`loopedSpectralRadius (selfLoopCompl G S)` on any finite simple graph of order `n ≥ 2`. -/
theorem nordhaus_gaddum_selfLoopSpectralRadius_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 + 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
        selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ∧
      selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
        2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) +
          Real.sqrt 2 *
            Real.sqrt (2 * (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
              ((Fintype.card V : ℝ) - 1) ^ 2) :=
  ⟨nordhaus_gaddum_selfLoopSpectralRadius_lower G S hn,
    nordhaus_gaddum_selfLoopSpectralRadius_upper G S hn⟩

/-- Connected-graph Nordhaus–Gaddum bounds for `selfLoopSpectralRadius G S` and
`loopedSpectralRadius (selfLoopCompl G S)` when both `G` and `Gᶜ` are connected,
`2 ≤ Fintype.card V`, and `1 ≤ G.edgeFinset.card`. -/
theorem Connected.nordhaus_gaddum_selfLoopSpectralRadius_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected)
    (S : Set V) (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ G.edgeFinset.card) :
    (Fintype.card V : ℝ) - 1 + 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
        selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ∧
      selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
        2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) +
          Real.sqrt 2 *
            Real.sqrt (2 * (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
              ((Fintype.card V : ℝ) - 1) ^ 2) := by
  classical
  let _ : Nonempty V := hG.nonempty
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, combine_compl_upper_bounds G S hn
    (selfLoopSpectralRadius_le_loopDensity_add_sqrt_of_card_edgeFinset_pos G S hn hm)
    (selfLoopSpectralRadius_le_loopDensity_add_sqrt_of_card_edgeFinset_pos Gᶜ S hn
      (one_le_card_edgeFinset_of_connected hGc hn))⟩
  have hlow1 := Connected.avgDegree_add_loopDensity_le_selfLoopSpectralRadius hG S
  have hlow2 := Connected.avgDegree_add_loopDensity_le_selfLoopSpectralRadius hGc S
  rw [loopedSpectralRadius_selfLoopCompl]
  have havg : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
      2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [← add_div, ← mul_add, two_mul_add_card_edgeFinset_compl G, mul_div_cancel_left₀ _ hn_ne]
  linarith [show (S.ncard : ℝ) / (Fintype.card V : ℝ) +
    (S.ncard : ℝ) / (Fintype.card V : ℝ) = 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) by ring]

/-- **Nosal's classical Nordhaus–Gaddum bound** (1970) recovered at `S = ∅` on any nonempty finite
vertex type: `n - 1 ≤ ρ(G) + ρ(Gᶜ) ≤ √2 (n - 1)`. -/
theorem nordhaus_gaddum_adjSpectralRadius_nosal {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (Fintype.card V : ℝ) - 1 ≤ G.adjSpectralRadius + Gᶜ.adjSpectralRadius ∧
      G.adjSpectralRadius + Gᶜ.adjSpectralRadius ≤
        Real.sqrt 2 * ((Fintype.card V : ℝ) - 1) := by
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨hlow, hup⟩ := nordhaus_gaddum_selfLoopSpectralRadius_bounds G ∅ hn
    rw [loopedSpectralRadius_selfLoopCompl, selfLoopSpectralRadius_empty,
      selfLoopSpectralRadius_empty, Set.ncard_empty, Nat.cast_zero] at hlow hup
    have hn1_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      linarith [Nat.one_le_cast (α := ℝ).mpr (Fintype.card_pos (α := V))]
    refine ⟨by linarith [show 2 * (0 : ℝ) / (Fintype.card V : ℝ) = 0 by ring], ?_⟩
    have hrad : Real.sqrt (2 * (0 : ℝ) * ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) - 0) / (Fintype.card V : ℝ) ^ 2 +
        ((Fintype.card V : ℝ) - 1) ^ 2) = (Fintype.card V : ℝ) - 1 := by
      rw [show 2 * (0 : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 0) /
          (Fintype.card V : ℝ) ^ 2 + ((Fintype.card V : ℝ) - 1) ^ 2 =
          ((Fintype.card V : ℝ) - 1) ^ 2 by ring, Real.sqrt_sq hn1_nn]
    rw [hrad] at hup
    linarith [show 2 * (0 : ℝ) / (Fintype.card V : ℝ) = 0 by ring]
  · have h1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have hmatG : G.adjMatrix ℝ = 0 := Matrix.ext fun u v ↦ by
      simp [SimpleGraph.adjMatrix_apply,
        show ¬ G.Adj u v from fun h ↦ G.ne_of_adj h (Subsingleton.elim u v)]
    have hmatGc : Gᶜ.adjMatrix ℝ = 0 := Matrix.ext fun u v ↦ by
      simp [SimpleGraph.adjMatrix_apply,
        show ¬ Gᶜ.Adj u v from fun h ↦ Gᶜ.ne_of_adj h (Subsingleton.elim u v)]
    rw [h1, Nat.cast_one, sub_self, SimpleGraph.adjSpectralRadius_def, hmatG,
      SimpleGraph.adjSpectralRadius_def, hmatGc, Matrix.realSpectralRadius_zero, mul_zero,
      add_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Nordhaus–Gaddum upper bound in terms of the degree spread `Δ(G) - δ(G)`:
`ρ(G_S) + ρ(Gᶜ_S) ≤ |V| + 1 + (Δ(G) - δ(G))`. -/
theorem selfLoopSpectralRadius_add_compl_le_card_add_one_add_degSpread {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
      (Fintype.card V : ℝ) + 1 + ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) := by
  classical
  rw [loopedSpectralRadius_selfLoopCompl]
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · have h1 := selfLoopSpectralRadius_le_maxDegree_add_one G S
    have h2 := selfLoopSpectralRadius_le_maxDegree_add_one Gᶜ S
    obtain ⟨v, hv⟩ := Gᶜ.exists_maximal_degree_vertex
    have hdeg_compl : (Gᶜ.maxDegree : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree v : ℝ) := by
      rw [hv, G.degree_compl, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)),
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hmin : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) :=
      Nat.cast_le.mpr (G.minDegree_le_degree v)
    linarith

/-- Whenever `0 ≤ κ` and `4 κ + 9 < n`, the degree-spread bound `n + 1 + κ` strictly improves upon
Nosal's `√2 (n - 1)` upper bound: `n + 1 + κ < √2 (n - 1)`. -/
theorem add_one_add_lt_sqrt_two_mul_sub_one {n κ : ℝ} (hκ : 0 ≤ κ) (hn : 4 * κ + 9 < n) :
    n + 1 + κ < Real.sqrt 2 * (n - 1) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : 1 < Real.sqrt 2 := by nlinarith
  have hlt3 : Real.sqrt 2 < 3 := by nlinarith
  have hstep1 : (Real.sqrt 2 + 1) * (κ + 2) < n - 1 := by nlinarith
  have hmul := mul_lt_mul_of_pos_left hstep1 (show 0 < Real.sqrt 2 - 1 by linarith)
  have hid : (Real.sqrt 2 - 1) * ((Real.sqrt 2 + 1) * (κ + 2)) = κ + 2 := by
    linear_combination (κ + 2) * hsq
  linarith

/-- Graph specialization of the degree-spread comparison: when
`4 * (Δ(G) - δ(G)) + 9 < |V|`, `|V| + 1 + (Δ(G) - δ(G)) < √2 (|V| - 1)`. -/
theorem card_add_one_add_degSpread_lt_sqrt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) + 9 < (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) + 1 + ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) <
      Real.sqrt 2 * ((Fintype.card V : ℝ) - 1) := by
  have hκ : 0 ≤ (G.maxDegree : ℝ) - (G.minDegree : ℝ) := by
    rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
    · simp
    · exact sub_nonneg.mpr (Nat.cast_le.mpr
        ((G.minDegree_le_degree v₀).trans (G.degree_le_maxDegree v₀)))
  exact add_one_add_lt_sqrt_two_mul_sub_one hκ hn

end NordhausGaddumBounds

/-! ### 3. Zhou's Row-Sum Quadratic-Mean Matrix Bound and Reducible Counterexample -/

section ZhouMatrixBound

private lemma dotProduct_mulVec_self_le_maxEigenvalue_sq {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ hSymm.maxEigenvalue ^ 2 * (x ⬝ᵥ x) := by
  have hA2 : (A * A).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hSymm.eq]
  have hsym_sq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((A * A) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, hSymm.dotProduct_mulVec_comm]
  refine hsym_sq.trans_le ((hA2.dotProduct_mulVec_le_maxEigenvalue_mul x).trans
    (mul_le_mul_of_nonneg_right ?_
      (by simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))))
  obtain ⟨v, hv1, heig2⟩ := hA2.exists_unit_eigenvector_maxEigenvalue
  have hv_eq : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = hA2.maxEigenvalue := by
    rw [← Matrix.mulVec_mulVec] at heig2
    rw [dotProduct_comm, hSymm.dotProduct_mulVec_comm, heig2, dotProduct_smul, smul_eq_mul, hv1,
      mul_one]
  by_cases hw : A *ᵥ v = 0
  · rw [← hv_eq, hw, dotProduct_zero]; exact sq_nonneg _
  · have hww_pos : 0 < (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := A *ᵥ v)).mpr hw
    let s : ℝ := Real.sqrt ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hww_pos
    have hs_sq : s ^ 2 = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := Real.sq_sqrt hww_pos.le
    let w : n → ℝ := fun i ↦ |v i|
    have hw_unit : w ⬝ᵥ w = 1 := by simpa only [w, dotProduct, abs_mul_abs_self] using hv1
    have hAAv : A *ᵥ (A *ᵥ v) = s ^ 2 • v := by
      rw [hs_sq, hv_eq]; simpa only [Matrix.mulVec_mulVec] using heig2
    let u : n → ℝ := s • v + A *ᵥ v
    have hs_le : s ≤ hSymm.maxEigenvalue := by
      by_cases hu0 : u = 0
      · have hAv_neg : ∀ i, (A *ᵥ v) i = -s * v i := fun i ↦ by
          have hi : s * v i + (A *ᵥ v) i = 0 := by simpa [u] using congrFun hu0 i
          linarith
        have hpt : ∀ i, s * w i ≤ (A *ᵥ w) i := fun i ↦ by
          calc s * w i = |-s * v i| := by rw [abs_mul, abs_neg, abs_of_pos hs_pos]
            _ = |∑ j : n, A i j * v j| := by rw [← hAv_neg i, Matrix.mulVec, dotProduct]
            _ ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : n, A i j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hnn i j)]
            _ = (A *ᵥ w) i := rfl
        have hray : s * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := mul_le_mul_of_nonneg_left (hpt i) (abs_nonneg (v i))
          simpa only [w, ← mul_assoc, mul_comm s] using hi
        have hmax := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul w
        rw [hw_unit, mul_one] at hray hmax
        exact hray.trans hmax
      · have hu_eig : A *ᵥ u = s • u := by
          simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, hAAv, smul_add, smul_smul, ← sq,
            add_comm]
        exact (hSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hu0 hu_eig).2
    rw [← hv_eq, ← hs_sq]
    exact pow_le_pow_left₀ hs_pos.le hs_le 2

private lemma dotProduct_mulVec_self_eq_realSpectralRadius_sq_iff {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = A.realSpectralRadius ^ 2 * (x ⬝ᵥ x) ↔
      A *ᵥ (A *ᵥ x) = A.realSpectralRadius ^ 2 • x := by
  have hsym_sq : ∀ u v : n → ℝ, (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ (A *ᵥ (A *ᵥ v)) := fun u v ↦ by
    rw [dotProduct_comm, hSymm.dotProduct_mulVec_comm]
  refine ⟨fun heq ↦ ?_, fun hAAx ↦ ?_⟩
  · rcases isEmpty_or_nonempty n with _ | _
    · ext i; exact isEmptyElim i
    by_cases hx0 : x = 0
    · simp [hx0]
    have hA2 : (A * A).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hSymm.eq]
    have hx_pos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx0
    have hρ_max := hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn
    have hmax_le : hA2.maxEigenvalue ≤ A.realSpectralRadius ^ 2 :=
      hA2.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        rw [← Matrix.mulVec_mulVec, ← hsym_sq c c, hρ_max]
        exact dotProduct_mulVec_self_le_maxEigenvalue_sq hSymm hnn c
    have hx_ray : x ⬝ᵥ ((A * A) *ᵥ x) = A.realSpectralRadius ^ 2 * (x ⬝ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, ← hsym_sq x x]; exact heq
    have hmax_eq : hA2.maxEigenvalue = A.realSpectralRadius ^ 2 :=
      le_antisymm hmax_le (le_of_mul_le_mul_right
        (hx_ray.symm.trans_le (hA2.dotProduct_mulVec_le_maxEigenvalue_mul x)) hx_pos)
    have heig := hA2.mulVec_eq_maxEigenvalue_smul_of_dotProduct (hmax_eq.symm ▸ hx_ray)
    rwa [← Matrix.mulVec_mulVec, hmax_eq] at heig
  · rw [hsym_sq x x, hAAx, dotProduct_smul, smul_eq_mul]

/-- **Zhou's row-sum quadratic-mean lower bound** (2000) for the largest eigenvalue of a
nonnegative real symmetric matrix on a nonempty finite index type:
`√((∑ i, (∑ j, A i j)^2) / |n|) ≤ λ_max(A)`. -/
theorem sqrt_sum_rowSum_sq_div_le_maxEigenvalue {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    Real.sqrt ((∑ i : n, (∑ j : n, A i j) ^ 2) / (Fintype.card n : ℝ)) ≤
      hSymm.maxEigenvalue := by
  let ones : n → ℝ := fun _ ↦ 1
  have hmul : A *ᵥ ones = fun i ↦ ∑ j : n, A i j := by ext i; simp [ones, Matrix.mulVec, dotProduct]
  have hdot := dotProduct_mulVec_self_le_maxEigenvalue_sq hSymm hnn ones
  rw [hmul, show (fun i ↦ ∑ j : n, A i j) ⬝ᵥ (fun i ↦ ∑ j : n, A i j) =
      ∑ i : n, (∑ j : n, A i j) ^ 2 by simp [dotProduct, sq],
    show ones ⬝ᵥ ones = (Fintype.card n : ℝ) by simp [ones, dotProduct]] at hdot
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmax_nn : 0 ≤ hSymm.maxEigenvalue := by
    rw [← hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn]
    exact A.realSpectralRadius_nonneg
  exact (Real.sqrt_le_sqrt ((div_le_iff₀ hn_pos).mpr hdot)).trans_eq (Real.sqrt_sq hmax_nn)

/-- **Zhou's row-sum quadratic-mean lower bound** (2000) for the real spectral radius of any
finite nonnegative real symmetric matrix `A`:
`√((∑ i, (∑ j, A i j)^2) / |n|) ≤ A.realSpectralRadius`. -/
theorem sqrt_sum_rowSum_sq_div_le_realSpectralRadius {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    Real.sqrt ((∑ i : n, (∑ j : n, A i j) ^ 2) / (Fintype.card n : ℝ)) ≤
      A.realSpectralRadius := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · rw [hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn]
    exact sqrt_sum_rowSum_sq_div_le_maxEigenvalue hSymm hnn

/-- Every regular or semiregular finite nonnegative real symmetric matrix `A` (without any
irreducibility assumption) attains equality in Zhou's quadratic-mean bound:
`A.realSpectralRadius = √((∑ i, (∑ j, A i j)^2) / |n|)`. -/
theorem realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_of_regular_or_semiregular
    {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j)
    (h : IsRegularMatrix A ∨ IsSemiregularMatrix A) :
    A.realSpectralRadius =
      Real.sqrt ((∑ i : n, (∑ j : n, A i j) ^ 2) / (Fintype.card n : ℝ)) := by
  rcases isEmpty_or_nonempty n with _ | hne
  · simp
  have : Nonempty n := hne
  have hn_ne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases h with ⟨⟨r, hr⟩, _⟩ | hsemi
  · obtain ⟨i₀⟩ := hne
    have hr_nn : 0 ≤ r := hr i₀ ▸ Finset.sum_nonneg fun j _ ↦ hnn i₀ j
    have heig : A *ᵥ (fun _ ↦ (1 : ℝ)) = r • (fun _ ↦ (1 : ℝ)) := by
      ext i; simp [Matrix.mulVec, dotProduct, hr i]
    have hρ : A.realSpectralRadius = r :=
      Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig
    have hsum : (∑ i : n, (∑ j : n, A i j) ^ 2) = (Fintype.card n : ℝ) * r ^ 2 := by
      simp [hr, Finset.sum_const, nsmul_eq_mul]
    rw [hρ, hsum, mul_div_cancel_left₀ _ hn_ne, Real.sqrt_sq hr_nn]
  · classical
    obtain ⟨U, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hUU, hUcUc, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ :=
      isRowSemiregularMatrix_iff_exists_set.mp hsemi.1
    let sU : Finset n := Finset.univ.filter (· ∈ U)
    let sUc : Finset n := Finset.univ.filter (· ∈ Uᶜ)
    have hsdisj : Disjoint sU sUc := Finset.disjoint_left.mpr fun i hiU hiUc ↦
      (Finset.mem_filter.mp hiUc).2 (Finset.mem_filter.mp hiU).2
    have hsunion : sU ∪ sUc = Finset.univ := Finset.ext fun i ↦ by simp [sU, sUc, em (i ∈ U)]
    have hcard_sum : (sU.card : ℝ) + (sUc.card : ℝ) = (Fintype.card n : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hsdisj).symm.trans
        (by rw [hsunion, Finset.card_univ])
    have hsU_pos : (0 : ℝ) < (sU.card : ℝ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩)
    have hsUc_pos : (0 : ℝ) < (sUc.card : ℝ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩)
    have hr₁_nn : 0 ≤ r₁ := hr₁ u₀ hu₀ ▸ Finset.sum_nonneg fun j _ ↦ hnn u₀ j
    have hr₂_nn : 0 ≤ r₂ := hr₂ v₀ hv₀ ▸ Finset.sum_nonneg fun j _ ↦ hnn v₀ j
    have hrow_U : ∀ i ∈ U, ∑ j ∈ sUc, A i j = r₁ := fun i hi ↦ by
      have htot := hr₁ i hi
      rw [← hsunion, Finset.sum_union hsdisj,
        Finset.sum_eq_zero fun j hj ↦ hUU i hi j (Finset.mem_filter.mp hj).2, zero_add] at htot
      exact htot
    have hrow_Uc : ∀ i ∈ Uᶜ, ∑ j ∈ sU, A i j = r₂ := fun i hi ↦ by
      have htot := hr₂ i hi
      rw [← hsunion, Finset.sum_union hsdisj,
        Finset.sum_eq_zero fun j hj ↦ hUcUc i hi j (Finset.mem_filter.mp hj).2, add_zero] at htot
      exact htot
    have hbal : (sU.card : ℝ) * r₁ = (sUc.card : ℝ) * r₂ := by
      have h1 : (sU.card : ℝ) * r₁ = ∑ i ∈ sU, ∑ j ∈ sUc, A i j := by
        rw [Finset.sum_congr rfl fun i hi ↦ hrow_U i (Finset.mem_filter.mp hi).2,
          Finset.sum_const, nsmul_eq_mul]
      have h2 : (sUc.card : ℝ) * r₂ = ∑ j ∈ sUc, ∑ i ∈ sU, A i j := by
        have hcongr : (∑ j ∈ sUc, ∑ i ∈ sU, A i j) = ∑ _j ∈ sUc, r₂ :=
          Finset.sum_congr rfl fun j hj ↦
            (Finset.sum_congr rfl fun i _ ↦ hSymm.apply j i).trans
              (hrow_Uc j (Finset.mem_filter.mp hj).2)
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2, Finset.sum_comm]
    have hsum_sq : (∑ i : n, (∑ j : n, A i j) ^ 2) = (Fintype.card n : ℝ) * (r₁ * r₂) := by
      have hsqU : ∑ i ∈ sU, (∑ j : n, A i j) ^ 2 = (sU.card : ℝ) * r₁ ^ 2 := by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [hr₁ i (Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]
      have hsqUc : ∑ i ∈ sUc, (∑ j : n, A i j) ^ 2 = (sUc.card : ℝ) * r₂ ^ 2 := by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [hr₂ i (Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]
      have hsplit : (∑ i : n, (∑ j : n, A i j) ^ 2) =
          (∑ i ∈ sU, (∑ j : n, A i j) ^ 2) + (∑ i ∈ sUc, (∑ j : n, A i j) ^ 2) := by
        rw [← Finset.sum_union hsdisj, hsunion]
      rw [hsplit, hsqU, hsqUc, ← hcard_sum]
      nlinarith [hbal]
    rw [hsum_sq, mul_div_cancel_left₀ _ hn_ne]
    by_cases hr₁0 : r₁ = 0
    · have hr₂0 : r₂ = 0 := by
        rw [hr₁0, mul_zero] at hbal
        exact (mul_eq_zero.mp hbal.symm).resolve_left hsUc_pos.ne'
      have hA0 : A = 0 := Matrix.ext fun i j ↦ by
        have hsum0 : ∑ k : n, A i k = 0 := by
          by_cases hi : i ∈ U
          · rw [hr₁ i hi, hr₁0]
          · rw [hr₂ i hi, hr₂0]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn i k).mp hsum0 j (Finset.mem_univ j)
      rw [hA0, Matrix.realSpectralRadius_zero, hr₁0, zero_mul, Real.sqrt_zero]
    · have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_nn (Ne.symm hr₁0)
      have hr₂_pos : 0 < r₂ :=
        pos_of_mul_pos_right (hbal ▸ mul_pos hsU_pos hr₁_pos) hsUc_pos.le
      let v : n → ℝ := fun i ↦ if i ∈ U then Real.sqrt r₁ else Real.sqrt r₂
      have hv_pos : ∀ i, 0 < v i := fun i ↦ by
        dsimp only [v]; split_ifs
        exacts [Real.sqrt_pos.mpr hr₁_pos, Real.sqrt_pos.mpr hr₂_pos]
      have hAv : A *ᵥ v = Real.sqrt (r₁ * r₂) • v := by
        ext i
        rw [Matrix.mulVec, dotProduct, ← hsunion, Finset.sum_union hsdisj, Pi.smul_apply,
          smul_eq_mul]
        by_cases hi : i ∈ U
        · have hz : ∑ j ∈ sU, A i j * v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
            rw [hUU i hi j (Finset.mem_filter.mp hj).2, zero_mul]
          have hc : ∑ j ∈ sUc, A i j * v j = r₁ * Real.sqrt r₂ := by
            have hcongr : ∑ j ∈ sUc, A i j * v j = ∑ j ∈ sUc, A i j * Real.sqrt r₂ :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hjU : j ∉ U := (Finset.mem_filter.mp hj).2
                simp only [v, hjU, ↓reduceIte]
            rw [hcongr, ← Finset.sum_mul, hrow_U i hi]
          rw [hz, zero_add, hc]
          simp only [v, hi, ↓reduceIte, Real.sqrt_mul hr₁_nn]
          linear_combination -Real.sqrt r₂ * Real.mul_self_sqrt hr₁_nn
        · have hz : ∑ j ∈ sUc, A i j * v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
            rw [hUcUc i hi j (Finset.mem_filter.mp hj).2, zero_mul]
          have hc : ∑ j ∈ sU, A i j * v j = r₂ * Real.sqrt r₁ := by
            have hcongr : ∑ j ∈ sU, A i j * v j = ∑ j ∈ sU, A i j * Real.sqrt r₁ :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hjU : j ∈ U := (Finset.mem_filter.mp hj).2
                simp only [v, hjU, ↓reduceIte]
            rw [hcongr, ← Finset.sum_mul, hrow_Uc i hi]
          rw [hc, hz, add_zero]
          simp only [v, hi, ↓reduceIte, Real.sqrt_mul hr₁_nn]
          linear_combination -Real.sqrt r₁ * Real.mul_self_sqrt hr₂_nn
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hv_pos hAv

/-- **Zhou's equality characterization** (2000, Theorem 3.2) for an **irreducible** real symmetric
matrix `A`: `A.realSpectralRadius = √((∑ i, (∑ j, A i j)^2) / |n|)` holds if and only if `A` is
regular or semiregular. -/
theorem IsIrreducible.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_iff {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hIrr : A.IsIrreducible) :
    A.realSpectralRadius =
        Real.sqrt ((∑ i : n, (∑ j : n, A i j) ^ 2) / (Fintype.card n : ℝ)) ↔
      IsRegularMatrix A ∨ IsSemiregularMatrix A := by
  refine ⟨fun heq ↦ ?_,
    realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_of_regular_or_semiregular hSymm hIrr.nonneg⟩
  rcases subsingleton_or_nontrivial n with hsub | hnt
  · left
    rw [isRegularMatrix_iff_of_isSymm hSymm, isRowRegularMatrix_iff]
    rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i ↦ isEmptyElim i⟩
    · exact ⟨∑ j : n, A i₀ j, fun i ↦ by rw [Subsingleton.elim i i₀]⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
  obtain ⟨r_pf, hr_pf_pos, p, hp_pos, hAp⟩ := hIrr.exists_mulVec_eq_smul
  have hρ_eq : A.realSpectralRadius = r_pf :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hIrr.nonneg hp_pos hAp
  set ρ : ℝ := A.realSpectralRadius
  have hρ_pos : 0 < ρ := hρ_eq ▸ hr_pf_pos
  have hrow_pos : ∀ i : n, 0 < ∑ j : n, A i j := fun i ↦ by
    obtain ⟨j, hj⟩ := hIrr.exists_pos i
    exact Finset.sum_pos' (fun k _ ↦ hIrr.nonneg i k) ⟨j, Finset.mem_univ j, hj⟩
  let ones : n → ℝ := fun _ ↦ 1
  have hAones : ∀ i : n, (A *ᵥ ones) i = ∑ j : n, A i j := fun i ↦ by
    simp [ones, Matrix.mulVec, dotProduct]
  have hdot_eq : (A *ᵥ ones) ⬝ᵥ (A *ᵥ ones) = ρ ^ 2 * (ones ⬝ᵥ ones) := by
    have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_nn : 0 ≤ (∑ i : n, (∑ j : n, A i j) ^ 2) / (Fintype.card n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
    have hsq : ρ ^ 2 = (∑ i : n, (∑ j : n, A i j) ^ 2) / (Fintype.card n : ℝ) := by
      rw [heq, Real.sq_sqrt hsum_nn]
    rw [show (A *ᵥ ones) ⬝ᵥ (A *ᵥ ones) = ∑ i : n, (∑ j : n, A i j) ^ 2 by
        simp [dotProduct, hAones, sq],
      show ones ⬝ᵥ ones = (Fintype.card n : ℝ) by simp [ones, dotProduct],
      ((eq_div_iff hn_pos.ne').mp hsq).symm]
  have hAAones : A *ᵥ (A *ᵥ ones) = ρ ^ 2 • ones :=
    (dotProduct_mulVec_self_eq_realSpectralRadius_sq_iff hSymm hIrr.nonneg ones).mp hdot_eq
  let y : n → ℝ := ρ • ones + A *ᵥ ones
  let w : n → ℝ := ρ • ones - A *ᵥ ones
  have hy_eig : A *ᵥ y = ρ • y := by
    simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul, hAAones, smul_add, smul_smul, ← sq,
      add_comm]
  have hw_eig : A *ᵥ w = (-ρ) • w := by
    ext i
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hAAones, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hy_pos : ∀ i : n, 0 < y i := fun i ↦ by
    have hi : y i = ρ + ∑ j : n, A i j := by simp [y, ones, hAones]
    linarith [hrow_pos i]
  by_cases hw0 : w = 0
  · left
    rw [isRegularMatrix_iff_of_isSymm hSymm, isRowRegularMatrix_iff]
    refine ⟨ρ, fun i ↦ ?_⟩
    have hi := congrFun hw0 i
    simp only [w, ones, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, hAones,
      Pi.zero_apply] at hi
    linarith
  · right
    let a : n → ℝ := fun i ↦ |w i|
    have ha_ne : a ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
      exact Function.ne_iff.mpr ⟨i, abs_ne_zero.mpr hi⟩
    have ha_sub : ρ • a ≤ A *ᵥ a := fun i ↦ by
      have hwi : (A *ᵥ w) i = -ρ * w i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hw_eig i
      calc (ρ • a) i = |-ρ * w i| := by
            simp only [a, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_pos hρ_pos]
        _ = |∑ j : n, A i j * w j| := by rw [← hwi, Matrix.mulVec, dotProduct]
        _ ≤ ∑ j : n, |A i j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, A i j * |w j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hIrr.nonneg i j)]
        _ = (A *ᵥ a) i := rfl
    have ha_eig : A *ᵥ a = ρ • a := hIrr.mulVec_eq_smul_of_smul_le_mulVec hy_pos hy_eig ha_sub
    obtain ⟨α, hα_pos, hα_eq⟩ :=
      hIrr.exists_pos_eq_smul_of_mulVec_eq_smul hy_pos hy_eig (fun _ ↦ abs_nonneg _) ha_ne ha_eig
    have hwa : ∀ i : n, |w i| = α * y i := fun i ↦ by
      simpa [a, Pi.smul_apply, smul_eq_mul] using congrFun hα_eq i
    have hα_lt_one : α < 1 := by
      have habs_lt : |w i₀| < y i₀ := by
        simp only [y, w, ones, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
          hAones, abs_lt]
        constructor <;> linarith [hrow_pos i₀]
      rw [hwa i₀] at habs_lt
      nlinarith [hy_pos i₀]
    have hsign : ∀ i j : n, 0 < A i j →
        (w i = α * y i ∧ w j = -(α * y j)) ∨ (w i = -(α * y i) ∧ w j = α * y j) := by
      intro i j hij
      have hwi : (A *ᵥ w) i = -ρ * w i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hw_eig i
      have hai : (A *ᵥ a) i = ρ * a i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun ha_eig i
      have hsum_abs : ∑ k : n, A i k * |w k| = |∑ k : n, A i k * w k| := by
        calc ∑ k : n, A i k * |w k| = (A *ᵥ a) i := rfl
          _ = ρ * a i := hai
          _ = |-ρ * w i| := by simp [a, abs_mul, abs_neg, abs_of_pos hρ_pos]
          _ = |∑ k : n, A i k * w k| := by rw [← hwi, Matrix.mulVec, dotProduct]
      have hwi_ne : w i ≠ 0 := fun h0 ↦
        (mul_pos hα_pos (hy_pos i)).ne' (by simpa [h0] using (hwa i).symm)
      have hprod : w j * w i ≤ 0 := by
        rcases lt_or_gt_of_ne hwi_ne with hneg | hpos
        · have hsum_nn : 0 ≤ ∑ k : n, A i k * w k := by
            have : (A *ᵥ w) i = ∑ k : n, A i k * w k := rfl
            rw [← this, hwi]
            exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hρ_pos.le) hneg.le
          have hdiff0 : ∑ k : n, A i k * (|w k| - w k) = 0 := by
            rw [show ∑ k : n, A i k * (|w k| - w k) =
                (∑ k : n, A i k * |w k|) - ∑ k : n, A i k * w k by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ mul_sub (A i k) |w k| (w k),
              hsum_abs, abs_of_nonneg hsum_nn, sub_self]
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg (hIrr.nonneg i k) (sub_nonneg.mpr (le_abs_self (w k)))).mp
              hdiff0 j (Finset.mem_univ j)
          have hwj_eq : |w j| - w j = 0 := (mul_eq_zero.mp hterm).resolve_left hij.ne'
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [abs_nonneg (w j)]) hneg.le
        · have hsum_np : ∑ k : n, A i k * w k ≤ 0 := by
            have : (A *ᵥ w) i = ∑ k : n, A i k * w k := rfl
            rw [← this, hwi]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ_pos.le) hpos.le
          have hdiff0 : ∑ k : n, A i k * (|w k| + w k) = 0 := by
            rw [show ∑ k : n, A i k * (|w k| + w k) =
                (∑ k : n, A i k * |w k|) + ∑ k : n, A i k * w k by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ mul_add (A i k) |w k| (w k),
              hsum_abs, abs_of_nonpos hsum_np, neg_add_cancel]
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg (hIrr.nonneg i k) (by linarith [neg_abs_le (w k)])).mp
              hdiff0 j (Finset.mem_univ j)
          have hwj_eq : |w j| + w j = 0 := (mul_eq_zero.mp hterm).resolve_left hij.ne'
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg (w j)]) hpos.le
      have hyi_pos : 0 < α * y i := mul_pos hα_pos (hy_pos i)
      have hyj_pos : 0 < α * y j := mul_pos hα_pos (hy_pos j)
      rcases eq_or_eq_neg_of_abs_eq (hwa i) with hi | hi <;>
        rcases eq_or_eq_neg_of_abs_eq (hwa j) with hj | hj
      · exfalso; rw [hi, hj] at hprod; linarith [mul_pos hyj_pos hyi_pos]
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr ⟨hi, hj⟩
      · exfalso; rw [hi, hj] at hprod; nlinarith [mul_pos hyj_pos hyi_pos]
    let U : Set n := {i : n | w i = α * y i}
    have hUc_iff : ∀ i : n, i ∈ Uᶜ ↔ w i = -(α * y i) := fun i ↦ by
      simp only [Set.mem_compl_iff, U, Set.mem_ofPred_eq]
      refine ⟨fun hnot ↦ (eq_or_eq_neg_of_abs_eq (hwa i)).resolve_left hnot, fun hneg hpos ↦ ?_⟩
      linarith [mul_pos hα_pos (hy_pos i)]
    obtain ⟨j₀, hj₀⟩ := hIrr.exists_pos i₀
    have hU_ne : U.Nonempty :=
      (hsign i₀ j₀ hj₀).elim (fun ⟨hi, _⟩ ↦ ⟨i₀, hi⟩) (fun ⟨_, hj⟩ ↦ ⟨j₀, hj⟩)
    have hUc_ne : Uᶜ.Nonempty := (hsign i₀ j₀ hj₀).elim
      (fun ⟨_, hj⟩ ↦ ⟨j₀, (hUc_iff j₀).mpr hj⟩) (fun ⟨hi, _⟩ ↦ ⟨i₀, (hUc_iff i₀).mpr hi⟩)
    rw [isSemiregularMatrix_iff_of_isSymm hSymm, isRowSemiregularMatrix_iff_exists_set]
    refine ⟨U, hU_ne, hUc_ne, ?_, ?_,
      ⟨((1 - α) / (1 + α)) * ρ, ?_⟩, ⟨((1 + α) / (1 - α)) * ρ, ?_⟩⟩
    · intro i hi j hj; by_contra hne
      rcases hsign i j (lt_of_le_of_ne (hIrr.nonneg i j) (Ne.symm hne)) with ⟨_, hj'⟩ | ⟨hi', _⟩
      · exact (hUc_iff j).mpr hj' hj
      · exact (hUc_iff i).mpr hi' hi
    · intro i hi j hj; by_contra hne
      rcases hsign i j (lt_of_le_of_ne (hIrr.nonneg i j) (Ne.symm hne)) with ⟨hi', _⟩ | ⟨_, hj'⟩
      · exact hi hi'
      · exact hj hj'
    · intro i hi
      have hwi : w i = α * y i := hi
      simp only [y, w, ones, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
        hAones] at hwi
      have h1α : (1 : ℝ) + α ≠ 0 := by linarith
      field_simp [h1α]; linarith
    · intro i hi
      have hwi : w i = -(α * y i) := (hUc_iff i).mp hi
      simp only [y, w, ones, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
        hAones] at hwi
      have h1α : (1 : ℝ) - α ≠ 0 := by linarith
      field_simp [h1α]; linarith

private def thm48CounterexampleGraph : SimpleGraph (Fin 7) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)) ∨
    (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4)) ∨
    (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Reducible counterexample showing that the irreducibility hypothesis cannot be omitted from the
`"only if"` direction of Zhou's equality characterization: on `Fin 7`, the self-loop graph
`(K_{1, 4} ⊔ K_2)_{{5, 6}}` has a symmetric, entrywise nonnegative adjacency matrix `A` with
strictly positive row sums `(4, 1, 1, 1, 1, 2, 2)` and
`A.realSpectralRadius = √((∑ i, (∑ j, A i j)^2) / 7) = 2`, yet `A` is neither regular nor
semiregular. -/
theorem counterexample_thm4_8_reducible :
    ∃ (G : SimpleGraph (Fin 7)) (S : Set (Fin 7)),
      let A : Matrix (Fin 7) (Fin 7) ℝ := (G.withLoops S).adjMatrix ℝ
      A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < ∑ j, A i j) ∧
        A.realSpectralRadius =
          Real.sqrt ((∑ i : Fin 7, (∑ j : Fin 7, A i j) ^ 2) / (Fintype.card (Fin 7) : ℝ)) ∧
        ¬ IsRegularMatrix A ∧ ¬ IsSemiregularMatrix A := by
  classical
  let G := thm48CounterexampleGraph
  let S : Set (Fin 7) := {5, 6}
  let L := G.withLoops S
  let A : Matrix (Fin 7) (Fin 7) ℝ := L.adjMatrix ℝ
  have hrow : ∀ i : Fin 7, ∑ j : Fin 7, A i j = ![4, 1, 1, 1, 1, 2, 2] i := fun i ↦ by
    dsimp only [A]
    simp_rw [L.adjMatrix_apply ℝ]
    rw [Fin.sum_univ_seven]
    fin_cases i <;> simp [L, G, S, thm48CounterexampleGraph, SimpleGraph.withLoops_adj] <;>
      norm_num
  refine ⟨G, S, L.isSymm_adjMatrix ℝ, adjMatrix_loopedGraph_nonneg L, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hrow i]; fin_cases i <;> norm_num
  · let v : Fin 7 → ℝ := ![2, 1, 1, 1, 1, 1, 1]
    have hv_pos : ∀ i : Fin 7, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
    have hAv : A *ᵥ v = (2 : ℝ) • v := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      dsimp only [A]
      simp_rw [L.adjMatrix_apply ℝ]
      rw [Fin.sum_univ_seven]
      fin_cases i <;> simp [L, G, S, v, thm48CounterexampleGraph, SimpleGraph.withLoops_adj] <;>
        norm_num
    have hρ : A.realSpectralRadius = 2 :=
      Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (adjMatrix_loopedGraph_nonneg L) hv_pos hAv
    have hrhs : Real.sqrt ((∑ i : Fin 7, (∑ j : Fin 7, A i j) ^ 2) /
        (Fintype.card (Fin 7) : ℝ)) = 2 := by
      simp_rw [hrow, Fintype.card_fin]
      rw [Fin.sum_univ_seven]
      norm_num [show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact hρ.trans hrhs.symm
  · rintro ⟨⟨r, hr⟩, _⟩
    have h0 : (4 : ℝ) = r := (hrow 0).symm.trans (hr 0)
    have h1 : (1 : ℝ) = r := (hrow 1).symm.trans (hr 1)
    linarith
  · intro hsemi
    have htr0 := hsemi.trace_eq_zero
    have htr2 : A.trace = 2 := by
      rw [Matrix.trace]
      dsimp only [A]
      simp_rw [Matrix.diag_apply, L.adjMatrix_apply ℝ]
      rw [Fin.sum_univ_seven]
      simp [L, G, S, thm48CounterexampleGraph]
      norm_num
    linarith

end ZhouMatrixBound

/-! ### 4. First-Zagreb / Minimum-Degree Lower Bound, Attainment, and Shetty–Bhat Comparison -/

section ZagrebMinDegreeLowerBound

private lemma sum_indicator_const_real {V : Type*} [Fintype V] (S : Set V) (c : ℝ) :
    ∑ v : V, S.indicator (fun _ ↦ c) v = (S.ncard : ℝ) * c := by
  classical
  have hind : ∑ v : V, S.indicator (fun _ ↦ c) v = ∑ v : V, if v ∈ S then c else 0 :=
    Finset.sum_congr rfl fun v _ ↦ Set.indicator_apply S _ v
  have hcard : (Finset.univ.filter (· ∈ S)).card = S.ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp
  rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]

private lemma rowSum_adjMatrix_withLoops {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) (v : V) :
    ∑ u : V, (G.withLoops S).adjMatrix ℝ v u =
      (G.degree v : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) v := by
  classical
  have hmul : ∑ u : V, (G.withLoops S).adjMatrix ℝ v u =
      ((G.withLoops S).adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) v := by simp [Matrix.mulVec, dotProduct]
  rw [hmul, G.adjMatrix_withLoops S ℝ, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  have hdeg : (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) v = (G.degree v : ℝ) := by simp
  rw [hdeg]; ring

/-- Lower bound on the spectral radius of a self-loop graph `G.withLoops S` on a nonempty finite
vertex type in terms of the first Zagreb index `G.firstZagrebIndex` and minimum degree
`G.minDegree`: `√(M_1(G) / |V| + (|S| / |V|) * (2 δ(G) + 1)) ≤ ρ(G_S)`. -/
theorem sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ) +
      (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (G.minDegree : ℝ) + 1)) ≤
      selfLoopSpectralRadius G S := by
  have hzhou := sqrt_sum_rowSum_sq_div_le_realSpectralRadius
    ((G.withLoops S).isSymm_adjMatrix ℝ) (adjMatrix_loopedGraph_nonneg (G.withLoops S))
  rw [selfLoopSpectralRadius_def, loopedSpectralRadius_def]
  refine le_trans (Real.sqrt_le_sqrt ?_) hzhou
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ v : V,
      (G.degree v : ℝ) ^ 2 + S.indicator (fun _ ↦ 2 * (G.minDegree : ℝ) + 1) v ≤
        (∑ u : V, (G.withLoops S).adjMatrix ℝ v u) ^ 2 := fun v ↦ by
    rw [rowSum_adjMatrix_withLoops G S v]
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
      linarith [show (G.minDegree : ℝ) ≤ (G.degree v : ℝ) from
        Nat.cast_le.mpr (G.minDegree_le_degree v)]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, add_zero, add_zero]
  have hsum : G.firstZagrebIndex + (S.ncard : ℝ) * (2 * (G.minDegree : ℝ) + 1) ≤
      ∑ v : V, (∑ u : V, (G.withLoops S).adjMatrix ℝ v u) ^ 2 := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq, ← sum_indicator_const_real S,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ hpt v
  have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
  rwa [add_div, mul_div_right_comm] at hdiv

/-- Connected-graph specialization of the first-Zagreb / minimum-degree spectral-radius lower
bound: `√(M_1(G) / |V| + (|S| / |V|) * (2 δ(G) + 1)) ≤ ρ(G_S)`. -/
theorem Connected.sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (S : Set V) :
    Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ) +
      (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (G.minDegree : ℝ) + 1)) ≤
      selfLoopSpectralRadius G S := by
  let _ : Nonempty V := hG.nonempty
  exact Papers.arxiv_2405_09093.sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius G S

/-- On a nonempty finite vertex type, the full-loop complete graph `(⊤ : SimpleGraph V)` with
`S = Set.univ` attains equality in the first-Zagreb / minimum-degree lower bound, with both sides
equal to `Fintype.card V`. -/
theorem selfLoopSpectralRadius_top_univ_eq_zagreb_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    selfLoopSpectralRadius (⊤ : SimpleGraph V) Set.univ =
      Real.sqrt ((⊤ : SimpleGraph V).firstZagrebIndex / (Fintype.card V : ℝ) +
        ((Set.univ : Set V).ncard : ℝ) / (Fintype.card V : ℝ) *
          (2 * ((⊤ : SimpleGraph V).minDegree : ℝ) + 1)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) :=
    SimpleGraph.IsRegularOfDegree.top
  have hdeg_cast : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hM1 : (⊤ : SimpleGraph V).firstZagrebIndex = n * (n - 1) ^ 2 := by
    rw [(⊤ : SimpleGraph V).firstZagrebIndex_eq_sum_degree_sq]
    simp_rw [hreg.degree_eq, hdeg_cast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hmin : ((⊤ : SimpleGraph V).minDegree : ℝ) = n - 1 := by rw [hreg.minDegree_eq, hdeg_cast]
  have hncard : ((Set.univ : Set V).ncard : ℝ) = n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [selfLoopSpectralRadius_top_univ, hM1, hmin, hncard, mul_div_cancel_left₀ _ hn_ne,
    div_self hn_ne, show (n - 1) ^ 2 + 1 * (2 * (n - 1) + 1) = n ^ 2 by ring,
    Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Any self-loop graph `G.withLoops S` isomorphic as a looped graph to a full-loop complete graph
`(⊤ : SimpleGraph W).withLoops Set.univ` attains equality in the first-Zagreb / minimum-degree
lower bound. -/
theorem selfLoopSpectralRadius_eq_zagreb_bound_of_iso_top_univ {V W : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    (e : (G.withLoops S).Iso ((⊤ : SimpleGraph W).withLoops Set.univ)) :
    selfLoopSpectralRadius G S =
      Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ) +
        (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (G.minDegree : ℝ) + 1)) := by
  classical
  have hS_univ : S = Set.univ := Set.ext fun v ↦ by
    simp only [Set.mem_univ, iff_true, ← G.withLoops_adj_self S v]
    exact e.map_rel_iff.mp (((⊤ : SimpleGraph W).withLoops_adj_self Set.univ (e v)).mpr trivial)
  have hG_top : G = ⊤ := SimpleGraph.ext (funext₂ fun u v ↦ propext ⟨fun h ↦ G.ne_of_adj h,
    fun huv ↦ by
      have he : e u ≠ e v := e.toEquiv.injective.ne huv
      have hadj : ((⊤ : SimpleGraph W).withLoops Set.univ).Adj (e u) (e v) :=
        ((⊤ : SimpleGraph W).withLoops_adj_of_ne Set.univ he).mpr ((SimpleGraph.top_adj _ _).mpr he)
      exact (G.withLoops_adj_of_ne S huv).mp (e.map_rel_iff.mp hadj)⟩)
  subst hS_univ hG_top
  convert @selfLoopSpectralRadius_top_univ_eq_zagreb_bound V _ (Classical.decEq V) ‹Nonempty V›

/-- If `G` is `(k, k + 1)`-bidegreed with `G.degree v = k` on `S` and `G.degree v = k + 1` on
`Sᶜ`, then `G.withLoops S` attains equality in the first-Zagreb / minimum-degree lower bound, with
both sides equal to `k + 1`. -/
theorem selfLoopSpectralRadius_bidegreed_eq_zagreb_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) {k : ℕ}
    (hS : ∀ v ∈ S, G.degree v = k) (hSc : ∀ v ∉ S, G.degree v = k + 1) :
    selfLoopSpectralRadius G S =
        Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ) +
          (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (G.minDegree : ℝ) + 1)) ∧
      selfLoopSpectralRadius G S = (k : ℝ) + 1 := by
  have hρ : selfLoopSpectralRadius G S = (k : ℝ) + 1 :=
    (selfLoopSpectralRadius_eq_of_bidegreed G S hS hSc).1
  refine ⟨?_, hρ⟩
  rw [hρ]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  by_cases hS_emp : S = ∅
  · subst hS_emp
    have hM1 : G.firstZagrebIndex = (Fintype.card V : ℝ) * ((k : ℝ) + 1) ^ 2 := by
      rw [G.firstZagrebIndex_eq_sum_degree_sq]
      have hdeg : ∀ v : V, (G.degree v : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 := fun v ↦ by
        rw [hSc v (Set.notMem_empty v), Nat.cast_add, Nat.cast_one]
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hM1, Set.ncard_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
      mul_div_cancel_left₀ _ hn_ne, Real.sqrt_sq hk1_nn]
  · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_emp
    have hmin : G.minDegree = k := by
      refine le_antisymm ((G.minDegree_le_degree u₀).trans_eq (hS u₀ hu₀)) ?_
      obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
      rw [hw]
      by_cases hwS : w ∈ S
      · exact (hS w hwS).ge
      · have hwk := hSc w hwS; omega
    have hM1 : G.firstZagrebIndex =
        (Fintype.card V : ℝ) * ((k : ℝ) + 1) ^ 2 - (S.ncard : ℝ) * (2 * (k : ℝ) + 1) := by
      rw [G.firstZagrebIndex_eq_sum_degree_sq]
      have hterm : ∀ v : V, (G.degree v : ℝ) ^ 2 =
          ((k : ℝ) + 1) ^ 2 - S.indicator (fun _ ↦ 2 * (k : ℝ) + 1) v := fun v ↦ by
        by_cases hv : v ∈ S
        · rw [hS v hv, Set.indicator_of_mem hv]; ring
        · rw [hSc v hv, Set.indicator_of_notMem hv, Nat.cast_add, Nat.cast_one]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sum_indicator_const_real]
    rw [hM1, hmin, show ((Fintype.card V : ℝ) * ((k : ℝ) + 1) ^ 2 -
          (S.ncard : ℝ) * (2 * (k : ℝ) + 1)) / (Fintype.card V : ℝ) +
        (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (k : ℝ) + 1) = ((k : ℝ) + 1) ^ 2 by
      field_simp [hn_ne]; ring, Real.sqrt_sq hk1_nn]

/-- Semi-regular bipartite `(k, k + 1)` attainment: if `G.IsSemiRegularBipartiteWith S B k (k + 1)`,
then `G.withLoops S` attains equality in the first-Zagreb / minimum-degree lower bound, with both
sides equal to `k + 1`. -/
theorem IsSemiRegularBipartiteWith.selfLoopSpectralRadius_eq_zagreb_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S B : Set V} {k : ℕ}
    (hsr : G.IsSemiRegularBipartiteWith S B k (k + 1)) :
    selfLoopSpectralRadius G S =
        Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ) +
          (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (G.minDegree : ℝ) + 1)) ∧
      selfLoopSpectralRadius G S = (k : ℝ) + 1 := by
  obtain ⟨⟨s₀, _⟩, _, _, hunion, _, hdegS, hdegB⟩ := hsr
  let _ : Nonempty V := ⟨s₀⟩
  exact selfLoopSpectralRadius_bidegreed_eq_zagreb_bound G S hdegS fun v hvS ↦
    hdegB v ((show v ∈ S ∪ B by rw [hunion]; trivial).resolve_left hvS)

/-- Classical simple-graph Zagreb spectral-radius lower bound recovered at `S = ∅`:
`√(M_1(G) / |V|) ≤ ρ(G)`. -/
theorem sqrt_firstZagreb_div_le_adjSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius := by
  simpa [selfLoopSpectralRadius_empty] using
    sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius G ∅

/-- Comparison with the Shetty–Bhat (2023) self-loop Zagreb bound: when `1 ≤ G.maxDegree` and
`|S| / |V| ≤ (2 δ(G) - 1) / (2 Δ(G) - 1)`, the first-Zagreb / minimum-degree lower bound dominates
`√((M_1(G_S) - 4 (|E(G)| + |S|)) / |V| + 1)`. -/
theorem shetty_bhat_bound_le_zagreb_minDegree_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hΔ : 1 ≤ G.maxDegree)
    (hσ : (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
      (2 * (G.minDegree : ℝ) - 1) / (2 * (G.maxDegree : ℝ) - 1)) :
    Real.sqrt (((selfLoopFirstZagrebIndex G S : ℝ) -
        4 * ((G.edgeFinset.card : ℝ) + (S.ncard : ℝ))) / (Fintype.card V : ℝ) + 1) ≤
      Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ) +
        (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (G.minDegree : ℝ) + 1)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set σ : ℝ := (S.ncard : ℝ)
  set δ : ℝ := (G.minDegree : ℝ)
  set Δ : ℝ := (G.maxDegree : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have h2Δ_pos : 0 < 2 * Δ - 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hΔ]
  have hclear : σ * (2 * Δ - 1) ≤ (2 * δ - 1) * n := (div_le_div_iff₀ hn_pos h2Δ_pos).mp hσ
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * m := by
    dsimp only [m]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hpt : ∀ v : V,
      4 * S.indicator (fun u ↦ (G.degree u : ℝ)) v - 2 * (G.degree v : ℝ) ≤
        S.indicator (fun _ ↦ 2 * (Δ + δ)) v - 2 * δ := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
      linarith [show (G.degree v : ℝ) ≤ Δ from Nat.cast_le.mpr (G.degree_le_maxDegree v)]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
      linarith [show δ ≤ (G.degree v : ℝ) from Nat.cast_le.mpr (G.minDegree_le_degree v)]
  have hdS_bound : 4 * (∑ v : V, S.indicator (fun u ↦ (G.degree u : ℝ)) v) - 4 * m ≤
      2 * σ * Δ + 2 * σ * δ - 2 * n * δ := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (v : V) _ ↦ hpt v
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_deg, sum_indicator_const_real,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    dsimp only [n, m, σ, δ, Δ] at hsum ⊢; linarith
  refine Real.sqrt_le_sqrt ?_
  rw [cast_selfLoopFirstZagrebIndex_eq_indicator G S,
    show (G.firstZagrebIndex + 4 * (∑ v : V, S.indicator (fun u ↦ (G.degree u : ℝ)) v) +
        4 * σ - 4 * (m + σ)) / n + 1 =
      G.firstZagrebIndex / n +
        (4 * (∑ v : V, S.indicator (fun u ↦ (G.degree u : ℝ)) v) - 4 * m + n) / n by
      field_simp [hn_ne]; ring,
    div_mul_eq_mul_div σ n (2 * δ + 1)]
  have hnum : 4 * (∑ v : V, S.indicator (fun u ↦ (G.degree u : ℝ)) v) - 4 * m + n ≤
      σ * (2 * δ + 1) := by linarith
  linarith [div_le_div_of_nonneg_right hnum hn_pos.le]

/-- Connected-graph comparison with the Shetty–Bhat (2023) lower bound for any connected graph `G`
of order `n ≥ 2` satisfying `|S| / n ≤ (2 δ(G) - 1) / (2 Δ(G) - 1)`. -/
theorem Connected.shetty_bhat_bound_le_zagreb_minDegree_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {S : Set V}
    (hn : 2 ≤ Fintype.card V)
    (hσ : (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
      (2 * (G.minDegree : ℝ) - 1) / (2 * (G.maxDegree : ℝ) - 1)) :
    Real.sqrt (((selfLoopFirstZagrebIndex G S : ℝ) -
        4 * ((G.edgeFinset.card : ℝ) + (S.ncard : ℝ))) / (Fintype.card V : ℝ) + 1) ≤
      Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ) +
        (S.ncard : ℝ) / (Fintype.card V : ℝ) * (2 * (G.minDegree : ℝ) + 1)) := by
  let _ : Nonempty V := hG.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u v
  have hΔ : 1 ≤ G.maxDegree := by
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ b _ hab _ =>
      have hdu : 1 ≤ G.degree u := G.card_neighborFinset_eq_degree u ▸
        Finset.one_le_card.mpr ⟨b, (G.mem_neighborFinset u b).mpr hab⟩
      exact hdu.trans (G.degree_le_maxDegree u)
  exact Papers.arxiv_2405_09093.shetty_bhat_bound_le_zagreb_minDegree_bound G hΔ hσ

/-- On a nonempty finite vertex type, the edgeless full-loop graph `(⊥ : SimpleGraph V)` with
`S = Set.univ` attains equality in the first-Zagreb / minimum-degree lower bound, with both sides
equal to `1`. -/
theorem selfLoopSpectralRadius_bot_univ_eq_zagreb_bound {V : Type*} [Fintype V] [Nonempty V] :
    selfLoopSpectralRadius (⊥ : SimpleGraph V) Set.univ =
        Real.sqrt ((⊥ : SimpleGraph V).firstZagrebIndex / (Fintype.card V : ℝ) +
          ((Set.univ : Set V).ncard : ℝ) / (Fintype.card V : ℝ) *
            (2 * ((⊥ : SimpleGraph V).minDegree : ℝ) + 1)) ∧
      selfLoopSpectralRadius (⊥ : SimpleGraph V) Set.univ = 1 := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hρ : selfLoopSpectralRadius (⊥ : SimpleGraph V) Set.univ = 1 := by
    rw [selfLoopSpectralRadius_univ, SimpleGraph.adjSpectralRadius_bot, zero_add]
  have hmin : (⊥ : SimpleGraph V).minDegree = 0 := SimpleGraph.IsRegularOfDegree.bot.minDegree_eq
  have hncard : ((Set.univ : Set V).ncard : ℝ) = (Fintype.card V : ℝ) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨?_, hρ⟩
  rw [hρ, SimpleGraph.firstZagrebIndex_bot, hmin, hncard, zero_div, zero_add, div_self hn_ne]
  norm_num

end ZagrebMinDegreeLowerBound

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete intended-domain witness on `SimpleGraph.pathGraph 4` with endpoint loops `S = {0, 3}`:
both `pathGraph 4` and `(pathGraph 4)ᶜ` are connected on `4 ≥ 2` vertices with `3 ≥ 1` edges,
`pathGraph 4` is bipartite and `(1, 2)`-bidegreed, satisfies the connected Nordhaus–Gaddum
spectral-radius bounds, and attains exact equality `ρ((P_4)_{{0, 3}}) = 2` in the first-Zagreb /
minimum-degree lower bound. -/
theorem pathGraph_four_endpoints_nordhaus_gaddum_and_zagreb_witness :
    let G := SimpleGraph.pathGraph 4
    let S : Set (Fin 4) := {0, 3}
    G.Connected ∧ Gᶜ.Connected ∧ G.IsBipartite ∧
      (3 + 2 * (S.ncard : ℝ) / 4 ≤
          selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ∧
        selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
          2 * (S.ncard : ℝ) / 4 +
            Real.sqrt 2 *
              Real.sqrt (2 * (S.ncard : ℝ) * 3 * (4 - (S.ncard : ℝ)) / 4 ^ 2 + 3 ^ 2)) ∧
      selfLoopSpectralRadius G S =
        Real.sqrt (G.firstZagrebIndex / 4 + (S.ncard : ℝ) / 4 * (2 * (G.minDegree : ℝ) + 1)) ∧
      selfLoopSpectralRadius G S = 2 := by
  intro G S
  have hG : G.Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hGc : Gᶜ.Connected := by
    have h0 : ∀ w : Fin 4, Gᶜ.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact (show Gᶜ.Adj 0 3 by decide).reachable.trans (show Gᶜ.Adj 3 1 by decide).reachable
      · exact (show Gᶜ.Adj 0 2 by decide).reachable
      · exact (show Gᶜ.Adj 0 3 by decide).reachable
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hbip : G.IsBipartite := by
    refine ⟨fun v ↦ if v = 0 ∨ v = 2 then 0 else 1, fun {u v} huv ↦ ?_⟩
    rw [SimpleGraph.pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hm : 1 ≤ G.edgeFinset.card := by decide
  have hng := Connected.nordhaus_gaddum_selfLoopSpectralRadius_bounds hG hGc S hn hm
  have hcard4 : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
  rw [hcard4, show (4 : ℝ) - 1 = 3 by norm_num] at hng
  have hS_deg : ∀ v ∈ S, G.degree v = 1 := by rintro v (rfl | rfl) <;> decide
  have hSc_deg : ∀ v ∉ S, G.degree v = 1 + 1 := fun v hv ↦ by
    fin_cases v
    · exact absurd (Or.inl rfl) hv
    · decide
    · decide
    · exact absurd (Or.inr rfl) hv
  obtain ⟨hzag, hρ⟩ := selfLoopSpectralRadius_bidegreed_eq_zagreb_bound G S hS_deg hSc_deg
  rw [hcard4] at hzag
  norm_num at hρ
  exact ⟨hG, hGc, hbip, hng, hzag, hρ⟩

/-- Concrete semi-regular bipartite witness on `K_{3, 2}`
(`completeMultipartiteGraphFin ![3, 2]`) with self-loops attached at the `3`-vertex part
`{v | v.1 = 0}`, satisfying `IsSemiRegularBipartiteWith` with part degrees `(2, 3)` and attaining
`ρ((K_{3, 2})_S) = 3`. -/
theorem completeBipartite_three_two_semiregular_zagreb_witness :
    let G := SimpleGraph.completeMultipartiteGraphFin ![3, 2]
    let S : Set (Σ i : Fin 2, Fin (![3, 2] i)) := {v | v.1 = 0}
    let B : Set (Σ i : Fin 2, Fin (![3, 2] i)) := {v | v.1 = 1}
    G.IsSemiRegularBipartiteWith S B 2 (2 + 1) ∧
      selfLoopSpectralRadius G S =
        Real.sqrt (G.firstZagrebIndex / 5 +
          (S.ncard : ℝ) / 5 * (2 * (G.minDegree : ℝ) + 1)) ∧
      selfLoopSpectralRadius G S = 3 := by
  intro G S B
  have hsr : G.IsSemiRegularBipartiteWith S B 2 (2 + 1) := by
    refine ⟨⟨⟨0, ⟨0, by decide⟩⟩, rfl⟩, ⟨⟨1, ⟨0, by decide⟩⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv0 hv1
      exact absurd (hv0.symm.trans hv1) (by decide)
    · refine Set.eq_univ_of_forall fun ⟨i, _⟩ ↦ ?_
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨i, _⟩ ⟨j, _⟩ huv
      rw [SimpleGraph.completeMultipartiteGraphFin_adj] at huv
      fin_cases i <;> fin_cases j
      · exact absurd rfl huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huv
    · intro v hv
      rw [SimpleGraph.degree_completeMultipartiteGraphFin]
      change v.1 = 0 at hv
      rw [hv]
      decide
    · intro v hv
      rw [SimpleGraph.degree_completeMultipartiteGraphFin]
      change v.1 = 1 at hv
      rw [hv]
      decide
  obtain ⟨hzag, hρ⟩ := IsSemiRegularBipartiteWith.selfLoopSpectralRadius_eq_zagreb_bound hsr
  have hcard5 : (Fintype.card (Σ i : Fin 2, Fin (![3, 2] i)) : ℝ) = 5 := by
    exact_mod_cast (by decide : Fintype.card (Σ i : Fin 2, Fin (![3, 2] i)) = 5)
  rw [hcard5] at hzag
  norm_num at hρ
  exact ⟨hsr, hzag, hρ⟩

end Witnesses

end Papers.arxiv_2405_09093
