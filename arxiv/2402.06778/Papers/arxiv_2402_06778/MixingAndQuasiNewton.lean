module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DavidonFletcherPowell
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2402_06778.Defs

import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Mixing Matrices, Spectral Bounds, BFGS Variational Optimality, and Agent-Wise DQN

Proves Metropolis–Hastings compatibility, double stochasticity, and spectral contraction `< 1` on
connected graphs, the mixing limit `W^k → (1 / |ι|) 1 1ᵀ` (`eq:global_prob_uncons` context),
the centralized BFGS weighted-Frobenius projection characterization (`eq:BFGS_problem`),
spectral/operator norm properties of `HasSpectralBounds`, and the equivalence between matrix and
agent-wise DQN updates (`eq:dqn_x_update`–`eq:dqn_z_update`) for `arXiv:2402.06778v2`, under
standard Lean axioms.

## Main declarations

* **Metropolis–Hastings & consensus limit**: `isCompatibleMixing_metropolisHastings`,
  `mem_doublyStochastic_metropolisHastings`, `mixingRate_metropolisHastings_lt_one`,
  `tendsto_mixing_pow_meanProjMatrix`.
* **Spectral-bound inverse & operator norm lemmas**: `HasSpectralBounds.posDef`,
  `HasSpectralBounds.norm_toEuclideanLin_le`, `HasSpectralBounds.inv`.
* **Centralized BFGS optimality**: `bfgsInvUpdate_isMinOn_weightedFrobenius`.
* **Agent-wise DQN equivalence**: `isDQNSequence_iff_agentwise`.

## Source correspondence

* `sections/problem.tex` (`arXiv:2402.06778v2`): `mem_doublyStochastic_metropolisHastings`,
  `mixingRate_metropolisHastings_lt_one`, `tendsto_mixing_pow_meanProjMatrix`,
  `bfgsInvUpdate_isMinOn_weightedFrobenius` (`\label{eq:BFGS_problem}`–`\label{eq:BFGS_update}`).
* `sections/distributed_algorithm.tex` (`arXiv:2402.06778v2`): `isDQNSequence_iff_agentwise`
  (`\label{eq:dqn_v_update}`, `\label{eq:dqn_x_update}`, `\label{eq:dqn_z_update}`).

## Formalization notes

None (builds on `Defs.lean`).
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

/-! ### 1. Metropolis–Hastings Weights and Mixing Limit -/

section MixingTheorems

theorem isCompatibleMixing_metropolisHastings {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) (ε : ℝ) :
    IsCompatibleMixing G (metropolisHastingsMatrix G ε) := by
  classical
  rw [isCompatibleMixing_iff]
  intro i j hji hadj
  rw [metropolisHastingsMatrix_apply_ne G ε hji.symm, ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]

theorem metropolisHastingsMatrix_isSymm {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (ε : ℝ) :
    (metropolisHastingsMatrix G ε).IsSymm := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.transpose_apply, metropolisHastingsMatrix_apply_ne G ε hij,
      metropolisHastingsMatrix_apply_ne G ε (Ne.symm hij)]
    simp only [G.adj_comm i j, max_comm]

theorem mem_doublyStochastic_metropolisHastings {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) {ε : ℝ} (hε : 0 < ε) :
    metropolisHastingsMatrix G ε ∈ doublyStochastic ℝ ι := by
  classical
  rw [mem_doublyStochastic_iff_sum]
  have hnonneg : ∀ i j, 0 ≤ metropolisHastingsMatrix G ε i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [metropolisHastingsMatrix_apply_self]
      have hle : ∑ r ∈ Finset.univ.erase i,
          (if G.Adj i r then (max (G.degree i : ℝ) (G.degree r : ℝ) + ε)⁻¹ else 0) ≤
          ∑ r ∈ Finset.univ.erase i,
            (if G.Adj i r then ((G.degree i : ℝ) + ε)⁻¹ else 0) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        split_ifs with hadj
        · exact inv_anti₀ (by positivity)
            (by linarith [le_max_left (G.degree i : ℝ) (G.degree r)])
        · exact le_rfl
      have hcard : (Finset.univ.erase i |>.filter (G.Adj i)).card = G.degree i := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨G.ne_of_adj h |>.symm, Finset.mem_univ r⟩, h⟩⟩
      have hsum : ∑ r ∈ Finset.univ.erase i,
          (if G.Adj i r then ((G.degree i : ℝ) + ε)⁻¹ else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard,
          ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      linarith
    · rw [metropolisHastingsMatrix_apply_ne G ε hij]
      split_ifs <;> positivity
  have hrow : ∀ i, ∑ j : ι, metropolisHastingsMatrix G ε i j = 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), metropolisHastingsMatrix_apply_self]
    have hsum : ∑ j ∈ Finset.univ.erase i, metropolisHastingsMatrix G ε i j =
        ∑ r ∈ Finset.univ.erase i,
          if G.Adj i r then (max (G.degree i : ℝ) (G.degree r : ℝ) + ε)⁻¹ else 0 :=
      Finset.sum_congr rfl fun j hj ↦
        metropolisHastingsMatrix_apply_ne G ε (Finset.ne_of_mem_erase hj).symm
    linarith
  refine ⟨hnonneg, hrow, fun j ↦ ?_⟩
  simpa only [(metropolisHastingsMatrix_isSymm G ε).apply j] using hrow j

private lemma weighted_sum_sq_sub_sq_sum {ι : Type*} [Fintype ι] (p y : ι → ℝ)
    (hp : ∑ j : ι, p j = 1) :
    (∑ j : ι, p j * y j ^ 2) - (∑ j : ι, p j * y j) ^ 2 =
      (1 / 2 : ℝ) * ∑ j : ι, ∑ k : ι, p j * p k * (y j - y k) ^ 2 := by
  have h1 : ∑ j : ι, ∑ k : ι, p j * p k * (y j ^ 2 - 2 * y j * y k + y k ^ 2) =
      (∑ j : ι, p j * y j ^ 2) * (∑ k : ι, p k) -
      2 * (∑ j : ι, p j * y j) * (∑ k : ι, p k * y k) +
      (∑ j : ι, p j) * (∑ k : ι, p k * y k ^ 2) := by
    have hterm : ∀ j k : ι, p j * p k * (y j ^ 2 - 2 * y j * y k + y k ^ 2) =
        p j * p k * y j ^ 2 - p j * p k * (2 * y j * y k) + p j * p k * y k ^ 2 :=
      fun j k ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ j : ι, ∑ k : ι, p j * p k * y j ^ 2 =
        (∑ j : ι, p j * y j ^ 2) * ∑ k : ι, p k := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hb : ∑ j : ι, ∑ k : ι, p j * p k * y k ^ 2 =
        (∑ j : ι, p j) * ∑ k : ι, p k * y k ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hc : ∑ j : ι, ∑ k : ι, p j * p k * (2 * y j * y k) =
        2 * (∑ j : ι, p j * y j) * ∑ k : ι, p k * y k := by
      calc ∑ j : ι, ∑ k : ι, p j * p k * (2 * y j * y k)
          = ∑ j : ι, (2 * (p j * y j)) * ∑ k : ι, p k * y k := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ j : ι, 2 * (p j * y j)) * ∑ k : ι, p k * y k := by rw [← Finset.sum_mul]
        _ = 2 * (∑ j : ι, p j * y j) * ∑ k : ι, p k * y k := by rw [← Finset.mul_sum, mul_assoc]
    rw [ha, hb, hc]
  have hsq : ∀ j k : ι, p j * p k * (y j - y k) ^ 2 =
      p j * p k * (y j ^ 2 - 2 * y j * y k + y k ^ 2) := fun j k ↦ by ring
  simp_rw [hsq, h1, hp]; ring

theorem mixingRate_metropolisHastings_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (hG : G.Connected) {ε : ℝ} (hε : 0 < ε) :
    mixingRate (metropolisHastingsMatrix G ε) < 1 := by
  classical
  let W := metropolisHastingsMatrix G ε
  have hW : W ∈ doublyStochastic ℝ ι := mem_doublyStochastic_metropolisHastings G hε
  let M : Matrix ι ι ℝ := W - meanProjMatrix ι
  have hne : Nonempty ι := hG.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hW_diag_pos : ∀ i : ι, 0 < W i i := by
    intro i
    rw [show W i i = metropolisHastingsMatrix G ε i i from rfl, metropolisHastingsMatrix_apply_self]
    have hcard : (Finset.univ.erase i |>.filter (G.Adj i)).card = G.degree i := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨G.ne_of_adj h |>.symm, Finset.mem_univ r⟩, h⟩⟩
    have hle : ∑ r ∈ Finset.univ.erase i,
        (if G.Adj i r then (max (G.degree i : ℝ) (G.degree r : ℝ) + ε)⁻¹ else 0) ≤
        (G.degree i : ℝ) * ((G.degree i : ℝ) + ε)⁻¹ := by
      calc ∑ r ∈ Finset.univ.erase i,
            (if G.Adj i r then (max (G.degree i : ℝ) (G.degree r : ℝ) + ε)⁻¹ else 0)
          ≤ ∑ r ∈ Finset.univ.erase i,
              (if G.Adj i r then ((G.degree i : ℝ) + ε)⁻¹ else 0) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            split_ifs with hadj
            · exact inv_anti₀ (by positivity)
                (by linarith [le_max_left (G.degree i : ℝ) (G.degree r)])
            · exact le_rfl
        _ = (G.degree i : ℝ) * ((G.degree i : ℝ) + ε)⁻¹ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    have hlt : (G.degree i : ℝ) * ((G.degree i : ℝ) + ε)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    linarith
  have hpt : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → ‖M.toEuclideanLin x‖ < 1 := by
    intro x hx
    let y : ι → ℝ := fun i ↦ x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j
    have hy_sum : ∑ i : ι, y i = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']; ring
    have hM_eq : ∀ i, M.toEuclideanLin x i = ∑ j : ι, W i j * y j := by
      intro i; change (M *ᵥ x.ofLp) i = _
      simp only [M, Matrix.sub_apply, Matrix.mulVec, dotProduct, meanProjMatrix_apply, y]
      have hrow1 : ∑ j : ι, W i j * ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) =
          (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k := by
        rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]
      have hmean1 : ∑ j : ι, (Fintype.card ι : ℝ)⁻¹ * x j =
          (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j := by
        rw [← Finset.mul_sum]
      calc ∑ j : ι, (W i j - (Fintype.card ι : ℝ)⁻¹) * x j
          = ∑ j : ι, W i j * x j - ∑ j : ι, (Fintype.card ι : ℝ)⁻¹ * x j := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]
        _ = ∑ j : ι, W i j * x j - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k := by rw [hmean1]
        _ = ∑ j : ι, W i j * x j -
              ∑ j : ι, W i j * ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) := by rw [hrow1]
        _ = ∑ j : ι, W i j * (x j - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hy_norm : ∑ i : ι, y i ^ 2 ≤ 1 := by
      have hxsq : ∑ i : ι, x i ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hx
        rw [PiLp.norm_sq_eq_of_L2, one_pow] at h
        simpa only [Real.norm_eq_abs, sq_abs] using h
      have hdecomp : ∑ i : ι, x i ^ 2 =
          ∑ i : ι, y i ^ 2 +
            (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j) ^ 2 := by
        set m := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j
        have hx_eq : ∀ i, x i ^ 2 = y i ^ 2 + 2 * m * y i + m ^ 2 := fun i ↦ by
          dsimp only [y, m]; ring
        simp_rw [hx_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [sq_nonneg ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j), hcard_pos]
    have hMx_sq : ‖M.toEuclideanLin x‖ ^ 2 < 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp_rw [Real.norm_eq_abs, sq_abs, hM_eq]
      have hgap : (∑ i : ι, y i ^ 2) - ∑ i : ι, (∑ j : ι, W i j * y j) ^ 2 =
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ∑ k : ι, W i j * W i k * (y j - y k) ^ 2 := by
        have hcol : ∑ i : ι, y i ^ 2 = ∑ i : ι, ∑ j : ι, W i j * y j ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]
        rw [hcol, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          weighted_sum_sq_sub_sq_sum (W i) y (sum_row_of_mem_doublyStochastic hW i)
      have hterm_nn : ∀ i j k : ι, 0 ≤ W i j * W i k * (y j - y k) ^ 2 := fun i j k ↦
        mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hW)
          (nonneg_of_mem_doublyStochastic hW)) (sq_nonneg _)
      by_cases hy0 : ∀ i, y i = 0
      · simp [hy0]
      · push Not at hy0
        obtain ⟨i₀, hi₀⟩ := hy0
        have hdiff_ne : ∃ j₀, y j₀ ≠ y i₀ := by
          by_contra hcon; push Not at hcon
          have hconst : ∑ j : ι, y j = (Fintype.card ι : ℝ) * y i₀ := by
            simp_rw [hcon, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [hy_sum] at hconst; exact hi₀ (by nlinarith)
        obtain ⟨j₀, hj₀⟩ := hdiff_ne
        have hadj_ne : ∃ u v : ι, G.Adj u v ∧ y u ≠ y v := by
          obtain ⟨w⟩ := hG.preconnected i₀ j₀
          have hwalk : ∀ {a b : ι}, G.Walk a b → y b ≠ y a → ∃ u v : ι, G.Adj u v ∧ y u ≠ y v := by
            intro a b w
            induction w with
            | nil => intro h; exact (h rfl).elim
            | @cons u v z hadj _ ih =>
              intro hne_zu
              by_cases huv : y u = y v
              · exact ih (by rwa [← huv])
              · exact ⟨u, v, hadj, huv⟩
          exact hwalk w hj₀
        obtain ⟨u, v, hadj, huv⟩ := hadj_ne
        have hWuv_pos : 0 < W u v := by
          rw [show W u v = metropolisHastingsMatrix G ε u v from rfl,
            metropolisHastingsMatrix_apply_ne G ε (G.ne_of_adj hadj),
            ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
          exact inv_pos.mpr (by positivity)
        have hsingle : 0 < W u v * W u u * (y v - y u) ^ 2 :=
          mul_pos (mul_pos hWuv_pos (hW_diag_pos u)) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv.symm))
        have hsum_ijk : W u v * W u u * (y v - y u) ^ 2 ≤
            ∑ i : ι, ∑ j : ι, ∑ k : ι, W i j * W i k * (y j - y k) ^ 2 := by
          have hk := Finset.single_le_sum (f := fun k : ι ↦ W u v * W u k * (y v - y k) ^ 2)
            (fun k _ ↦ hterm_nn u v k) (Finset.mem_univ u)
          have hjk := Finset.single_le_sum
            (f := fun j : ι ↦ ∑ k : ι, W u j * W u k * (y j - y k) ^ 2)
            (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nn u j k) (Finset.mem_univ v)
          have hijk := Finset.single_le_sum
            (f := fun i : ι ↦ ∑ j : ι, ∑ k : ι, W i j * W i k * (y j - y k) ^ 2)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
              Finset.sum_nonneg fun k _ ↦ hterm_nn i j k) (Finset.mem_univ u)
          exact hk.trans (hjk.trans hijk)
        have hgap_pos : 0 < (∑ i : ι, y i ^ 2) - ∑ i : ι, (∑ j : ι, W i j * y j) ^ 2 := by
          rw [hgap]; linarith
        linarith
    nlinarith [norm_nonneg (M.toEuclideanLin x)]
  have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := by
    let e : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i = hne.some then 1 else 0
    refine ⟨e, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖e‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e, Finset.sum_ite_eq']
    nlinarith [norm_nonneg e]
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn
    hsph_ne (LinearMap.toContinuousLinearMap M.toEuclideanLin).continuous.norm.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀
  have hlt1 : ‖M.toEuclideanLin x₀‖ < 1 := hpt x₀ hx₀_norm
  have hle : mixingRate W ≤ ‖M.toEuclideanLin x₀‖ := by
    rw [mixingRate_def, Matrix.spectralNorm_le_iff (norm_nonneg _)]
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsph : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hz_pos.ne']
      have hbound := hmax hsph
      change ‖M.toEuclideanLin (‖z‖⁻¹ • z)‖ ≤ ‖M.toEuclideanLin x₀‖ at hbound
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)] at hbound
      calc ‖M.toEuclideanLin z‖ = ‖z‖ * (‖z‖⁻¹ * ‖M.toEuclideanLin z‖) := by
            field_simp [hz_pos.ne']
        _ ≤ ‖z‖ * ‖M.toEuclideanLin x₀‖ := mul_le_mul_of_nonneg_left hbound hz_pos.le
        _ = ‖M.toEuclideanLin x₀‖ * ‖z‖ := mul_comm _ _
  linarith

private lemma mixing_pow_sub_meanProjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) :
    ∀ k : ℕ, W ^ (k + 1) - meanProjMatrix ι = (W - meanProjMatrix ι) ^ (k + 1) := by
  have hWP : W * meanProjMatrix ι = meanProjMatrix ι := by
    ext i j; simp only [Matrix.mul_apply, meanProjMatrix_apply, ← Finset.sum_mul,
      sum_row_of_mem_doublyStochastic hW i, one_mul]
  have hPW : meanProjMatrix ι * W = meanProjMatrix ι := by
    ext i j; simp only [Matrix.mul_apply, meanProjMatrix_apply, ← Finset.mul_sum,
      sum_col_of_mem_doublyStochastic hW j, mul_one]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hP_mul : meanProjMatrix ι * (W ^ (k + 1) - meanProjMatrix ι) = 0 := by
      rw [ih]
      clear ih
      induction k with
      | zero => simp [Matrix.mul_sub, hPW, meanProjMatrix_mul_self]
      | succ m _ =>
        rw [pow_succ', ← Matrix.mul_assoc, show meanProjMatrix ι * (W - meanProjMatrix ι) = 0
          by rw [Matrix.mul_sub, hPW, meanProjMatrix_mul_self, sub_self], Matrix.zero_mul]
    calc W ^ (k + 2) - meanProjMatrix ι
        = W * W ^ (k + 1) - W * meanProjMatrix ι := by rw [pow_succ', hWP]
      _ = W * (W ^ (k + 1) - meanProjMatrix ι) := by rw [Matrix.mul_sub]
      _ = (W - meanProjMatrix ι) * (W ^ (k + 1) - meanProjMatrix ι) := by
          rw [Matrix.sub_mul, hP_mul, sub_zero]
      _ = (W - meanProjMatrix ι) * (W - meanProjMatrix ι) ^ (k + 1) := by rw [ih]
      _ = (W - meanProjMatrix ι) ^ (k + 2) := by rw [← pow_succ']

open scoped Matrix.Norms.Frobenius in
/-- Entrywise convergence `W^k → (1 / |ι|) 1 1ᵀ` for any doubly-stochastic mixing matrix with
`mixingRate W < 1`. -/
theorem tendsto_mixing_pow_meanProjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W) :
    Filter.Tendsto (fun k : ℕ ↦ W ^ k) Filter.atTop (nhds (meanProjMatrix ι)) := by
  have hW_ds : W ∈ doublyStochastic ℝ ι := (isConsensusMixing_iff W).mp hW |>.1
  have hW_lt : mixingRate W < 1 := (isConsensusMixing_iff W).mp hW |>.2
  let M : Matrix ι ι ℝ := W - meanProjMatrix ι
  have hlam0 : 0 ≤ mixingRate W := mixingRate_nonneg W
  have hspec_pow : ∀ n : ℕ, Matrix.spectralNorm (M ^ n) ≤ (mixingRate W) ^ n := by
    intro n
    have hM : Matrix.spectralNorm M = mixingRate W := (mixingRate_def W).symm
    induction n with
    | zero =>
      simp only [pow_zero]
      rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro v; simp [Matrix.toEuclideanLin]
    | succ d ihd =>
      rw [pow_succ, pow_succ]
      calc Matrix.spectralNorm (M ^ d * M)
          ≤ Matrix.spectralNorm (M ^ d) * Matrix.spectralNorm M := Matrix.spectralNorm_mul_le _ _
        _ ≤ mixingRate W ^ d * mixingRate W := by
            rw [hM]
            exact mul_le_mul ihd le_rfl hlam0 (pow_nonneg hlam0 _)
  have hentry_le : ∀ (A : Matrix ι ι ℝ) (i j : ι), |A i j| ≤ Matrix.spectralNorm A := by
    intro A i j
    let ej : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ if k = j then 1 else 0
    have hej_norm : ‖ej‖ = 1 := by
      have h : ‖ej‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [ej, Finset.sum_ite_eq']
      nlinarith [norm_nonneg ej]
    have happly : (A.toEuclideanLin ej) i = A i j := by
      change (A *ᵥ ej.ofLp) i = A i j; simp [Matrix.mulVec, dotProduct, ej]
    have hcoord : |A i j| ≤ ‖A.toEuclideanLin ej‖ := by
      have hsq : (A i j) ^ 2 ≤ ‖A.toEuclideanLin ej‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, ← happly]
        simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
          (f := fun r : ι ↦ ‖(A.toEuclideanLin ej) r‖ ^ 2)
          (fun r _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [abs_nonneg (A i j), norm_nonneg (A.toEuclideanLin ej), sq_abs (A i j)]
    have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm A ej
    rw [hej_norm, mul_one] at hbd
    exact hcoord.trans hbd
  change Filter.Tendsto (fun k : ℕ ↦ fun i j ↦ (W ^ k) i j) Filter.atTop
    (nhds fun i j ↦ meanProjMatrix ι i j)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hW_lt) ε hε
  refine ⟨K + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Real.dist_eq]
  have hsub : (W ^ (m + (K + 1)) - meanProjMatrix ι) i j =
      (W ^ (m + (K + 1))) i j - meanProjMatrix ι i j := rfl
  rw [← hsub, show m + (K + 1) = m + K + 1 by omega, mixing_pow_sub_meanProjMatrix hW_ds (m + K)]
  have hKm := hK (m + K + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hlam0 _)] at hKm
  exact ((hentry_le _ i j).trans (hspec_pow _)).trans_lt hKm

end MixingTheorems

/-! ### 2. Spectral-Bound Properties and Centralized BFGS Variational Optimality -/

section SpectralAndQuasiNewton

private lemma hasSpectralBounds_cauchy_schwarz {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} {μ γ : ℝ} (hC : HasSpectralBounds C μ γ)
    (x y : EuclideanSpace ℝ κ) :
    ⟪x, C.toEuclideanLin y⟫_ℝ ^ 2 ≤ ⟪x, C.toEuclideanLin x⟫_ℝ * ⟪y, C.toEuclideanLin y⟫_ℝ := by
  rw [hasSpectralBounds_iff] at hC
  have hsymm : C.IsSymm := hC.1
  have hselfAdj : ∀ a b : EuclideanSpace ℝ κ,
      ⟪a, C.toEuclideanLin b⟫_ℝ = ⟪C.toEuclideanLin a, b⟫_ℝ := by
    intro a b
    rw [PiLp.inner_apply, PiLp.inner_apply]
    change ∑ i, (C *ᵥ b.ofLp) i * a i = ∑ i, b i * (C *ᵥ a.ofLp) i
    simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm.apply]; ring
  have hnn : ∀ t : ℝ, 0 ≤ ⟪x + t • y, C.toEuclideanLin (x + t • y)⟫_ℝ := fun t ↦
    le_trans (mul_nonneg hC.2.1.le (sq_nonneg _)) (hC.2.2.2 (x + t • y)).1
  have hexp : ∀ t : ℝ, ⟪x + t • y, C.toEuclideanLin (x + t • y)⟫_ℝ =
      ⟪x, C.toEuclideanLin x⟫_ℝ + 2 * t * ⟪x, C.toEuclideanLin y⟫_ℝ +
        t ^ 2 * ⟪y, C.toEuclideanLin y⟫_ℝ := fun t ↦ by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, hselfAdj y x,
      real_inner_comm (C.toEuclideanLin y) x]
    simp only [RCLike.conj_to_real]; ring
  have hdisc : ∀ t : ℝ, 0 ≤ ⟪x, C.toEuclideanLin x⟫_ℝ + 2 * t * ⟪x, C.toEuclideanLin y⟫_ℝ +
      t ^ 2 * ⟪y, C.toEuclideanLin y⟫_ℝ := fun t ↦ hexp t ▸ hnn t
  by_cases hy : ⟪y, C.toEuclideanLin y⟫_ℝ = 0
  · have hy0 : ⟪x, C.toEuclideanLin y⟫_ℝ = 0 := by
      by_contra hne
      have := hdisc (-(⟪x, C.toEuclideanLin x⟫_ℝ + 1) / (2 * ⟪x, C.toEuclideanLin y⟫_ℝ))
      rw [hy, mul_zero, add_zero] at this
      have hcalc : 2 * (-(⟪x, C.toEuclideanLin x⟫_ℝ + 1) / (2 * ⟪x, C.toEuclideanLin y⟫_ℝ)) *
          ⟪x, C.toEuclideanLin y⟫_ℝ = -(⟪x, C.toEuclideanLin x⟫_ℝ + 1) := by
        field_simp [hne]
      linarith
    rw [hy0, hy]; norm_num
  · have hmin := hdisc (-⟪x, C.toEuclideanLin y⟫_ℝ / ⟪y, C.toEuclideanLin y⟫_ℝ)
    have hcalc : ⟪x, C.toEuclideanLin x⟫_ℝ +
        2 * (-⟪x, C.toEuclideanLin y⟫_ℝ / ⟪y, C.toEuclideanLin y⟫_ℝ) * ⟪x, C.toEuclideanLin y⟫_ℝ +
        (-⟪x, C.toEuclideanLin y⟫_ℝ / ⟪y, C.toEuclideanLin y⟫_ℝ) ^ 2 *
          ⟪y, C.toEuclideanLin y⟫_ℝ =
        (⟪x, C.toEuclideanLin x⟫_ℝ * ⟪y, C.toEuclideanLin y⟫_ℝ -
          ⟪x, C.toEuclideanLin y⟫_ℝ ^ 2) / ⟪y, C.toEuclideanLin y⟫_ℝ := by
      field_simp [hy]; ring
    rw [hcalc] at hmin
    have hypos : 0 < ⟪y, C.toEuclideanLin y⟫_ℝ :=
      lt_of_le_of_ne (le_trans (mul_nonneg hC.2.1.le (sq_nonneg _)) (hC.2.2.2 y).1) (Ne.symm hy)
    linarith [(div_nonneg_iff.mp hmin).resolve_right (fun h ↦ by linarith [h.2])]

/-- Any matrix satisfying `HasSpectralBounds C μ γ` is symmetric positive definite. -/
theorem HasSpectralBounds.posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} {μ γ : ℝ} (hC : HasSpectralBounds C μ γ) : C.PosDef := by
  rw [hasSpectralBounds_iff] at hC
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hC.1)
    fun v hv ↦ ?_
  rw [star_trivial]
  let u : EuclideanSpace ℝ κ := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun h ↦ hv (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
  have hquad := (hC.2.2.2 u).1
  have hinner : ⟪u, C.toEuclideanLin u⟫_ℝ = v ⬝ᵥ (C *ᵥ v) := by
    rw [PiLp.inner_apply]; simp [Matrix.toEuclideanLin, dotProduct, Matrix.mulVec, u, mul_comm]
  rw [hinner] at hquad
  exact lt_of_lt_of_le (mul_pos hC.2.1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))) hquad

/-- Euclidean operator-norm bound `‖C u‖ ≤ γ ‖u‖` from `HasSpectralBounds C μ γ`. -/
theorem HasSpectralBounds.norm_toEuclideanLin_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} {μ γ : ℝ} (hC : HasSpectralBounds C μ γ) (u : EuclideanSpace ℝ κ) :
    ‖C.toEuclideanLin u‖ ≤ γ * ‖u‖ := by
  have hcs := hasSpectralBounds_cauchy_schwarz hC
  rw [hasSpectralBounds_iff] at hC
  have hγ : 0 < γ := hC.2.1.trans_le hC.2.2.1
  have hsq : ‖C.toEuclideanLin u‖ ^ 2 ≤ (γ * ‖u‖) ^ 2 := by
    by_cases hCu : C.toEuclideanLin u = 0
    · rw [hCu, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg (γ * ‖u‖)
    · have h1 := hcs (C.toEuclideanLin u) u
      rw [real_inner_self_eq_norm_sq] at h1
      have h2 := (hC.2.2.2 (C.toEuclideanLin u)).2
      have h3 := (hC.2.2.2 u).2
      have hbound : ‖C.toEuclideanLin u‖ ^ 4 ≤ (γ * ‖C.toEuclideanLin u‖ ^ 2) * (γ * ‖u‖ ^ 2) := by
        calc ‖C.toEuclideanLin u‖ ^ 4 = (‖C.toEuclideanLin u‖ ^ 2) ^ 2 := by ring
          _ ≤ ⟪C.toEuclideanLin u, C.toEuclideanLin (C.toEuclideanLin u)⟫_ℝ *
                ⟪u, C.toEuclideanLin u⟫_ℝ := h1
          _ ≤ (γ * ‖C.toEuclideanLin u‖ ^ 2) * (γ * ‖u‖ ^ 2) :=
              mul_le_mul h2 h3 (le_trans (mul_nonneg hC.2.1.le (sq_nonneg _)) (hC.2.2.2 u).1)
                (mul_nonneg hγ.le (sq_nonneg _))
      have hpos_norm : 0 < ‖C.toEuclideanLin u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hCu)
      nlinarith
  nlinarith [norm_nonneg (C.toEuclideanLin u), mul_nonneg hγ.le (norm_nonneg u)]

/-- Spectral bounds invert cleanly: `HasSpectralBounds C μ γ` implies
`HasSpectralBounds C⁻¹ γ⁻¹ μ⁻¹`. -/
theorem HasSpectralBounds.inv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} {μ γ : ℝ} (hC : HasSpectralBounds C μ γ) :
    HasSpectralBounds C⁻¹ γ⁻¹ μ⁻¹ := by
  have hpos := hC.posDef
  have hcs_C := hasSpectralBounds_cauchy_schwarz hC
  rw [hasSpectralBounds_iff] at hC ⊢
  have hγ : 0 < γ := hC.2.1.trans_le hC.2.2.1
  have hinv_symm : C⁻¹.IsSymm := hpos.inv.isHermitian.isSymm
  have hCinv : ∀ u : EuclideanSpace ℝ κ, C.toEuclideanLin (C⁻¹.toEuclideanLin u) = u := by
    intro u
    ext i
    change (C *ᵥ (C⁻¹ *ᵥ u.ofLp)) i = u i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'),
      Matrix.one_mulVec]
  refine ⟨hinv_symm, inv_pos.mpr hγ, inv_anti₀ hC.2.1 hC.2.2.1, fun u ↦ ?_⟩
  let w : EuclideanSpace ℝ κ := C⁻¹.toEuclideanLin u
  have hCw : C.toEuclideanLin w = u := hCinv u
  have hw_le : ‖w‖ ≤ μ⁻¹ * ‖u‖ := by
    have hlo : μ * ‖w‖ ^ 2 ≤ ⟪w, u⟫_ℝ := by rw [← hCw]; exact (hC.2.2.2 w).1
    have hcs := real_inner_le_norm w u
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hC.2.1.le) (norm_nonneg _)
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have : μ * ‖w‖ ≤ ‖u‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀ hC.2.1]; linarith
  refine ⟨?_, ?_⟩
  · by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu0)
      have h1 := hcs_C u w
      rw [hCw, real_inner_self_eq_norm_sq] at h1
      have h1' : (‖u‖ ^ 2) ^ 2 ≤ ⟪u, C.toEuclideanLin u⟫_ℝ * ⟪u, w⟫_ℝ := by
        simpa only [real_inner_comm w u] using h1
      have h2 := (hC.2.2.2 u).2
      have hw_nn : 0 ≤ ⟪u, w⟫_ℝ := by
        rw [real_inner_comm]
        exact le_trans (mul_nonneg hC.2.1.le (sq_nonneg _)) (by rw [← hCw]; exact (hC.2.2.2 w).1)
      have hbound : (‖u‖ ^ 2) ^ 2 ≤ γ * ‖u‖ ^ 2 * ⟪u, w⟫_ℝ := by
        calc (‖u‖ ^ 2) ^ 2 ≤ ⟪u, C.toEuclideanLin u⟫_ℝ * ⟪u, w⟫_ℝ := h1'
          _ ≤ (γ * ‖u‖ ^ 2) * ⟪u, w⟫_ℝ := mul_le_mul_of_nonneg_right h2 hw_nn
          _ = γ * ‖u‖ ^ 2 * ⟪u, w⟫_ℝ := by ring
      have hle : ‖u‖ ^ 2 ≤ γ * ⟪u, w⟫_ℝ := by nlinarith
      change γ⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, w⟫_ℝ
      rwa [inv_mul_eq_div, div_le_iff₀' hγ]
  · calc ⟪u, w⟫_ℝ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
      _ ≤ ‖u‖ * (μ⁻¹ * ‖u‖) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
      _ = μ⁻¹ * ‖u‖ ^ 2 := by ring

open scoped Matrix.Norms.Frobenius in
/-- Variational characterization of the centralized BFGS inverse-Hessian update:
`Optimization.bfgsInvUpdate C_k s y` minimizes `‖Λ⁻¹ (C - C_k) Λ⁻ᵀ‖_F` over all symmetric
matrices `C` satisfying the secant equation `C *ᵥ y = s` whenever `(Λ * Λᵀ) *ᵥ y = s` and
`0 < y ⬝ᵥ s`. -/
theorem bfgsInvUpdate_isMinOn_weightedFrobenius {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C_k Λ C : Matrix κ κ ℝ) (s y : κ → ℝ) (hΛ : IsUnit Λ)
    (hΛ_eq : (Λ * Λᵀ) *ᵥ y = s) (hys : 0 < y ⬝ᵥ s)
    (hC_sym : C.IsSymm) (hC_sec : C *ᵥ y = s) :
    ‖Λ⁻¹ * (Optimization.bfgsInvUpdate C_k s y - C_k) * (Λᵀ)⁻¹‖ ≤
      ‖Λ⁻¹ * (C - C_k) * (Λᵀ)⁻¹‖ := by
  have hΛ_det : IsUnit Λ.det := (Matrix.isUnit_iff_isUnit_det Λ).mp hΛ
  have hΛT_det : IsUnit Λᵀ.det := by rwa [Matrix.det_transpose]
  let y_hat : κ → ℝ := Λᵀ *ᵥ y
  have hy_hat_eq : Λ⁻¹ *ᵥ s = y_hat := by
    calc Λ⁻¹ *ᵥ s = Λ⁻¹ *ᵥ ((Λ * Λᵀ) *ᵥ y) := by rw [hΛ_eq]
      _ = (Λ⁻¹ * (Λ * Λᵀ)) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = ((Λ⁻¹ * Λ) * Λᵀ) *ᵥ y := by rw [Matrix.mul_assoc]
      _ = y_hat := by rw [Matrix.nonsing_inv_mul _ hΛ_det, Matrix.one_mul]
  have hy_hat_dot : y_hat ⬝ᵥ y_hat = y ⬝ᵥ s := by
    calc y_hat ⬝ᵥ y_hat = (Λᵀ *ᵥ y) ⬝ᵥ (Λᵀ *ᵥ y) := rfl
      _ = (Λ *ᵥ (Λᵀ *ᵥ y)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = y ⬝ᵥ (Λ *ᵥ (Λᵀ *ᵥ y)) := dotProduct_comm _ _
      _ = y ⬝ᵥ s := by rw [Matrix.mulVec_mulVec, hΛ_eq]
  let ρ : ℝ := 1 / (y ⬝ᵥ s)
  let P : Matrix κ κ ℝ := ρ • Matrix.vecMulVec y_hat y_hat
  have hP_sym : Pᵀ = P := by
    ext i j
    simp only [P, Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      mul_comm]
  have hP_idem : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hsum : ∑ k : κ, ρ * (y_hat i * y_hat k) * (ρ * (y_hat k * y_hat j)) =
        ρ ^ 2 * (y_hat ⬝ᵥ y_hat) * (y_hat i * y_hat j) := by
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, hy_hat_dot]
    dsimp only [ρ]
    field_simp [hys.ne']
  let X_k : Matrix κ κ ℝ := Λ⁻¹ * C_k * (Λᵀ)⁻¹
  let X : Matrix κ κ ℝ := Λ⁻¹ * C * (Λᵀ)⁻¹
  let X_star : Matrix κ κ ℝ := (1 - P) * X_k * (1 - P) + P
  have hrow : s ᵥ* (Λᵀ)⁻¹ = y_hat := by
    have hT : (((Λᵀ)⁻¹)ᵀ *ᵥ s) = y_hat := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]; exact hy_hat_eq
    rwa [← Matrix.vecMul_transpose, Matrix.transpose_transpose] at hT
  have hleft_id : Λ⁻¹ * (1 - ρ • Matrix.vecMulVec s y) * Λ = 1 - P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hΛ_det,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      hy_hat_eq, ← Matrix.mulVec_transpose]
  have hright_id : Λᵀ * (1 - ρ • Matrix.vecMulVec y s) * (Λᵀ)⁻¹ = 1 - P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hΛT_det,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hrow]
  have hP_term : Λ⁻¹ * (ρ • Matrix.vecMulVec s s) * (Λᵀ)⁻¹ = P := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      hy_hat_eq, hrow]
  have hXstar_eq : Λ⁻¹ * (Optimization.bfgsInvUpdate C_k s y - C_k) * (Λᵀ)⁻¹ = X_star - X_k := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Optimization.bfgsInvUpdate_def,
      Matrix.mul_add, Matrix.add_mul, hP_term]
    have hquad : Λ⁻¹ * ((1 - ρ • Matrix.vecMulVec s y) * C_k * (1 - ρ • Matrix.vecMulVec y s)) *
        (Λᵀ)⁻¹ = (1 - P) * X_k * (1 - P) := by
      calc Λ⁻¹ * ((1 - ρ • Matrix.vecMulVec s y) * C_k * (1 - ρ • Matrix.vecMulVec y s)) *
            (Λᵀ)⁻¹
          = (Λ⁻¹ * (1 - ρ • Matrix.vecMulVec s y) * Λ) * (Λ⁻¹ * C_k * (Λᵀ)⁻¹) *
              (Λᵀ * (1 - ρ • Matrix.vecMulVec y s) * (Λᵀ)⁻¹) := by
            simp only [Matrix.mul_assoc]
            congr 1; congr 1
            rw [← Matrix.mul_assoc Λ _ _, Matrix.mul_nonsing_inv _ hΛ_det, Matrix.one_mul]
            rw [← Matrix.mul_assoc (Λᵀ)⁻¹ _ _, Matrix.nonsing_inv_mul _ hΛT_det, Matrix.one_mul]
        _ = (1 - P) * X_k * (1 - P) := by rw [hleft_id, hright_id]
    rw [hquad]
  have hX_eq : Λ⁻¹ * (C - C_k) * (Λᵀ)⁻¹ = X - X_k := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hX_sec : X *ᵥ y_hat = y_hat := by
    calc X *ᵥ y_hat = (Λ⁻¹ * C * (Λᵀ)⁻¹) *ᵥ (Λᵀ *ᵥ y) := rfl
      _ = (Λ⁻¹ * C) *ᵥ (((Λᵀ)⁻¹ * Λᵀ) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Λ⁻¹ *ᵥ (C *ᵥ y) := by
          rw [Matrix.nonsing_inv_mul _ hΛT_det, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      _ = y_hat := by rw [hC_sec, hy_hat_eq]
  have hX_sym : Xᵀ = X := by
    dsimp only [X]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hC_sym.eq, Matrix.mul_assoc]
  have hXP : X * P = P := by
    simp only [P, Matrix.mul_smul, Matrix.mul_vecMulVec, hX_sec]
  have hPX : P * X = P := by
    have hT := congrArg Matrix.transpose hXP
    rw [Matrix.transpose_mul, hP_sym, hX_sym] at hT
    exact hT
  have h1mP_P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP_idem, sub_self]
  have hP_1mP : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  have hXstarP : X_star * P = P := by
    dsimp only [X_star]
    rw [Matrix.add_mul, Matrix.mul_assoc _ (1 - P) P, h1mP_P, Matrix.mul_zero, zero_add, hP_idem]
  have hPXstar : P * X_star = P := by
    dsimp only [X_star]
    rw [Matrix.mul_add, ← Matrix.mul_assoc P ((1 - P) * X_k) (1 - P),
      ← Matrix.mul_assoc P (1 - P) X_k, hP_1mP, Matrix.zero_mul, Matrix.zero_mul, zero_add,
      hP_idem]
  have hP_diff : P * (X - X_star) = 0 := by rw [Matrix.mul_sub, hPX, hPXstar, sub_self]
  have hdiff_P : (X - X_star) * P = 0 := by rw [Matrix.sub_mul, hXP, hXstarP, sub_self]
  have hstep_eq : X_star - X_k = P - P * X_k - X_k * P + P * X_k * P := by
    dsimp only [X_star]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_sub, Matrix.mul_one]
    abel
  have hstep_T : (X_star - X_k)ᵀ = P - X_kᵀ * P - P * X_kᵀ + P * X_kᵀ * P := by
    rw [hstep_eq]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hP_sym,
      Matrix.mul_assoc]
  have hinner0 : ⟪X_star - X_k, X - X_star⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    have ht1 : (X_star - X_k)ᵀ * (X - X_star) =
        P * (X - X_star) - X_kᵀ * (P * (X - X_star)) - P * (X_kᵀ * (X - X_star)) +
          P * (X_kᵀ * (P * (X - X_star))) := by
      rw [hstep_T]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
    rw [ht1, hP_diff, Matrix.mul_zero, Matrix.mul_zero, sub_zero, add_zero, zero_sub,
      Matrix.trace_neg, Matrix.trace_mul_comm P (X_kᵀ * (X - X_star)), Matrix.mul_assoc X_kᵀ,
      hdiff_P, Matrix.mul_zero, Matrix.trace_zero, neg_zero]
  have hsq_le : ‖X_star - X_k‖ ^ 2 ≤ ‖X - X_k‖ ^ 2 := by
    have hsplit : X - X_k = (X_star - X_k) + (X - X_star) := by abel
    rw [hsplit, norm_add_sq_real, hinner0, mul_zero, add_zero]
    linarith [sq_nonneg ‖X - X_star‖]
  rw [hXstar_eq, hX_eq]
  nlinarith [norm_nonneg (X_star - X_k), norm_nonneg (X - X_k)]

/-- Equivalence between the matrix-level DQN recurrence and the per-agent neighborhood updates
over the closed neighborhood `insert i (G.neighborFinset i)` when `W` is compatible with `G`. -/
theorem isDQNSequence_iff_agentwise {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (G : SimpleGraph ι) [DecidableRel G.Adj] (W : Matrix ι ι ℝ)
    (hcomp : IsCompatibleMixing G W)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v z d : ℕ → AgentState ι κ) (C : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsDQNSequence W g x v z d C α ↔
      (∀ i, v 0 i = g i (x 0 i)) ∧
      (∀ i, z 0 i = ∑ j ∈ insert i (G.neighborFinset i), W i j • d 0 j) ∧
      (∀ k i, d k i = -(C k i).toEuclideanLin (v k i)) ∧
      (∀ k i, x (k + 1) i = ∑ j ∈ insert i (G.neighborFinset i),
        W i j • (x k j + α k j • z k j)) ∧
      (∀ k i, v (k + 1) i = ∑ j ∈ insert i (G.neighborFinset i),
        W i j • (v k j + g j (x (k + 1) j) - g j (x k j))) ∧
      (∀ k i, z (k + 1) i = ∑ j ∈ insert i (G.neighborFinset i),
        W i j • d (k + 1) j) := by
  have hsum_filt : ∀ (u : ι → EuclideanSpace ℝ κ) (i : ι),
      (∑ j : ι, W i j • u j) =
        ∑ j ∈ insert i (G.neighborFinset i), W i j • u j := by
    intro u i
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hj
    rw [(isCompatibleMixing_iff G W).mp hcomp i j hj.1 hj.2, zero_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isDQNSequence_iff] at h
    rcases h with ⟨hv0, hz0, hd, hx, hv, hz⟩
    refine ⟨fun i ↦ by rw [hv0, jointGrad_apply],
      fun i ↦ by rw [hz0, kronIdMap_apply, hsum_filt],
      hd,
      fun k i ↦ by
        rw [hx k, kronIdMap_apply, hsum_filt]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.add_apply, scaleAgents_apply],
      fun k i ↦ by
        rw [hv k, kronIdMap_apply, hsum_filt]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [PiLp.sub_apply, PiLp.add_apply, jointGrad_apply, jointGrad_apply],
      fun k i ↦ by rw [hz k, kronIdMap_apply, hsum_filt]⟩
  · rcases h with ⟨hv0, hz0, hd, hx, hv, hz⟩
    rw [isDQNSequence_iff]
    refine ⟨by ext i r; simp [hv0 i, jointGrad_apply],
      by ext i r; rw [kronIdMap_apply, hsum_filt, hz0 i],
      hd,
      fun k ↦ by
        ext i r
        rw [hx k i, kronIdMap_apply, hsum_filt]
        simp only [PiLp.add_apply, scaleAgents_apply],
      fun k ↦ by
        ext i r
        rw [hv k i, kronIdMap_apply, hsum_filt]
        simp only [PiLp.sub_apply, PiLp.add_apply, jointGrad_apply],
      fun k ↦ by ext i r; rw [hz k i, kronIdMap_apply, hsum_filt]⟩

end SpectralAndQuasiNewton

end

end Papers.arxiv_2402_06778
