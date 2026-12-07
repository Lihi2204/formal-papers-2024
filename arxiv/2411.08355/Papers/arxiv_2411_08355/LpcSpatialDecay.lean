module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v2),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.LpcSuboptimality

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `N`-Independent Spatial Perturbation Decay for `LPC(k, r)`

This module establishes `N`-independent exponential spatial perturbation decay for Local
Predictive Control `IsLpcSeq` in the strict sub-diameter regime `r < diam(G)`, complementing the
fixed-graph Corollary 3.7 comparison in `Papers.arxiv_2411_08355.LpcSuboptimality`.

## Main declarations

* `lpcSpatialDecayFactor`, `lpcSpatialDecayFactor_def`, `lpcSpatialDecayFactor_nonneg`,
  `tendsto_lpcSpatialDecayFactor_mul_linear`: `N`-independent spatial perturbation decay factor and
  its convergence to `0` even after multiplying by `2 * r + 1`.
* `lpc_spatial_decay_per_agent`: per-agent exponential spatial perturbation decay comparing an
  `LPC(k, r)` window minimizer (`2 ≤ r`) with the full-graph `MPC(k)` window minimizer starting
  from the same previous action.
* `lpc_spatial_decay_sum`: summed spatial perturbation decay over all `N` agents under a uniform
  `r`-hop neighborhood cardinality bound `(rHopBall G r j).card ≤ B`.
  (Uniform-in-`N` and sub-diameter competitive-ratio bounds are derived in
  `Papers.arxiv_2411_08355.LpcSubdiameterCr`.)

## Source correspondence

From `main.tex` (`arXiv:2411.08355v2`):

* Section 4 (`main.tex:300, 308-310`, Corollary 4.1):
  `N`-independent sub-diameter spatial perturbation decay analysis strengthening the fixed-graph
  comparison in `LpcSuboptimality.lean`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

section SpatialDecay

/-- `N`-independent spatial perturbation decay factor governing `LPC(k, r)` truncation error
across `r`-hop balls: `0` when `β * l * Δ = 0`, and
`(8 * β * l * Δ / μ ^ 2) * (1 / (1 + √(4 * μ / (β * l * Δ)))) ^ (r - 2)` otherwise. -/
def lpcSpatialDecayFactor (μ β l : ℝ) (Δ r : ℕ) : ℝ :=
  if β * l * (Δ : ℝ) = 0 then 0
  else (8 * β * l * (Δ : ℝ) / μ ^ 2) *
    (1 / (1 + Real.sqrt (4 * μ / (β * l * (Δ : ℝ))))) ^ (r - 2)

/-- Definitional unfolding of `lpcSpatialDecayFactor`. -/
theorem lpcSpatialDecayFactor_def (μ β l : ℝ) (Δ r : ℕ) :
    lpcSpatialDecayFactor μ β l Δ r =
      if β * l * (Δ : ℝ) = 0 then 0
      else (8 * β * l * (Δ : ℝ) / μ ^ 2) *
        (1 / (1 + Real.sqrt (4 * μ / (β * l * (Δ : ℝ))))) ^ (r - 2) := by rfl

/-- Nonnegativity of `lpcSpatialDecayFactor` for `0 < μ`, `0 ≤ β`, and `0 ≤ l`. -/
theorem lpcSpatialDecayFactor_nonneg {μ β l : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β) (hl : 0 ≤ l)
    (Δ r : ℕ) : 0 ≤ lpcSpatialDecayFactor μ β l Δ r := by
  rw [lpcSpatialDecayFactor_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- As `r → ∞`, `(2 * r + 1) * lpcSpatialDecayFactor μ β l Δ r → 0` for any fixed
`0 < μ`, `0 ≤ β`, `0 ≤ l`, `Δ : ℕ` (uniformly in graph size `N`). -/
theorem tendsto_lpcSpatialDecayFactor_mul_linear {μ β l : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hl : 0 ≤ l) (Δ : ℕ) :
    Tendsto (fun r : ℕ ↦ lpcSpatialDecayFactor μ β l Δ r * (2 * (r : ℝ) + 1)) atTop (𝓝 0) := by
  by_cases hc : β * l * (Δ : ℝ) = 0
  · simp only [lpcSpatialDecayFactor_def, hc, ↓reduceIte, zero_mul, tendsto_const_nhds]
  · have hc_pos : 0 < β * l * (Δ : ℝ) :=
      lt_of_le_of_ne (mul_nonneg (mul_nonneg hβ hl) (Nat.cast_nonneg Δ)) (Ne.symm hc)
    let ε : ℝ := Real.sqrt (4 * μ / (β * l * (Δ : ℝ)))
    have hε_pos : 0 < ε := Real.sqrt_pos.2 (div_pos (by linarith) hc_pos)
    let θ : ℝ := 1 / (1 + ε)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hlim1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * θ ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hθ0 hθ1
    have hlim2 : Tendsto (fun n : ℕ ↦ θ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
    have hlin : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 5) * θ ^ n)) atTop (𝓝 0) := by
      have h2 := (hlim1.const_mul 2).add (hlim2.const_mul 5)
      rw [mul_zero, mul_zero, add_zero] at h2
      refine h2.congr fun n ↦ by ring
    have hshift : Tendsto (fun r : ℕ ↦ (2 * ((r - 2 : ℕ) : ℝ) + 5) * θ ^ (r - 2))
        atTop (𝓝 0) := by
      refine hlin.comp ?_
      rw [tendsto_atTop_atTop]
      exact fun b ↦ ⟨b + 2, fun n hn ↦ by omega⟩
    have hscaled := hshift.const_mul (8 * β * l * (Δ : ℝ) / μ ^ 2)
    rw [mul_zero] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hrc : (2 * ((r - 2 : ℕ) : ℝ) + 5) = 2 * (r : ℝ) + 1 := by
      rw [Nat.cast_sub hr]; ring
    simp only [lpcSpatialDecayFactor_def, hc, ↓reduceIte]
    change (8 * β * l * (Δ : ℝ) / μ ^ 2) * ((2 * ((r - 2 : ℕ) : ℝ) + 5) * θ ^ (r - 2)) =
      (8 * β * l * (Δ : ℝ) / μ ^ 2) * θ ^ (r - 2) * (2 * (r : ℝ) + 1)
    rw [hrc]; ring

private lemma weighted_edge_inner_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab1 : a ≤ (1 + ε) * b) (hab2 : b ≤ (1 + ε) * a) (U V : H) :
    -(ε ^ 2 / 8) * (a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2) ≤ a * ⟪U - V, U⟫_ℝ + b * ⟪V - U, V⟫_ℝ := by
  have hid : a * ⟪U - V, U⟫_ℝ + b * ⟪V - U, V⟫_ℝ =
      a * ‖U‖ ^ 2 - (a + b) * ⟪U, V⟫_ℝ + b * ‖V‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm V U]
    ring
  have hcs : ⟪U, V⟫_ℝ ≤ ‖U‖ * ‖V‖ := real_inner_le_norm U V
  have hdiff_sq : (a - b) ^ 2 ≤ ε ^ 2 * (a * b) := by
    rcases le_or_gt a b with hab | hba
    · have h1 : 0 ≤ b - a := sub_nonneg.2 hab
      have h2 : b - a ≤ ε * a := by linarith
      have h3 : (b - a) ^ 2 ≤ (ε * a) ^ 2 := pow_le_pow_left₀ h1 h2 2
      have h4 : a ^ 2 ≤ a * b := by nlinarith
      nlinarith [sq_nonneg ε]
    · have h1 : 0 ≤ a - b := sub_nonneg.2 hba.le
      have h2 : a - b ≤ ε * b := by linarith
      have h3 : (a - b) ^ 2 ≤ (ε * b) ^ 2 := pow_le_pow_left₀ h1 h2 2
      have h4 : b ^ 2 ≤ a * b := by nlinarith
      nlinarith [sq_nonneg ε]
  have hdisc : (a + b) ^ 2 ≤ 4 * a * b * (1 + ε ^ 2 / 8) ^ 2 := by
    have h4 : 4 * a * b * (1 + ε ^ 2 / 8) ^ 2 - (a + b) ^ 2 =
        (ε ^ 2 * (a * b) - (a - b) ^ 2) + (a * b * ε ^ 4 / 16) := by ring
    have h5 : 0 ≤ a * b * ε ^ 4 / 16 := by positivity
    linarith
  have hquad : 0 ≤ a * (1 + ε ^ 2 / 8) * ‖U‖ ^ 2 - (a + b) * (‖U‖ * ‖V‖) +
      b * (1 + ε ^ 2 / 8) * ‖V‖ ^ 2 := by
    have ha1 : 0 < 4 * a * (1 + ε ^ 2 / 8) := by positivity
    have hmul : 4 * a * (1 + ε ^ 2 / 8) * (a * (1 + ε ^ 2 / 8) * ‖U‖ ^ 2 -
          (a + b) * (‖U‖ * ‖V‖) + b * (1 + ε ^ 2 / 8) * ‖V‖ ^ 2) =
        (2 * a * (1 + ε ^ 2 / 8) * ‖U‖ - (a + b) * ‖V‖) ^ 2 +
          (4 * a * b * (1 + ε ^ 2 / 8) ^ 2 - (a + b) ^ 2) * ‖V‖ ^ 2 := by ring
    have hrhs : 0 ≤ (2 * a * (1 + ε ^ 2 / 8) * ‖U‖ - (a + b) * ‖V‖) ^ 2 +
        (4 * a * b * (1 + ε ^ 2 / 8) ^ 2 - (a + b) ^ 2) * ‖V‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right (hmul ▸ hrhs) ha1
  have hab_nn : 0 ≤ a + b := (add_pos ha hb).le
  have hinner_bd : -(a + b) * (‖U‖ * ‖V‖) ≤ -(a + b) * ⟪U, V⟫_ℝ := by nlinarith
  linarith

private lemma boundary_edge_inner_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U V : H) : -(1 / 2 : ℝ) * ‖V‖ ^ 2 ≤ ⟪U - V, U⟫_ℝ := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
  have hcs : ⟪U, V⟫_ℝ ≤ ‖U‖ * ‖V‖ := real_inner_le_norm U V
  nlinarith [sq_nonneg (‖U‖ - ‖V‖), sq_nonneg ‖U‖]

private lemma sum_edges_vertex_le_maxDeg {N : ℕ} {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {src tgt : E → Fin N}
    (hG : G.IsGraphOrientation src tgt) {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ e : E, (g (src e) + g (tgt e)) ≤ (G.maxDegree : ℝ) * ∑ i : Fin N, g i := by
  let S : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  let S₁ : Finset (Fin N × Fin N) := S.filter fun p ↦ ∃ e : E, src e = p.1 ∧ tgt e = p.2
  let S₂ : Finset (Fin N × Fin N) := S.filter fun p ↦ ¬ ∃ e : E, src e = p.1 ∧ tgt e = p.2
  have hsplit : ∑ p ∈ S, g p.1 = (∑ p ∈ S₁, g p.1) + ∑ p ∈ S₂, g p.1 :=
    (Finset.sum_filter_add_sum_filter_not S (fun p ↦ ∃ e : E, src e = p.1 ∧ tgt e = p.2)
      (fun p ↦ g p.1)).symm
  have hsum1 : ∑ e : E, g (src e) = ∑ p ∈ S₁, g p.1 := by
    refine Finset.sum_bij (fun e _ ↦ (src e, tgt e)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e _
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hG.adj e⟩, ⟨e, rfl, rfl⟩⟩
    · intro e₁ _ e₂ _ heq
      exact hG.eq_of_src_eq_and_tgt_eq (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · intro p hp
      obtain ⟨_, ⟨e, hs, ht⟩⟩ := Finset.mem_filter.1 hp
      exact ⟨e, Finset.mem_univ e, Prod.ext hs ht⟩
  have hsum2 : ∑ e : E, g (tgt e) = ∑ p ∈ S₂, g p.1 := by
    refine Finset.sum_bij (fun e _ ↦ (tgt e, src e)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hG.adj e).symm⟩, ?_⟩
      rintro ⟨e', hs, ht⟩
      exact hG.false_of_src_eq_tgt_and_tgt_eq_src hs ht
    · intro e₁ _ e₂ _ heq
      exact hG.eq_of_src_eq_and_tgt_eq (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      obtain ⟨hpS, hpnot⟩ := Finset.mem_filter.1 hp
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.1 hpS).2
      obtain ⟨e, he, _⟩ := hG.existsUnique_edge hadj
      rcases Sym2.eq_iff.1 he with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exfalso; exact hpnot ⟨e, hs, ht⟩
      · exact ⟨e, Finset.mem_univ e, Prod.ext ht hs⟩
  have hS_eq : ∑ p ∈ S, g p.1 = ∑ i : Fin N, (G.degree i : ℝ) * g i := by
    have hprod : ∑ p ∈ S, g p.1 = ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, g i := by
      dsimp only [S]
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp [G.mem_neighborFinset]
    rw [hprod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have he_eq : ∑ e : E, (g (src e) + g (tgt e)) = ∑ i : Fin N, (G.degree i : ℝ) * g i := by
    rw [Finset.sum_add_distrib, hsum1, hsum2, ← hsplit, hS_eq]
  rw [he_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (G.degree_le_maxDegree i)) (hg i)

private lemma dist_add_one_of_adj {N : ℕ} {G : SimpleGraph (Fin N)} {i u v : Fin N}
    (hu : G.Reachable i u) (huv : G.Adj u v) :
    G.Reachable i v ∧ G.dist i v ≤ G.dist i u + 1 := by
  refine ⟨hu.trans huv.reachable, ?_⟩
  obtain ⟨p, hp⟩ := hu.exists_walk_length_eq_dist
  have hlen := SimpleGraph.dist_le (p.append huv.toWalk)
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil, hp] at hlen
  exact hlen

private lemma hasDerivAt_f_line {d : ℕ} {Lf : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : TauCeti.HasLipschitzGrad Lf g (gradient g))
    (a b : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ g (a + s • b)) ⟪gradient g a, b⟫_ℝ 0 := by
  have hp : HasDerivAt (fun s : ℝ ↦ a + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hf' : HasFDerivAt g (innerSL ℝ (gradient g a)) (a + (0 : ℝ) • b) := by
    simpa using hg_sm.hasFDerivAt a
  refine (hf'.comp (0 : ℝ) hp.hasFDerivAt).hasDerivAt.congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply]

private lemma hasDerivAt_half_norm_sq_line {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖a + s • b‖ ^ 2) ⟪a, b⟫_ℝ 0 := by
  have hd := (hasFDerivAt_id (a + (0 : ℝ) • b)).norm_sq
  have hp : HasDerivAt (fun s : ℝ ↦ a + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  refine ((hd.comp (0 : ℝ) hp.hasFDerivAt).const_mul (1 / 2 : ℝ)).hasDerivAt.congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply]

private lemma hasDerivAt_lpcWindowObj_line {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {Lf : ℝ}
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) (r : ℕ)
    (i : Fin N) (t : Fin T) (k : ℕ) (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y w : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ lpcWindowObj G f A src tgt β r i t k prevX
        (fun τ j ↦ y τ j + s • w τ j))
      (∑ τ : Fin (min k (T - t.val)),
        ((∑ j ∈ rHopBall G (r - 1) i,
            ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (y τ j), w τ j⟫_ℝ) +
          β * ∑ e ∈ Finset.univ.filter
              (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
              (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ +
          ∑ j ∈ rHopBall G r i,
            ⟪y τ j - prevAction y prevX τ j,
              w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ)) 0 := by
  let yLine : ℝ → Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun s τ j ↦ y τ j + s • w τ j
  have hprev_line : ∀ s τ j,
      prevAction (yLine s) prevX τ j =
        prevAction y prevX τ j +
          s • prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j := by
    intro s τ j
    by_cases hτ0 : τ.val = 0
    · simp [prevAction_def, hτ0, smul_zero, add_zero]
    · simp [prevAction_def, hτ0, yLine]
  have hstep : ∀ τ : Fin (min k (T - t.val)),
      HasDerivAt (fun s : ℝ ↦
        (∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (yLine s τ j)) +
          (β / 2) * ∑ e ∈ Finset.univ.filter
              (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
              ‖(A e).toEuclideanLin (yLine s τ (src e)) -
                (A e).toEuclideanLin (yLine s τ (tgt e))‖ ^ 2 +
          ∑ j ∈ rHopBall G r i, (1 / 2 : ℝ) * ‖yLine s τ j - prevAction (yLine s) prevX τ j‖ ^ 2)
        ((∑ j ∈ rHopBall G (r - 1) i,
            ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (y τ j), w τ j⟫_ℝ) +
          β * ∑ e ∈ Finset.univ.filter
              (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
              (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ +
          ∑ j ∈ rHopBall G r i,
            ⟪y τ j - prevAction y prevX τ j,
              w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ) 0 := fun τ ↦ by
    have hhit := HasDerivAt.fun_sum fun j (_ : j ∈ rHopBall G (r - 1) i) ↦
      hasDerivAt_f_line (hf_sm ⟨t.val + τ.val, by omega⟩ j) (y τ j) (w τ j)
    have hed_e : ∀ e : E, HasDerivAt (fun s : ℝ ↦
        (1 / 2 : ℝ) * ‖(A e).toEuclideanLin (yLine s τ (src e)) -
          (A e).toEuclideanLin (yLine s τ (tgt e))‖ ^ 2)
        ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ 0 := fun e ↦ by
      have hid : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖(A e).toEuclideanLin (yLine s τ (src e)) -
            (A e).toEuclideanLin (yLine s τ (tgt e))‖ ^ 2) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * ‖(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)) +
            s • (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))‖ ^ 2 := by
        funext s
        have hlin : (A e).toEuclideanLin (yLine s τ (src e)) -
            (A e).toEuclideanLin (yLine s τ (tgt e)) =
            (A e).toEuclideanLin (y τ (src e) - y τ (tgt e)) +
              s • (A e).toEuclideanLin (w τ (src e) - w τ (tgt e)) := by
          simp only [yLine, map_sub, map_add, map_smul]; rw [smul_sub]; abel
        rw [hlin]
      rw [hid]
      exact hasDerivAt_half_norm_sq_line _ _
    have hed_sum := (HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ.filter
        (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i)) ↦ hed_e e).const_mul β
    have hed : HasDerivAt (fun s : ℝ ↦ (β / 2) * ∑ e ∈ Finset.univ.filter
        (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
        ‖(A e).toEuclideanLin (yLine s τ (src e)) - (A e).toEuclideanLin (yLine s τ (tgt e))‖ ^ 2)
        (β * ∑ e ∈ Finset.univ.filter
            (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
          ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ) 0 := by
      convert hed_sum using 1
      funext s; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    have hsw_j : ∀ j : Fin N, HasDerivAt (fun s : ℝ ↦
        (1 / 2 : ℝ) * ‖yLine s τ j - prevAction (yLine s) prevX τ j‖ ^ 2)
        ⟪y τ j - prevAction y prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ 0 := fun j ↦ by
      have hid : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖yLine s τ j - prevAction (yLine s) prevX τ j‖ ^ 2) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * ‖(y τ j - prevAction y prevX τ j) +
            s • (w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j)‖ ^ 2 := by
        funext s; rw [hprev_line s τ j]
        have hvec : (y τ j + s • w τ j) -
            (prevAction y prevX τ j +
              s • prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j) =
            (y τ j - prevAction y prevX τ j) +
              s • (w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j) := by
          rw [smul_sub]; abel
        simp only [yLine, hvec]
      rw [hid]
      exact hasDerivAt_half_norm_sq_line _ _
    have hsw := HasDerivAt.fun_sum fun j (_ : j ∈ rHopBall G r i) ↦ hsw_j j
    exact (hhit.add hed).add hsw
  have htot := HasDerivAt.fun_sum fun τ (_ : τ ∈ Finset.univ) ↦ hstep τ
  simpa only [lpcWindowObj_def] using htot

private lemma hasDerivAt_mpcWindowObj_line {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {Lf : ℝ}
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (t : Fin T) (k : ℕ) (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y w : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ mpcWindowObj f A src tgt β t k prevX (fun τ j ↦ y τ j + s • w τ j))
      (∑ τ : Fin (min k (T - t.val)),
        ((∑ j : Fin N, ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (y τ j), w τ j⟫_ℝ) +
          β * ∑ e : E, ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ +
          ∑ j : Fin N, ⟪y τ j - prevAction y prevX τ j,
            w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ)) 0 := by
  let yLine : ℝ → Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun s τ j ↦ y τ j + s • w τ j
  have hprev_line : ∀ s τ j,
      prevAction (yLine s) prevX τ j =
        prevAction y prevX τ j +
          s • prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j := by
    intro s τ j
    by_cases hτ0 : τ.val = 0
    · simp [prevAction_def, hτ0, smul_zero, add_zero]
    · simp [prevAction_def, hτ0, yLine]
  have hstep : ∀ τ : Fin (min k (T - t.val)),
      HasDerivAt (fun s : ℝ ↦
        roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (yLine s τ) +
          roundSwitchingCost (prevAction (yLine s) prevX τ) (yLine s τ))
        ((∑ j : Fin N, ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (y τ j), w τ j⟫_ℝ) +
          β * ∑ e : E, ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ +
          ∑ j : Fin N, ⟪y τ j - prevAction y prevX τ j,
            w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ) 0 := fun τ ↦ by
    have hhit := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      hasDerivAt_f_line (hf_sm ⟨t.val + τ.val, by omega⟩ j) (y τ j) (w τ j)
    have hed_e : ∀ e : E, HasDerivAt (fun s : ℝ ↦
        (1 / 2 : ℝ) * ‖(A e).toEuclideanLin (yLine s τ (src e)) -
          (A e).toEuclideanLin (yLine s τ (tgt e))‖ ^ 2)
        ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ 0 := fun e ↦ by
      have hid : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖(A e).toEuclideanLin (yLine s τ (src e)) -
            (A e).toEuclideanLin (yLine s τ (tgt e))‖ ^ 2) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * ‖(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)) +
            s • (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))‖ ^ 2 := by
        funext s
        have hlin : (A e).toEuclideanLin (yLine s τ (src e)) -
            (A e).toEuclideanLin (yLine s τ (tgt e)) =
            (A e).toEuclideanLin (y τ (src e) - y τ (tgt e)) +
              s • (A e).toEuclideanLin (w τ (src e) - w τ (tgt e)) := by
          simp only [yLine, map_sub, map_add, map_smul]; rw [smul_sub]; abel
        rw [hlin]
      rw [hid]
      exact hasDerivAt_half_norm_sq_line _ _
    have hed_sum := (HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) ↦ hed_e e).const_mul β
    have hed : HasDerivAt (fun s : ℝ ↦ roundDissimCost A src tgt β (yLine s τ))
        (β * ∑ e : E, ⟪(A e).toEuclideanLin (y τ (src e) - y τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ) 0 := by
      convert hed_sum using 1
      funext s; rw [roundDissimCost_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    have hsw_j : ∀ j : Fin N, HasDerivAt (fun s : ℝ ↦
        (1 / 2 : ℝ) * ‖yLine s τ j - prevAction (yLine s) prevX τ j‖ ^ 2)
        ⟪y τ j - prevAction y prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ 0 := fun j ↦ by
      have hid : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖yLine s τ j - prevAction (yLine s) prevX τ j‖ ^ 2) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * ‖(y τ j - prevAction y prevX τ j) +
            s • (w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j)‖ ^ 2 := by
        funext s; rw [hprev_line s τ j]
        have hvec : (y τ j + s • w τ j) -
            (prevAction y prevX τ j +
              s • prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j) =
            (y τ j - prevAction y prevX τ j) +
              s • (w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j) := by
          rw [smul_sub]; abel
        simp only [yLine, hvec]
      rw [hid]
      exact hasDerivAt_half_norm_sq_line _ _
    have hsw := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hsw_j j
    have htot_r := (hhit.add hed).add hsw
    convert htot_r using 1
    funext s; rw [roundHittingPlusDissim_def, roundSwitchingCost_def]; rfl
  have htot := HasDerivAt.fun_sum fun τ (_ : τ ∈ Finset.univ) ↦ hstep τ
  simpa only [mpcWindowObj_def] using htot

private lemma lpc_spatial_decay_dissim_lb {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (hG : G.IsGraphOrientation src tgt) {m l : ℝ} (hl : 0 ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {β ε θ : ℝ} (hβ : 0 ≤ β) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (h1ε : (1 + ε) * θ = 1)
    {r : ℕ} (hr : 2 ≤ r) (i : Fin N) (t : Fin T) (k : ℕ)
    (δ : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    -((ε ^ 2 / 8) * β * l * (G.maxDegree : ℝ) *
          ∑ u ∈ rHopBall G (r - 2) i,
            θ ^ (G.dist i u) * ∑ τ : Fin (min k (T - t.val)), ‖δ τ u‖ ^ 2 +
        (1 / 2 : ℝ) * β * l * (G.maxDegree : ℝ) * θ ^ (r - 2) *
          ∑ v ∈ rHopBall G (r - 1) i, ∑ τ : Fin (min k (T - t.val)), ‖δ τ v‖ ^ 2) ≤
      β * ∑ τ : Fin (min k (T - t.val)), ∑ e : E,
        ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
          (A e).toEuclideanLin
            ((if src e ∈ rHopBall G (r - 2) i then (θ ^ G.dist i (src e)) • δ τ (src e)
              else 0) -
             (if tgt e ∈ rHopBall G (r - 2) i then (θ ^ G.dist i (tgt e)) • δ τ (tgt e)
              else 0))⟫_ℝ := by
  let B2 := rHopBall G (r - 2) i
  let B1 := rHopBall G (r - 1) i
  let w : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun τ j ↦ if j ∈ B2 then (θ ^ G.dist i j) • δ τ j else 0
  let sumSq : Fin N → ℝ := fun u ↦ ∑ τ : Fin (min k (T - t.val)), ‖δ τ u‖ ^ 2
  change -((ε ^ 2 / 8) * β * l * (G.maxDegree : ℝ) * ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u +
      (1 / 2 : ℝ) * β * l * (G.maxDegree : ℝ) * θ ^ (r - 2) * ∑ v ∈ B1, sumSq v) ≤
    β * ∑ τ : Fin (min k (T - t.val)), ∑ e : E,
      ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
        (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ
  have hB2_sub_B1 : B2 ⊆ B1 := rHopBall_mono G (by omega) i
  have hsumSq_nn : ∀ u, 0 ≤ sumSq u := fun u ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let intG : Fin N → ℝ := fun u ↦ if u ∈ B2 then θ ^ (G.dist i u) * sumSq u else 0
  let bdrG : Fin N → ℝ := fun v ↦ if v ∈ B1 then sumSq v else 0
  have hint_edge : ∀ e : E,
      -(ε ^ 2 / 8) * l * (intG (src e) + intG (tgt e)) -
        (1 / 2 : ℝ) * l * θ ^ (r - 2) * (bdrG (src e) + bdrG (tgt e)) ≤
      ∑ τ : Fin (min k (T - t.val)),
        ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := fun e ↦ by
    by_cases hs2 : src e ∈ B2 <;> by_cases ht2 : tgt e ∈ B2
    · have hs1 : G.Reachable i (src e) := (mem_rHopBall.1 hs2).1
      have ht1 : G.Reachable i (tgt e) := (mem_rHopBall.1 ht2).1
      have hd_st : G.dist i (tgt e) ≤ G.dist i (src e) + 1 :=
        (dist_add_one_of_adj hs1 (hG.adj e)).2
      have hd_ts : G.dist i (src e) ≤ G.dist i (tgt e) + 1 :=
        (dist_add_one_of_adj ht1 (hG.adj e).symm).2
      let a : ℝ := θ ^ G.dist i (src e)
      let b : ℝ := θ ^ G.dist i (tgt e)
      have ha_pos : 0 < a := pow_pos hθ_pos _
      have hb_pos : 0 < b := pow_pos hθ_pos _
      have h1ε_nn : 0 ≤ 1 + ε := by
        by_contra hlt
        have hneg : (1 + ε) * θ < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hlt) hθ_pos
        linarith
      have hab1 : a ≤ (1 + ε) * b := by
        have hpow : θ ^ (G.dist i (src e) + 1) ≤ b :=
          pow_le_pow_of_le_one hθ_pos.le hθ_le hd_st
        have hmul_le : a * θ ≤ b := by
          calc a * θ = θ ^ (G.dist i (src e) + 1) := by dsimp only [a]; rw [pow_succ]
            _ ≤ b := hpow
        calc a = (a * θ) * (1 + ε) := by rw [mul_assoc, mul_comm θ (1 + ε), h1ε, mul_one]
          _ ≤ b * (1 + ε) := mul_le_mul_of_nonneg_right hmul_le h1ε_nn
          _ = (1 + ε) * b := by ring
      have hab2 : b ≤ (1 + ε) * a := by
        have hpow : θ ^ (G.dist i (tgt e) + 1) ≤ a :=
          pow_le_pow_of_le_one hθ_pos.le hθ_le hd_ts
        have hmul_le : b * θ ≤ a := by
          calc b * θ = θ ^ (G.dist i (tgt e) + 1) := by dsimp only [b]; rw [pow_succ]
            _ ≤ a := hpow
        calc b = (b * θ) * (1 + ε) := by rw [mul_assoc, mul_comm θ (1 + ε), h1ε, mul_one]
          _ ≤ a * (1 + ε) := mul_le_mul_of_nonneg_right hmul_le h1ε_nn
          _ = (1 + ε) * a := by ring
      have hsum_τ :
          -(ε ^ 2 / 8) * l * (a * sumSq (src e) + b * sumSq (tgt e)) ≤
            ∑ τ : Fin (min k (T - t.val)),
              ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
                (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := by
        have hstep : ∀ τ, -(ε ^ 2 / 8) * l *
              (a * ‖δ τ (src e)‖ ^ 2 + b * ‖δ τ (tgt e)‖ ^ 2) ≤
            ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
              (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := fun τ ↦ by
          set U := (A e).toEuclideanLin (δ τ (src e))
          set V := (A e).toEuclideanLin (δ τ (tgt e))
          have hlin1 : (A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)) = U - V := map_sub _ _ _
          have hlin2 : (A e).toEuclideanLin (w τ (src e) - w τ (tgt e)) = a • U - b • V := by
            simp only [w, hs2, ht2, ↓reduceIte, map_sub, map_smul, a, b, U, V]
          rw [hlin1, hlin2, inner_sub_right, inner_smul_right, inner_smul_right]
          have hneg : ⟪U - V, V⟫_ℝ = -⟪V - U, V⟫_ℝ := by rw [← inner_neg_left, neg_sub]
          have hge := weighted_edge_inner_ge ha_pos hb_pos hab1 hab2 U V
          have hnormU : ‖U‖ ^ 2 ≤ l * ‖δ τ (src e)‖ ^ 2 := (hA e).norm_sq_le _
          have hnormV : ‖V‖ ^ 2 ≤ l * ‖δ τ (tgt e)‖ ^ 2 := (hA e).norm_sq_le _
          have hsum_uv : a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2 ≤
              l * (a * ‖δ τ (src e)‖ ^ 2 + b * ‖δ τ (tgt e)‖ ^ 2) := by
            nlinarith [ha_pos, hb_pos, hnormU, hnormV]
          have hmul_bd : -(ε ^ 2 / 8) * l * (a * ‖δ τ (src e)‖ ^ 2 + b * ‖δ τ (tgt e)‖ ^ 2) ≤
              -(ε ^ 2 / 8) * (a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2) := by
            calc -(ε ^ 2 / 8) * l * (a * ‖δ τ (src e)‖ ^ 2 + b * ‖δ τ (tgt e)‖ ^ 2)
                = -(ε ^ 2 / 8) * (l * (a * ‖δ τ (src e)‖ ^ 2 + b * ‖δ τ (tgt e)‖ ^ 2)) := by ring
              _ ≤ -(ε ^ 2 / 8) * (a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2) :=
                  mul_le_mul_of_nonpos_left hsum_uv (by linarith [sq_nonneg ε])
          rw [hneg] at *; linarith
        calc -(ε ^ 2 / 8) * l * (a * sumSq (src e) + b * sumSq (tgt e))
            = ∑ τ : Fin (min k (T - t.val)), -(ε ^ 2 / 8) * l *
                (a * ‖δ τ (src e)‖ ^ 2 + b * ‖δ τ (tgt e)‖ ^ 2) := by
                  simp only [sumSq, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
          _ ≤ _ := Finset.sum_le_sum fun τ _ ↦ hstep τ
      have hbdr_nn : 0 ≤ (1 / 2 : ℝ) * l * θ ^ (r - 2) * (bdrG (src e) + bdrG (tgt e)) := by
        dsimp only [bdrG]; split_ifs <;> positivity
      have hint_eq : intG (src e) + intG (tgt e) = a * sumSq (src e) + b * sumSq (tgt e) := by
        simp [intG, hs2, ht2, a, b]
      rw [hint_eq]; linarith
    · have hs_reach : G.Reachable i (src e) := (mem_rHopBall.1 hs2).1
      have hs_dist_le : G.dist i (src e) ≤ r - 2 := (mem_rHopBall.1 hs2).2
      have ht_dist := dist_add_one_of_adj hs_reach (hG.adj e)
      have ht_in_B1 : tgt e ∈ B1 := mem_rHopBall.2 ⟨ht_dist.1, by omega⟩
      have ht_dist_ge : r - 1 ≤ G.dist i (tgt e) := by
        by_contra hlt
        exact ht2 (mem_rHopBall.2 ⟨ht_dist.1, by omega⟩)
      have hs_dist_eq : G.dist i (src e) = r - 2 := by omega
      have hstep : ∀ τ, -(1 / 2 : ℝ) * l * θ ^ (r - 2) * ‖δ τ (tgt e)‖ ^ 2 ≤
          ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := fun τ ↦ by
        set U := (A e).toEuclideanLin (δ τ (src e))
        set V := (A e).toEuclideanLin (δ τ (tgt e))
        have hlin1 : (A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)) = U - V := map_sub _ _ _
        have hlin2 : (A e).toEuclideanLin (w τ (src e) - w τ (tgt e)) =
            (θ ^ (r - 2)) • U := by
          simp [w, hs2, ht2, hs_dist_eq, U]
        rw [hlin1, hlin2, inner_smul_right]
        have hge := boundary_edge_inner_ge U V
        have hnormV : ‖V‖ ^ 2 ≤ l * ‖δ τ (tgt e)‖ ^ 2 := (hA e).norm_sq_le _
        nlinarith [pow_nonneg hθ_pos.le (r - 2)]
      have hsum_τ : -(1 / 2 : ℝ) * l * θ ^ (r - 2) * sumSq (tgt e) ≤
          ∑ τ : Fin (min k (T - t.val)),
            ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
              (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := by
        calc -(1 / 2 : ℝ) * l * θ ^ (r - 2) * sumSq (tgt e)
            = ∑ τ, -(1 / 2 : ℝ) * l * θ ^ (r - 2) * ‖δ τ (tgt e)‖ ^ 2 := by
                simp only [sumSq, Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum fun τ _ ↦ hstep τ
      have hint_nn : 0 ≤ (ε ^ 2 / 8) * l * (intG (src e) + intG (tgt e)) := by
        dsimp only [intG]; split_ifs; positivity
      have hbdr_ge : sumSq (tgt e) ≤ bdrG (src e) + bdrG (tgt e) := by
        simp only [bdrG, hB2_sub_B1 hs2, ht_in_B1, ↓reduceIte]
        linarith [hsumSq_nn (src e)]
      have hmul_bdr : (1 / 2 : ℝ) * l * θ ^ (r - 2) * sumSq (tgt e) ≤
          (1 / 2 : ℝ) * l * θ ^ (r - 2) * (bdrG (src e) + bdrG (tgt e)) :=
        mul_le_mul_of_nonneg_left hbdr_ge (by positivity)
      linarith
    · have ht_reach : G.Reachable i (tgt e) := (mem_rHopBall.1 ht2).1
      have ht_dist_le : G.dist i (tgt e) ≤ r - 2 := (mem_rHopBall.1 ht2).2
      have hs_dist := dist_add_one_of_adj ht_reach (hG.adj e).symm
      have hs_in_B1 : src e ∈ B1 := mem_rHopBall.2 ⟨hs_dist.1, by omega⟩
      have hs_dist_ge : r - 1 ≤ G.dist i (src e) := by
        by_contra hlt
        exact hs2 (mem_rHopBall.2 ⟨hs_dist.1, by omega⟩)
      have ht_dist_eq : G.dist i (tgt e) = r - 2 := by omega
      have hstep : ∀ τ, -(1 / 2 : ℝ) * l * θ ^ (r - 2) * ‖δ τ (src e)‖ ^ 2 ≤
          ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := fun τ ↦ by
        set U := (A e).toEuclideanLin (δ τ (src e))
        set V := (A e).toEuclideanLin (δ τ (tgt e))
        have hlin1 : (A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)) = U - V := map_sub _ _ _
        have hlin2 : (A e).toEuclideanLin (w τ (src e) - w τ (tgt e)) =
            -(θ ^ (r - 2)) • V := by
          simp [w, hs2, ht2, ht_dist_eq, V]
        rw [hlin1, hlin2, inner_smul_right]
        have hrew : -θ ^ (r - 2) * ⟪U - V, V⟫_ℝ = θ ^ (r - 2) * ⟪V - U, V⟫_ℝ := by
          rw [show U - V = -(V - U) from (neg_sub V U).symm, inner_neg_left]; ring
        rw [hrew]
        have hge := boundary_edge_inner_ge V U
        have hnormU : ‖U‖ ^ 2 ≤ l * ‖δ τ (src e)‖ ^ 2 := (hA e).norm_sq_le _
        nlinarith [pow_nonneg hθ_pos.le (r - 2)]
      have hsum_τ : -(1 / 2 : ℝ) * l * θ ^ (r - 2) * sumSq (src e) ≤
          ∑ τ : Fin (min k (T - t.val)),
            ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
              (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := by
        calc -(1 / 2 : ℝ) * l * θ ^ (r - 2) * sumSq (src e)
            = ∑ τ, -(1 / 2 : ℝ) * l * θ ^ (r - 2) * ‖δ τ (src e)‖ ^ 2 := by
                simp only [sumSq, Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum fun τ _ ↦ hstep τ
      have hint_nn : 0 ≤ (ε ^ 2 / 8) * l * (intG (src e) + intG (tgt e)) := by
        dsimp only [intG]; split_ifs; positivity
      have hbdr_ge : sumSq (src e) ≤ bdrG (src e) + bdrG (tgt e) := by
        simp only [bdrG, hs_in_B1, hB2_sub_B1 ht2, ↓reduceIte]
        linarith [hsumSq_nn (tgt e)]
      have hmul_bdr : (1 / 2 : ℝ) * l * θ ^ (r - 2) * sumSq (src e) ≤
          (1 / 2 : ℝ) * l * θ ^ (r - 2) * (bdrG (src e) + bdrG (tgt e)) :=
        mul_le_mul_of_nonneg_left hbdr_ge (by positivity)
      linarith
    · have hz : ∀ τ, w τ (src e) - w τ (tgt e) = 0 := fun τ ↦ by simp [w, hs2, ht2]
      simp_rw [hz, map_zero, inner_zero_right, Finset.sum_const_zero]
      have hint_nn : 0 ≤ (ε ^ 2 / 8) * l * (intG (src e) + intG (tgt e)) := by
        dsimp only [intG]; split_ifs; positivity
      have hbdr_nn : 0 ≤ (1 / 2 : ℝ) * l * θ ^ (r - 2) * (bdrG (src e) + bdrG (tgt e)) := by
        dsimp only [bdrG]; split_ifs <;> positivity
      linarith
  have hint_nn : ∀ u, 0 ≤ intG u := fun u ↦ by dsimp only [intG]; split_ifs <;> positivity
  have hbdr_nn : ∀ v, 0 ≤ bdrG v := fun v ↦ by dsimp only [bdrG]; split_ifs <;> positivity
  have hdeg_int := sum_edges_vertex_le_maxDeg hG hint_nn
  have hdeg_bdr := sum_edges_vertex_le_maxDeg hG hbdr_nn
  have hint_sum_eq : ∑ u : Fin N, intG u = ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u := by
    simp [intG, Finset.sum_ite_mem]
  have hbdr_sum_eq : ∑ v : Fin N, bdrG v = ∑ v ∈ B1, sumSq v := by
    simp [bdrG, Finset.sum_ite_mem]
  rw [hint_sum_eq] at hdeg_int
  rw [hbdr_sum_eq] at hdeg_bdr
  have hsum_e := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hint_edge e
  have hmul_all := mul_le_mul_of_nonneg_left hsum_e hβ
  have hcomb1 := mul_le_mul_of_nonneg_left hdeg_int (by positivity : 0 ≤ (ε ^ 2 / 8) * β * l)
  have hcomb2 := mul_le_mul_of_nonneg_left hdeg_bdr
    (by positivity : 0 ≤ (1 / 2 : ℝ) * β * l * θ ^ (r - 2))
  have hcomb : -((ε ^ 2 / 8) * β * l * (G.maxDegree : ℝ) * ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u +
        (1 / 2 : ℝ) * β * l * (G.maxDegree : ℝ) * θ ^ (r - 2) * ∑ v ∈ B1, sumSq v) ≤
      β * ∑ e : E, (-(ε ^ 2 / 8) * l * (intG (src e) + intG (tgt e)) -
        (1 / 2 : ℝ) * l * θ ^ (r - 2) * (bdrG (src e) + bdrG (tgt e))) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    linarith
  have hrhs_comm : β * ∑ e : E, ∑ τ : Fin (min k (T - t.val)),
        ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ =
      β * ∑ τ : Fin (min k (T - t.val)), ∑ e : E,
        ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := by
    rw [Finset.sum_comm]
  exact (hcomb.trans hmul_all).trans_eq hrhs_comm

/-- Per-agent `N`-independent exponential spatial perturbation decay: comparing an `LPC(k, r)`
window minimizer `yLpc` on `rHopBall G r i` (`2 ≤ r`) against the full-graph `MPC(k)` window
minimizer `yMpc` starting from the same `prevX`, the center discrepancy
`∑ τ, ‖yLpc τ i - yMpc τ i‖ ^ 2` decays exponentially in `r - 2` relative to the `(r - 1)`-hop
ball discrepancy, with rate independent of `N`, `T`, and `k`. -/
theorem lpc_spatial_decay_per_agent {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (hG : G.IsGraphOrientation src tgt) {m l : ℝ} (hl : 0 ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lf β : ℝ}
    (hμ : 0 < μ) (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i))) (hβ : 0 ≤ β)
    (t : Fin T) {k r : ℕ} (hr : 2 ≤ r)
    (prevX : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    {yLpc yMpc : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)}
    (hyLpc_supp : ∀ τ j, j ∉ rHopBall G r i → yLpc τ j = 0)
    (hyLpc_min : IsMinOn (lpcWindowObj G f A src tgt β r i t k prevX)
      { y | ∀ τ j, j ∉ rHopBall G r i → y τ j = 0 } yLpc)
    (hyMpc_min : IsMinOn (mpcWindowObj f A src tgt β t k prevX) Set.univ yMpc) :
    ∑ τ : Fin (min k (T - t.val)), ‖yLpc τ i - yMpc τ i‖ ^ 2 ≤
      (μ / 8) * lpcSpatialDecayFactor μ β l G.maxDegree r *
        ∑ j ∈ rHopBall G (r - 1) i, ∑ τ : Fin (min k (T - t.val)),
          ‖yLpc τ j - yMpc τ j‖ ^ 2 := by
  let c : ℝ := β * l * (G.maxDegree : ℝ)
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  let ε : ℝ := if c = 0 then 0 else Real.sqrt (4 * μ / c)
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; split_ifs <;> positivity
  let θ : ℝ := 1 / (1 + ε)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1ε : (1 + ε) * θ = 1 := by dsimp only [θ]; field_simp [(by linarith : 1 + ε ≠ 0)]
  let B2 : Finset (Fin N) := rHopBall G (r - 2) i
  let B1 : Finset (Fin N) := rHopBall G (r - 1) i
  let Br : Finset (Fin N) := rHopBall G r i
  have hB2_sub_B1 : B2 ⊆ B1 := rHopBall_mono G (by omega) i
  have hB1_sub_Br : B1 ⊆ Br := rHopBall_mono G (by omega) i
  have hB2_sub_Br : B2 ⊆ Br := hB2_sub_B1.trans hB1_sub_Br
  let δ : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun τ j ↦ yLpc τ j - yMpc τ j
  let w : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun τ j ↦ if j ∈ B2 then (θ ^ (G.dist i j)) • δ τ j else 0
  have hw_zero : ∀ τ j, j ∉ B2 → w τ j = 0 := fun τ j hj ↦ by simp [w, hj]
  have hw_prev_zero : ∀ τ j, j ∉ B2 →
      prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j = 0 := fun τ j hj ↦ by
    by_cases hτ0 : τ.val = 0
    · simp [prevAction_def, hτ0]
    · simp [prevAction_def, hτ0, hw_zero _ j hj]
  have hLpc_loc : IsLocalMin (fun s : ℝ ↦ lpcWindowObj G f A src tgt β r i t k prevX
      (fun τ j ↦ yLpc τ j + s • w τ j)) 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    simp only [zero_smul, add_zero]
    refine hyLpc_min fun τ j hj ↦ ?_
    have hj2 : j ∉ B2 := fun h ↦ hj (hB2_sub_Br h)
    simp [hyLpc_supp τ j hj, hw_zero τ j hj2]
  have hMpc_loc : IsLocalMin (fun s : ℝ ↦ mpcWindowObj f A src tgt β t k prevX
      (fun τ j ↦ yMpc τ j + s • w τ j)) 0 :=
    Eventually.of_forall fun s ↦ by
      simp only [zero_smul, add_zero]; exact hyMpc_min (mem_univ _)
  have hDLpc := hLpc_loc.hasDerivAt_eq_zero (hasDerivAt_lpcWindowObj_line G hf_sm A src tgt β r
    i t k prevX yLpc w)
  have hDMpc := hMpc_loc.hasDerivAt_eq_zero (hasDerivAt_mpcWindowObj_line hf_sm A src tgt β
    t k prevX yMpc w)
  have hhit_diff :
      (∑ τ : Fin (min k (T - t.val)), ∑ j ∈ B1,
          ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yLpc τ j), w τ j⟫_ℝ) -
        (∑ τ : Fin (min k (T - t.val)), ∑ j : Fin N,
          ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yMpc τ j), w τ j⟫_ℝ) ≥
      μ * ∑ j ∈ B2, θ ^ (G.dist i j) * ∑ τ : Fin (min k (T - t.val)), ‖δ τ j‖ ^ 2 := by
    have hL : ∀ τ, ∑ j ∈ B1, ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yLpc τ j), w τ j⟫_ℝ =
        ∑ j ∈ B2, θ ^ (G.dist i j) *
          ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yLpc τ j), δ τ j⟫_ℝ := fun τ ↦ by
      rw [← Finset.sum_subset hB2_sub_B1 (fun j _ hj2 ↦ by simp [hw_zero τ j hj2])]
      refine Finset.sum_congr rfl fun j hj2 ↦ ?_
      simp [w, hj2, inner_smul_right]
    have hM : ∀ τ, ∑ j : Fin N, ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yMpc τ j), w τ j⟫_ℝ =
        ∑ j ∈ B2, θ ^ (G.dist i j) *
          ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yMpc τ j), δ τ j⟫_ℝ := fun τ ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ B2) (fun j _ hj2 ↦ by simp [hw_zero τ j hj2])]
      refine Finset.sum_congr rfl fun j hj2 ↦ ?_
      simp [w, hj2, inner_smul_right]
    simp_rw [hL, hM, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    calc
      ∑ τ : Fin (min k (T - t.val)), μ * (θ ^ G.dist i j * ‖δ τ j‖ ^ 2)
          = ∑ τ, θ ^ G.dist i j * (μ * ‖δ τ j‖ ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ τ, θ ^ G.dist i j *
            ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yLpc τ j) -
              gradient (f ⟨t.val + τ.val, by omega⟩ j) (yMpc τ j), δ τ j⟫_ℝ := by
            refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hg : ∀ z, HasGradientAt (f ⟨t.val + τ.val, by omega⟩ j)
                (gradient (f ⟨t.val + τ.val, by omega⟩ j) z) z := fun z ↦
              PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2
                ((hf_sm ⟨t.val + τ.val, by omega⟩ j).hasFDerivAt z)
            exact (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
              convex_univ (fun z _ ↦ hg z)).1 (hf_sc ⟨t.val + τ.val, by omega⟩ j)
              (yMpc τ j) (mem_univ _) (yLpc τ j) (mem_univ _)
      _ = ∑ τ, θ ^ G.dist i j *
            (⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yLpc τ j), δ τ j⟫_ℝ -
              ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yMpc τ j), δ τ j⟫_ℝ) :=
            Finset.sum_congr rfl fun τ _ ↦ by rw [inner_sub_left]
  have hsw_diff :
      0 ≤ (∑ τ : Fin (min k (T - t.val)), ∑ j ∈ Br,
            ⟪yLpc τ j - prevAction yLpc prevX τ j,
              w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ) -
          (∑ τ : Fin (min k (T - t.val)), ∑ j : Fin N,
            ⟪yMpc τ j - prevAction yMpc prevX τ j,
              w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ) := by
    have hL : ∀ τ, ∑ j ∈ Br, ⟪yLpc τ j - prevAction yLpc prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ =
        ∑ j ∈ B2, ⟪yLpc τ j - prevAction yLpc prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ := fun τ ↦
      (Finset.sum_subset hB2_sub_Br fun j _ hj2 ↦ by
        simp [hw_zero τ j hj2, hw_prev_zero τ j hj2]).symm
    have hM : ∀ τ, ∑ j : Fin N, ⟪yMpc τ j - prevAction yMpc prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ =
        ∑ j ∈ B2, ⟪yMpc τ j - prevAction yMpc prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ := fun τ ↦
      (Finset.sum_subset (Finset.subset_univ B2) fun j _ hj2 ↦ by
        simp [hw_zero τ j hj2, hw_prev_zero τ j hj2]).symm
    simp_rw [hL, hM, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun τ _ ↦ Finset.sum_nonneg fun j hj2 ↦ ?_
    have hprev_eq : (yLpc τ j - prevAction yLpc prevX τ j) -
        (yMpc τ j - prevAction yMpc prevX τ j) =
        δ τ j - prevAction δ (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j := by
      by_cases hτ0 : τ.val = 0
      · simp [prevAction_def, hτ0, δ]
      · simp [prevAction_def, hτ0, δ]; abel
    have hw_eq : w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j =
        (θ ^ G.dist i j) • (δ τ j - prevAction δ (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j) := by
      by_cases hτ0 : τ.val = 0
      · simp [prevAction_def, hτ0, w, hj2]
      · simp [prevAction_def, hτ0, w, hj2, smul_sub]
    rw [← inner_sub_left, hprev_eq, hw_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  let Er := Finset.univ.filter (fun e : E ↦ src e ∈ Br ∧ tgt e ∈ Br)
  have hE_sub : ∀ e : E, (src e ∈ B2 ∨ tgt e ∈ B2) → e ∈ Er := fun e he ↦ by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases he with h | h
    · obtain ⟨hr1, hd1⟩ := mem_rHopBall.1 h
      obtain ⟨hr2, hd2⟩ := dist_add_one_of_adj hr1 (hG.adj e)
      exact ⟨hB2_sub_Br h, mem_rHopBall.2 ⟨hr2, by omega⟩⟩
    · obtain ⟨hr1, hd1⟩ := mem_rHopBall.1 h
      obtain ⟨hr2, hd2⟩ := dist_add_one_of_adj hr1 (hG.adj e).symm
      exact ⟨mem_rHopBall.2 ⟨hr2, by omega⟩, hB2_sub_Br h⟩
  have hdis_eq :
      (β * ∑ τ : Fin (min k (T - t.val)), ∑ e ∈ Er,
          ⟪(A e).toEuclideanLin (yLpc τ (src e) - yLpc τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ) -
        (β * ∑ τ : Fin (min k (T - t.val)), ∑ e : E,
          ⟪(A e).toEuclideanLin (yMpc τ (src e) - yMpc τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ) =
      β * ∑ τ : Fin (min k (T - t.val)), ∑ e : E,
        ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := by
    have hEr : ∀ τ, ∑ e ∈ Er, ⟪(A e).toEuclideanLin (yLpc τ (src e) - yLpc τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ =
        ∑ e : E, ⟪(A e).toEuclideanLin (yLpc τ (src e) - yLpc τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ := fun τ ↦
      Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
        have hns : src e ∉ B2 := fun h ↦ he (hE_sub e (Or.inl h))
        have hnt : tgt e ∉ B2 := fun h ↦ he (hE_sub e (Or.inr h))
        simp [hw_zero τ _ hns, hw_zero τ _ hnt]
    simp_rw [hEr, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← inner_sub_left, ← map_sub]
    congr 1; congr 1
    simp only [δ]; abel
  let sumSq : Fin N → ℝ := fun u ↦ ∑ τ : Fin (min k (T - t.val)), ‖δ τ u‖ ^ 2
  have hsumSq_nn : ∀ u, 0 ≤ sumSq u := fun u ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdis_lb := lpc_spatial_decay_dissim_lb G A src tgt hG hl hA hβ hθ_pos hθ_le h1ε hr i t k δ
  have hzero : (∑ τ : Fin (min k (T - t.val)), ∑ j ∈ B1,
          ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yLpc τ j), w τ j⟫_ℝ) -
        (∑ τ : Fin (min k (T - t.val)), ∑ j : Fin N,
          ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yMpc τ j), w τ j⟫_ℝ) +
      ((β * ∑ τ, ∑ e ∈ Er, ⟪(A e).toEuclideanLin (yLpc τ (src e) - yLpc τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ) -
        (β * ∑ τ, ∑ e : E, ⟪(A e).toEuclideanLin (yMpc τ (src e) - yMpc τ (tgt e)),
          (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ)) +
      ((∑ τ, ∑ j ∈ Br, ⟪yLpc τ j - prevAction yLpc prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ) -
        (∑ τ, ∑ j : Fin N, ⟪yMpc τ j - prevAction yMpc prevX τ j,
          w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ)) = 0 := by
    have hsub := congrArg₂ (· - ·) hDLpc hDMpc
    rw [sub_zero] at hsub
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsub
    dsimp only [B1, Br, Er]
    linarith
  have hi_mem : i ∈ B2 := self_mem_rHopBall G (r - 2) i
  have hterm_i : sumSq i ≤ ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u := by
    have hsi : sumSq i = θ ^ (G.dist i i) * sumSq i := by simp
    rw [hsi]
    exact Finset.single_le_sum (f := fun u ↦ θ ^ (G.dist i u) * sumSq u)
      (fun u _ ↦ by positivity) hi_mem
  have hmaster : μ * ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u ≤
      (ε ^ 2 / 8) * c * ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u +
        (1 / 2 : ℝ) * c * θ ^ (r - 2) * ∑ v ∈ B1, sumSq v := by
    have hsum_zero : (∑ τ : Fin (min k (T - t.val)), ∑ j ∈ B1,
            ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yLpc τ j), w τ j⟫_ℝ) -
          (∑ τ : Fin (min k (T - t.val)), ∑ j : Fin N,
            ⟪gradient (f ⟨t.val + τ.val, by omega⟩ j) (yMpc τ j), w τ j⟫_ℝ) +
        β * ∑ τ : Fin (min k (T - t.val)), ∑ e : E,
          ⟪(A e).toEuclideanLin (δ τ (src e) - δ τ (tgt e)),
            (A e).toEuclideanLin (w τ (src e) - w τ (tgt e))⟫_ℝ +
        ((∑ τ, ∑ j ∈ Br, ⟪yLpc τ j - prevAction yLpc prevX τ j,
            w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ) -
          (∑ τ, ∑ j : Fin N, ⟪yMpc τ j - prevAction yMpc prevX τ j,
            w τ j - prevAction w (0 : Fin N → EuclideanSpace ℝ (Fin d)) τ j⟫_ℝ)) = 0 := by
      rw [← hdis_eq]; exact hzero
    have hhit' := hhit_diff
    have hsw' := hsw_diff
    have hdis' := hdis_lb
    have hc_eq1 : (ε ^ 2 / 8) * c = (ε ^ 2 / 8) * β * l * (G.maxDegree : ℝ) := by
      dsimp only [c]; ring
    have hc_eq2 : (1 / 2 : ℝ) * c * θ ^ (r - 2) =
        (1 / 2 : ℝ) * β * l * (G.maxDegree : ℝ) * θ ^ (r - 2) := by
      dsimp only [c]; ring
    rw [hc_eq1, hc_eq2]
    dsimp only [B2, B1, sumSq, w] at hhit' hsw' hdis' hsum_zero ⊢
    linarith [hhit', hsw', hdis', hsum_zero]
  by_cases hc0 : c = 0
  · have hc_eq : c = 0 := hc0
    simp only [hc_eq, mul_zero, zero_mul, add_zero] at hmaster
    have hsum_le0 : ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u ≤ 0 :=
      le_of_mul_le_mul_left (by linarith) hμ
    have hsq_eq0 : sumSq i = 0 := le_antisymm (hterm_i.trans hsum_le0) (hsumSq_nn i)
    have hc' : β * l * (G.maxDegree : ℝ) = 0 := hc0
    simp only [lpcSpatialDecayFactor_def, hc', ↓reduceIte, mul_zero, zero_mul]
    exact hsq_eq0.le
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have hε_sq : ε ^ 2 = 4 * μ / c := by
      simp only [ε, hc0, ↓reduceIte]
      exact Real.sq_sqrt (by positivity)
    have hcoef_eq : (ε ^ 2 / 8) * c = μ / 2 := by
      rw [hε_sq]; field_simp [hc_pos.ne']; norm_num
    have hhalf_le : (μ / 2) * ∑ u ∈ B2, θ ^ (G.dist i u) * sumSq u ≤
        (1 / 2 : ℝ) * c * θ ^ (r - 2) * ∑ v ∈ B1, sumSq v := by
      rw [hcoef_eq] at hmaster; linarith
    have hi_half : (μ / 2) * sumSq i ≤ (1 / 2 : ℝ) * c * θ ^ (r - 2) * ∑ v ∈ B1, sumSq v :=
      (mul_le_mul_of_nonneg_left hterm_i (by positivity)).trans hhalf_le
    have hdiv_le : sumSq i ≤ (c / μ) * θ ^ (r - 2) * ∑ v ∈ B1, sumSq v := by
      rw [← le_div_iff₀' (by positivity : 0 < μ / 2)] at hi_half
      refine hi_half.trans_eq ?_
      ring
    refine hdiv_le.trans_eq ?_
    have hc' : β * l * (G.maxDegree : ℝ) ≠ 0 := hc0
    simp only [lpcSpatialDecayFactor_def, hc', ↓reduceIte]
    dsimp only [c, θ, ε]
    simp only [hc', ↓reduceIte]
    dsimp only [B1, sumSq, δ]
    field_simp [hμ.ne']

private lemma sum_filter_comm_card {N : ℕ} {α : Type*} [Fintype α]
    (P : Fin N → α → Prop) [∀ i a, Decidable (P i a)] (g : α → ℝ) :
    (∑ i : Fin N, ∑ a ∈ Finset.univ.filter (P i), g a) =
      ∑ a : α, ((Finset.univ.filter fun i : Fin N ↦ P i a).card : ℝ) * g a := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]

private lemma strongConvex_nonneg_quad_lb {d : ℕ} {μ Lf : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sc : StrongConvexOn Set.univ μ g)
    (hg_sm : TauCeti.HasLipschitzGrad Lf g (gradient g))
    (hg_nn : ∀ y, 0 ≤ g y) {v : EuclideanSpace ℝ (Fin d)}
    (hv : IsMinOn g Set.univ v) (z : EuclideanSpace ℝ (Fin d)) :
    (μ / 2) * ‖z - v‖ ^ 2 ≤ g z := by
  have hg : ∀ w, HasGradientAt g (gradient g w) w := fun w ↦
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hg_sm.hasFDerivAt w)
  have hloc : IsLocalMin (fun s : ℝ ↦ g (v + s • (z - v))) 0 :=
    Eventually.of_forall fun s ↦ by simpa using hv (mem_univ _)
  have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_f_line hg_sm v (z - v))
  have htan := (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_tangent_le_of_hasGradientAt
    convex_univ (fun w _ ↦ hg w)).1 hg_sc v (mem_univ _) z (mem_univ _)
  rw [h0, add_zero] at htan
  linarith [hg_nn v]

/-- Total-over-agents `N`-independent spatial perturbation decay bound for `IsLpcSeq`: if every
`r`-hop ball has size at most `B` (`2 ≤ r`, `1 ≤ k`), then at every round `t` the squared
action discrepancy between `x t` and the `mpcWindowObj` minimizer `yMpc ⟨0, _⟩` is bounded by
`lpcSpatialDecayFactor μ β l G.maxDegree r * B * mpcWindowObj ... yMpc`. -/
theorem lpc_spatial_decay_sum {T N d rDim B : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (hG : G.IsGraphOrientation src tgt) {m l : ℝ} (hl : 0 ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lf β : ℝ}
    (hμ : 0 < μ) (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 ≤ β)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hB : ∀ j : Fin N, (rHopBall G r j).card ≤ B)
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsLpcSeq G f A src tgt β r k 0 x)
    (t : Fin T)
    {yMpc : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)}
    (hyMpc_min : IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x 0 t)) Set.univ yMpc) :
    ∑ i : Fin N, ‖x t i - yMpc ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩ i‖ ^ 2 ≤
      lpcSpatialDecayFactor μ β l G.maxDegree r * (B : ℝ) *
        mpcWindowObj f A src tgt β t k (prevAction x 0 t) yMpc := by
  have hk0 : 0 < min k (T - t.val) := lt_min hk (Nat.sub_pos_of_lt t.isLt)
  have hi_bound : ∀ i : Fin N,
      ‖x t i - yMpc ⟨0, hk0⟩ i‖ ^ 2 ≤
        lpcSpatialDecayFactor μ β l G.maxDegree r *
          lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc := fun i ↦ by
    obtain ⟨yLpc, hyLpc_supp, hyLpc_min, hyLpc_x⟩ := (isLpcSeq_iff.1 hx) t i
    have h0 : ‖x t i - yMpc ⟨0, hk0⟩ i‖ ^ 2 ≤
        ∑ τ : Fin (min k (T - t.val)), ‖yLpc τ i - yMpc τ i‖ ^ 2 := by
      rw [hyLpc_x hk0]
      exact Finset.single_le_sum (f := fun τ ↦ ‖yLpc τ i - yMpc τ i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hk0⟩ : Fin (min k (T - t.val))))
    have hdec := lpc_spatial_decay_per_agent G A src tgt hG hl hA hμ hf_sc hf_sm hβ t hr
      (prevAction x 0 t) i hyLpc_supp hyLpc_min hyMpc_min
    have hball_bd : ∑ j ∈ rHopBall G (r - 1) i, ∑ τ : Fin (min k (T - t.val)),
        ‖yLpc τ j - yMpc τ j‖ ^ 2 ≤
        (4 / μ) * (lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yLpc +
          lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc) := by
      have hterm : ∀ j ∈ rHopBall G (r - 1) i, ∀ τ : Fin (min k (T - t.val)),
          ‖yLpc τ j - yMpc τ j‖ ^ 2 ≤
            (4 / μ) * (f ⟨t.val + τ.val, by omega⟩ j (yLpc τ j) +
              f ⟨t.val + τ.val, by omega⟩ j (yMpc τ j)) := fun j _ τ ↦ by
        obtain ⟨v, hv, _⟩ :=
          PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
            hμ (hf_sc ⟨t.val + τ.val, by omega⟩ j)
        have h1 := strongConvex_nonneg_quad_lb (hf_sc ⟨t.val + τ.val, by omega⟩ j)
          (hf_sm ⟨t.val + τ.val, by omega⟩ j) (hf_nn ⟨t.val + τ.val, by omega⟩ j) hv (yLpc τ j)
        have h2 := strongConvex_nonneg_quad_lb (hf_sc ⟨t.val + τ.val, by omega⟩ j)
          (hf_sm ⟨t.val + τ.val, by omega⟩ j) (hf_nn ⟨t.val + τ.val, by omega⟩ j) hv (yMpc τ j)
        have htri : ‖yLpc τ j - yMpc τ j‖ ^ 2 ≤
            2 * ‖yLpc τ j - v‖ ^ 2 + 2 * ‖yMpc τ j - v‖ ^ 2 := by
          have hsub : yLpc τ j - yMpc τ j = (yLpc τ j - v) - (yMpc τ j - v) := by abel
          rw [hsub]
          have hs1 := norm_sub_sq_real (yLpc τ j - v) (yMpc τ j - v)
          have hs2 := norm_add_sq_real (yLpc τ j - v) (yMpc τ j - v)
          linarith [sq_nonneg ‖(yLpc τ j - v) + (yMpc τ j - v)‖]
        have hmul : μ * ‖yLpc τ j - yMpc τ j‖ ^ 2 ≤
            4 * (f ⟨t.val + τ.val, by omega⟩ j (yLpc τ j) +
              f ⟨t.val + τ.val, by omega⟩ j (yMpc τ j)) := by
          nlinarith [hμ.le, htri, h1, h2]
        rw [← le_div_iff₀' hμ] at hmul
        exact hmul.trans_eq (by ring)
      have hsum1 : ∑ j ∈ rHopBall G (r - 1) i, ∑ τ : Fin (min k (T - t.val)),
          ‖yLpc τ j - yMpc τ j‖ ^ 2 ≤
          (4 / μ) * ∑ τ : Fin (min k (T - t.val)), ∑ j ∈ rHopBall G (r - 1) i,
            (f ⟨t.val + τ.val, by omega⟩ j (yLpc τ j) +
              f ⟨t.val + τ.val, by omega⟩ j (yMpc τ j)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj ↦ hterm j hj τ
      have hlpc_ge : ∀ z : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
          (∑ τ, ∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (z τ j)) ≤
            lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) z := fun z ↦ by
        rw [lpcWindowObj_def]
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        have hd_nn : 0 ≤ (β / 2) * ∑ e ∈ Finset.univ.filter
            (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ‖(A e).toEuclideanLin (z τ (src e)) - (A e).toEuclideanLin (z τ (tgt e))‖ ^ 2 := by
          positivity
        have hs_nn : 0 ≤ ∑ j ∈ rHopBall G r i,
            (1 / 2 : ℝ) * ‖z τ j - prevAction z (prevAction x 0 t) τ j‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have hsplit_hit : (∑ τ : Fin (min k (T - t.val)), ∑ j ∈ rHopBall G (r - 1) i,
            (f ⟨t.val + τ.val, by omega⟩ j (yLpc τ j) +
              f ⟨t.val + τ.val, by omega⟩ j (yMpc τ j))) =
          (∑ τ, ∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (yLpc τ j)) +
            (∑ τ, ∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (yMpc τ j)) := by
        simp_rw [Finset.sum_add_distrib]
      have hcomb := hsplit_hit ▸ add_le_add (hlpc_ge yLpc) (hlpc_ge yMpc)
      exact hsum1.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
    have hyMpc_trunc :
        lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yLpc ≤
          lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc := by
      let yT : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
        fun τ j ↦ if j ∈ rHopBall G r i then yMpc τ j else 0
      have hyT_supp : ∀ τ j, j ∉ rHopBall G r i → yT τ j = 0 := fun τ j hj ↦ by
        simp only [yT, hj, ↓reduceIte]
      have hmin_yT := hyLpc_min hyT_supp
      have heq_yT : lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yT =
          lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc := by
        rw [lpcWindowObj_def, lpcWindowObj_def]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hhit_eq : ∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (yT τ j) =
            ∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (yMpc τ j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr : j ∈ rHopBall G r i := rHopBall_mono G (by omega) i hj
          simp only [yT, hjr, ↓reduceIte]
        have hdis_eq : ∑ e ∈ Finset.univ.filter
              (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
              ‖(A e).toEuclideanLin (yT τ (src e)) - (A e).toEuclideanLin (yT τ (tgt e))‖ ^ 2 =
            ∑ e ∈ Finset.univ.filter
              (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
              ‖(A e).toEuclideanLin (yMpc τ (src e)) -
                (A e).toEuclideanLin (yMpc τ (tgt e))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hes := (Finset.mem_filter.1 he).2
          simp only [yT, hes.1, hes.2, ↓reduceIte]
        have hsw_eq : ∑ j ∈ rHopBall G r i,
              (1 / 2 : ℝ) * ‖yT τ j - prevAction yT (prevAction x 0 t) τ j‖ ^ 2 =
            ∑ j ∈ rHopBall G r i,
              (1 / 2 : ℝ) * ‖yMpc τ j - prevAction yMpc (prevAction x 0 t) τ j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hprev_eq : prevAction yT (prevAction x 0 t) τ j =
              prevAction yMpc (prevAction x 0 t) τ j := by
            by_cases hτ0 : τ.val = 0
            · simp [prevAction_def, hτ0]
            · simp only [prevAction_def, hτ0, ↓reduceIte, yT, hj]
          simp only [yT, hj, ↓reduceIte, hprev_eq]
        rw [hhit_eq, hdis_eq, hsw_eq]
      exact hmin_yT.trans_eq heq_yT
    have hfac_nn : 0 ≤ (μ / 8) * lpcSpatialDecayFactor μ β l G.maxDegree r :=
      mul_nonneg (by positivity) (lpcSpatialDecayFactor_nonneg hμ hβ hl G.maxDegree r)
    have hcomb1 := h0.trans (hdec.trans (mul_le_mul_of_nonneg_left hball_bd hfac_nn))
    have hcomb2 : (μ / 8) * lpcSpatialDecayFactor μ β l G.maxDegree r *
        ((4 / μ) * (lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yLpc +
          lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc)) ≤
        lpcSpatialDecayFactor μ β l G.maxDegree r *
          lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc := by
      have heq_fac : (μ / 8) * lpcSpatialDecayFactor μ β l G.maxDegree r * ((4 / μ) *
          (2 * lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc)) =
          lpcSpatialDecayFactor μ β l G.maxDegree r *
            lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc := by
        field_simp [hμ.ne']; ring
      calc (μ / 8) * lpcSpatialDecayFactor μ β l G.maxDegree r *
            ((4 / μ) * (lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yLpc +
              lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc))
          ≤ (μ / 8) * lpcSpatialDecayFactor μ β l G.maxDegree r *
              ((4 / μ) * (2 * lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hfac_nn
        _ = _ := heq_fac
    exact hcomb1.trans hcomb2
  have hsum_lpc : ∑ i : Fin N, lpcWindowObj G f A src tgt β r i t k (prevAction x 0 t) yMpc ≤
      (B : ℝ) * mpcWindowObj f A src tgt β t k (prevAction x 0 t) yMpc := by
    have hmem_sym : ∀ {r' : ℕ} {i j : Fin N}, j ∈ rHopBall G r' i ↔ i ∈ rHopBall G r' j := by
      intro r' i j
      rw [mem_rHopBall, mem_rHopBall, SimpleGraph.reachable_comm, SimpleGraph.dist_comm]
    have hcard_ball : ∀ (r' : ℕ) (hr' : r' ≤ r) (j : Fin N),
        (Finset.univ.filter fun i : Fin N ↦ j ∈ rHopBall G r' i).card ≤ B := fun r' hr' j ↦ by
      have hsub : Finset.univ.filter (fun i : Fin N ↦ j ∈ rHopBall G r' i) ⊆ rHopBall G r j := by
        intro i hi
        exact rHopBall_mono G hr' j (hmem_sym.1 (Finset.mem_filter.1 hi).2)
      exact (Finset.card_le_card hsub).trans (hB j)
    have hswap_ball : ∀ (r' : ℕ) (w : Fin N → ℝ),
        (∑ i : Fin N, ∑ j ∈ rHopBall G r' i, w j) =
          ∑ j : Fin N, ((Finset.univ.filter fun i : Fin N ↦ j ∈ rHopBall G r' i).card : ℝ) *
            w j := fun r' w ↦ by
      have hflt : ∀ i : Fin N, rHopBall G r' i = Finset.univ.filter (fun j ↦ j ∈ rHopBall G r' i) :=
        fun i ↦ by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hrw : (∑ i : Fin N, ∑ j ∈ rHopBall G r' i, w j) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ rHopBall G r' i), w j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr (hflt i) fun _ _ ↦ rfl
      rw [hrw]
      exact sum_filter_comm_card (fun i j ↦ j ∈ rHopBall G r' i) w
    simp_rw [lpcWindowObj_def, mpcWindowObj_def]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    simp_rw [Finset.sum_add_distrib]
    rw [roundHittingPlusDissim_def, roundSwitchingCost_def, mul_add, mul_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [hswap_ball (r - 1), Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (hcard_ball (r - 1) (by omega) j)) (hf_nn _ j _)
    · have hswap : ∑ i : Fin N, (β / 2) * ∑ e ∈ Finset.univ.filter
            (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ‖(A e).toEuclideanLin (yMpc τ (src e)) -
              (A e).toEuclideanLin (yMpc τ (tgt e))‖ ^ 2 =
          (β / 2) * ∑ e : E, ((Finset.univ.filter fun i : Fin N ↦
              src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i).card : ℝ) *
            ‖(A e).toEuclideanLin (yMpc τ (src e)) -
              (A e).toEuclideanLin (yMpc τ (tgt e))‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        exact sum_filter_comm_card (fun i e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i)
          (fun e ↦ ‖(A e).toEuclideanLin (yMpc τ (src e)) -
            (A e).toEuclideanLin (yMpc τ (tgt e))‖ ^ 2)
      rw [hswap, roundDissimCost_def]
      calc (β / 2) * ∑ e : E, ((Finset.univ.filter fun i : Fin N ↦
              src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i).card : ℝ) *
            ‖(A e).toEuclideanLin (yMpc τ (src e)) -
              (A e).toEuclideanLin (yMpc τ (tgt e))‖ ^ 2
          ≤ (β / 2) * ∑ e : E, (B : ℝ) *
              ‖(A e).toEuclideanLin (yMpc τ (src e)) -
                (A e).toEuclideanLin (yMpc τ (tgt e))‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
            have hcard_e : (Finset.univ.filter fun i : Fin N ↦
                src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i).card ≤ B := by
              have hsub : Finset.univ.filter (fun i : Fin N ↦
                  src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i) ⊆
                  Finset.univ.filter (fun i : Fin N ↦ src e ∈ rHopBall G r i) :=
                fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩
              exact (Finset.card_le_card hsub).trans (hcard_ball r le_rfl (src e))
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_e) (sq_nonneg _)
        _ = (B : ℝ) * ((β / 2) * ∑ e : E, ‖(A e).toEuclideanLin (yMpc τ (src e)) -
              (A e).toEuclideanLin (yMpc τ (tgt e))‖ ^ 2) := by
            rw [← Finset.mul_sum]; ring
    · rw [hswap_ball r, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcard_ball r le_rfl j)) (by positivity)
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_bound i
  rw [← Finset.mul_sum] at hsum_all
  have hfac_nn : 0 ≤ lpcSpatialDecayFactor μ β l G.maxDegree r :=
    lpcSpatialDecayFactor_nonneg hμ hβ hl G.maxDegree r
  exact hsum_all.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_lpc hfac_nn)

end SpatialDecay

end Papers.arxiv_2411_08355

end
