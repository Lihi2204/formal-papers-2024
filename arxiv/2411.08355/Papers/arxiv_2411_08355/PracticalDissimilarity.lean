module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.Algorithm

/-!
# Practical Dissimilarity Decoupling and Dynamic Multi-Product Pricing

This module formalizes the UAV swarm quadratic and collision-avoidance normalized decoupling
identities and the dynamic multi-product pricing revenue-maximization reformulation from
Appendix A of:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* `uav_quad_dissim_decoupling`: quadratic UAV swarm formation-control decoupling identity.
* `uav_norm_dissim_decoupling`: collision-avoidance normalized UAV swarm decoupling identity.
* `dynamic_pricing_soc_reformulation`: exact algebraic equivalence between negated linear-demand
  multi-product revenue and strongly convex quadratic SOCO hitting, switching, and pairwise
  dissimilarity costs plus constant offset.
* `dynamic_pricing_reformulation_counterexample`: concrete `K₂` (`T = 1, N = 2`) witness showing
  that `ξ (x - a / ξ)^2` differs from negated cumulative revenue even up to any `x`-independent
  shift.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Appendix `\ref{appendix_sec: examples}` (`main.tex:589-644`):
  `\eqref{eqn: dron_diss_cost_1}` (`uav_quad_dissim_decoupling`),
  `\eqref{eqn: dron_diss_cost_2}` (`uav_norm_dissim_decoupling`),
  `dynamic_pricing_soc_reformulation`, `dynamic_pricing_reformulation_counterexample`
  (`main.tex:632-643`).

## Formalization Notes

* In Appendix `\ref{appendix_sec: examples}` (`main.tex:641, 643`), completing the square in the
  multi-product pricing objective `-\sum_{t, i} x^i_t d^i_t` yields
  `\xi_t^i (x^i_t - a^i_t / (2 \xi_t^i))^2` rather than `\xi_t^i (x^i_t - a^i_t / \xi_t^i)^2`,
  together with the `x`-independent offset
  `-\sum_{t, i} (a^i_t)^2 / (4 \xi_t^i) - \sum_i (b_1^i / 2) (x_0^i)^2` (and `b_{T+1}^i = 0` at
  the terminal round); `dynamic_pricing_soc_reformulation` proves this exact identity and
  `dynamic_pricing_reformulation_counterexample` witnesses the discrepancy against `a / \xi`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2411_08355

/-! ### 1. Appendix A Dissimilarity Decoupling and Dynamic Multi-Product Pricing -/

section PracticalDissimilarity

/-- Exact UAV swarm quadratic formation-control decoupling identity: for midpoint
`z = (1 / 2 : ℝ) • (p₁ + p₂)`, the two decoupled local penalties sum to
`kp * (‖p₁ - p₂‖ ^ 2 - d0 ^ 2) ^ 2`. -/
theorem uav_quad_dissim_decoupling {d : ℕ} (kp d0 : ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin d)) :
    let z : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (p₁ + p₂)
    (kp / 2) * (4 * ‖p₁ - z‖ ^ 2 - d0 ^ 2) ^ 2 +
        (kp / 2) * (4 * ‖p₂ - z‖ ^ 2 - d0 ^ 2) ^ 2 =
      kp * (‖p₁ - p₂‖ ^ 2 - d0 ^ 2) ^ 2 := by
  intro z
  have hp1 : p₁ - z = (1 / 2 : ℝ) • (p₁ - p₂) := by dsimp only [z]; module
  have hp2 : p₂ - z = (-(1 / 2 : ℝ)) • (p₁ - p₂) := by dsimp only [z]; module
  have h1 : 4 * ‖p₁ - z‖ ^ 2 = ‖p₁ - p₂‖ ^ 2 := by
    rw [hp1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; norm_num; ring
  have h2 : 4 * ‖p₂ - z‖ ^ 2 = ‖p₁ - p₂‖ ^ 2 := by
    rw [hp2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; norm_num; ring
  rw [h1, h2]; ring

/-- Exact UAV swarm collision-avoidance normalized decoupling identity: whenever `p₁ ≠ p₂`,
setting `z = (1 / 2 : ℝ) • (p₁ + p₂)` yields
`(kp / 8) * (4 * ‖p₁ - z‖ ^ 2 - d0 ^ 2) ^ 2 / ‖p₁ - z‖ ^ 2 +`
`(kp / 8) * (4 * ‖p₂ - z‖ ^ 2 - d0 ^ 2) ^ 2 / ‖p₂ - z‖ ^ 2 =`
`kp * (‖p₁ - p₂‖ ^ 2 - d0 ^ 2) ^ 2 / ‖p₁ - p₂‖ ^ 2`. -/
theorem uav_norm_dissim_decoupling {d : ℕ} (kp d0 : ℝ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)} (hne : p₁ ≠ p₂) :
    let z : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (p₁ + p₂)
    (kp / 8) * (4 * ‖p₁ - z‖ ^ 2 - d0 ^ 2) ^ 2 / ‖p₁ - z‖ ^ 2 +
        (kp / 8) * (4 * ‖p₂ - z‖ ^ 2 - d0 ^ 2) ^ 2 / ‖p₂ - z‖ ^ 2 =
      kp * (‖p₁ - p₂‖ ^ 2 - d0 ^ 2) ^ 2 / ‖p₁ - p₂‖ ^ 2 := by
  intro z
  have hpos : 0 < ‖p₁ - p₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hp1 : p₁ - z = (1 / 2 : ℝ) • (p₁ - p₂) := by dsimp only [z]; module
  have hp2 : p₂ - z = (-(1 / 2 : ℝ)) • (p₁ - p₂) := by dsimp only [z]; module
  have h1 : ‖p₁ - z‖ ^ 2 = (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 := by
    rw [hp1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; norm_num
  have h2 : ‖p₂ - z‖ ^ 2 = (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 := by
    rw [hp2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; norm_num
  rw [h1, h2]; field_simp [hpos.ne']; ring

/-- Exact algebraic reformulation of dynamic multi-product pricing revenue maximization as a
smoothed online convex minimization problem. Under linear demand
`d t i = a t i - k t i * x t i - ∑ j ∈ G.neighborFinset i, η t i j * x t j + b t i * prev t i`
with `γ t i j = (η t j i + η t i j) / 2 ≤ 0` and
`ξ t i = k t i - (∑ j ∈ G.neighborFinset i, |γ t i j|) - (b t i + bNext t i) / 2 ≠ 0`
(where `bNext t i = b (t + 1) i` for `t + 1 < T` and `0` at `t = T - 1`),
the negated cumulative revenue `- ∑ t, ∑ i, x t i * d t i` equals the sum of strongly convex
quadratic hitting costs `ξ t i * (x t i - a t i / (2 * ξ t i)) ^ 2`, quadratic switching costs
`(b t i / 2) * (x t i - prev t i) ^ 2`, and undirected pairwise dissimilarity costs
`∑ e ∈ G.edgeFinset, |γ_e| * (x_u - x_v) ^ 2`, minus the `x`-independent offset
`∑ t, ∑ i, (a t i) ^ 2 / (4 * ξ t i) + ∑ i, (b 0 i / 2) * (x0 i) ^ 2`. -/
theorem dynamic_pricing_soc_reformulation {T N : ℕ} (hT : 1 ≤ T)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (a k b : Fin T → Fin N → ℝ) (η : Fin T → Fin N → Fin N → ℝ)
    (x0 : Fin N → ℝ) (x : Fin T → Fin N → ℝ)
    (hη_nonpos : ∀ t i j, G.Adj i j → η t j i + η t i j ≤ 0)
    (hξ_ne : ∀ t : Fin T, ∀ i : Fin N,
      let γ : Fin N → Fin N → ℝ := fun u v ↦ (η t v u + η t u v) / 2
      let bNext : ℝ := if h : t.val + 1 < T then b ⟨t.val + 1, h⟩ i else 0
      k t i - (∑ j ∈ G.neighborFinset i, |γ i j|) - (b t i + bNext) / 2 ≠ 0) :
    let prev : Fin T → Fin N → ℝ := fun t i ↦
      if t.val = 0 then x0 i else x ⟨t.val - 1, by omega⟩ i
    let d : Fin T → Fin N → ℝ := fun t i ↦
      a t i - k t i * x t i - (∑ j ∈ G.neighborFinset i, η t i j * x t j) + b t i * prev t i
    let γ : Fin T → Fin N → Fin N → ℝ := fun t i j ↦ (η t j i + η t i j) / 2
    let bNext : Fin T → Fin N → ℝ := fun t i ↦ if h : t.val + 1 < T then b ⟨t.val + 1, h⟩ i else 0
    let ξ : Fin T → Fin N → ℝ := fun t i ↦
      k t i - (∑ j ∈ G.neighborFinset i, |γ t i j|) - (b t i + bNext t i) / 2
    let edgeγ : Fin T → Sym2 (Fin N) → ℝ := fun t ↦
      Sym2.lift ⟨fun i j ↦ |γ t i j|, fun i j ↦ by simp only [γ, add_comm]⟩
    (- ∑ t : Fin T, ∑ i : Fin N, x t i * d t i) =
      ∑ t : Fin T, (∑ i : Fin N, ξ t i * (x t i - a t i / (2 * ξ t i)) ^ 2 +
        ∑ i : Fin N, (b t i / 2) * (x t i - prev t i) ^ 2 +
        ∑ e ∈ G.edgeFinset, edgeγ t e *
          Sym2.lift ⟨fun u v ↦ (x t u - x t v) ^ 2, fun u v ↦ by simp only [sub_sq_comm]⟩ e) -
      (∑ t : Fin T, ∑ i : Fin N, (a t i) ^ 2 / (4 * ξ t i) +
        ∑ i : Fin N, (b ⟨0, hT⟩ i / 2) * (x0 i) ^ 2) := by
  intro prev d γ bNext ξ edgeγ
  have hnb_eq : ∀ (t : Fin T) (F : Fin N → Fin N → ℝ),
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, F i j =
        ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then F i j else 0 := fun _ F ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  have hcross_eq : ∀ t : Fin T,
      ∑ i : Fin N, x t i * (∑ j ∈ G.neighborFinset i, η t i j * x t j) =
        ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, γ t i j * (x t i * x t j) := fun t ↦ by
    have h1 : ∑ i : Fin N, x t i * (∑ j ∈ G.neighborFinset i, η t i j * x t j) =
        ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then η t i j * (x t i * x t j) else 0 := by
      rw [← hnb_eq t (fun i j ↦ η t i j * (x t i * x t j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then η t i j * (x t i * x t j) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then η t j i * (x t i * x t j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : G.Adj i j
      · simp only [hadj, hadj.symm, ↓reduceIte, mul_comm (x t j) (x t i)]
      · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
        simp only [hadj, hadj', ↓reduceIte]
    rw [h1, hnb_eq t]
    have havg : (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then η t i j * (x t i * x t j) else 0) =
        (1 / 2 : ℝ) *
          ((∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then η t i j * (x t i * x t j) else 0) +
           (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then η t j i * (x t i * x t j) else 0)) := by
      rw [← hswap]; ring
    rw [havg, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte, γ]; ring
    · simp only [hadj, ↓reduceIte]; norm_num
  have hF_sum : ∀ (F : Fin N → Fin N → ℝ) (hF : ∀ u v, F u v = F v u),
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, F i j =
        2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := fun F hF ↦ by
    classical
    have hex : ∀ e : G.edgeFinset, ∃ p : Fin N × Fin N, s(p.1, p.2) = e.1 := fun e ↦ by
      obtain ⟨u, v⟩ := e.1; exact ⟨(u, v), rfl⟩
    let src : G.edgeFinset → Fin N := fun e ↦ (Classical.choose (hex e)).1
    let tgt : G.edgeFinset → Fin N := fun e ↦ (Classical.choose (hex e)).2
    have hspec : ∀ e : G.edgeFinset, s(src e, tgt e) = e.1 := fun e ↦
      Classical.choose_spec (hex e)
    have horient : G.IsGraphOrientation src tgt := by
      refine ⟨fun e ↦ ?_, fun e₁ e₂ he ↦ Subtype.ext (by rw [← hspec e₁, ← hspec e₂, he]),
        fun u v huv ↦ ?_⟩
      · have hmem : e.1 ∈ G.edgeSet := (G.mem_edgeFinset).1 e.2
        rw [← hspec e] at hmem; exact G.mem_edgeSet.1 hmem
      · let e : G.edgeFinset := ⟨s(u, v), (G.mem_edgeFinset).2 (G.mem_edgeSet.2 huv)⟩
        exact ⟨e, Sym2.eq_iff.1 (hspec e)⟩
    have he_term : ∀ i j : Fin N, (if G.Adj i j then F i j else 0) =
        ∑ e : G.edgeFinset, ((if src e = i ∧ tgt e = j then F i j else 0) +
          (if src e = j ∧ tgt e = i then F i j else 0)) := fun i j ↦ by
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte]
        obtain ⟨e₀, he₀⟩ := horient.2.2 i j hadj
        rw [Finset.sum_eq_single e₀]
        · rcases he₀ with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · simp [hs, ht, hadj.ne]
          · simp [hs, ht, hadj.ne.symm]
        · intro e _ hne
          have hs0 : s(src e₀, tgt e₀) = s(i, j) := by
            rcases he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
          have h1 : ¬ (src e = i ∧ tgt e = j) := fun ⟨hs, ht⟩ ↦
            hne (horient.2.1 e e₀ (by rw [hs, ht, hs0]))
          have h2 : ¬ (src e = j ∧ tgt e = i) := fun ⟨hs, ht⟩ ↦
            hne (horient.2.1 e e₀ (by rw [hs, ht, Sym2.eq_swap, hs0]))
          simp [h1, h2]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [hadj, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun e _ ↦ ?_
        have h1 : ¬ (src e = i ∧ tgt e = j) := by rintro ⟨rfl, rfl⟩; exact hadj (horient.1 e)
        have h2 : ¬ (src e = j ∧ tgt e = i) := by
          rintro ⟨rfl, rfl⟩; exact hadj (horient.1 e).symm
        simp [h1, h2]
    have hsingle : ∀ a b : Fin N,
        ∑ i : Fin N, ∑ j : Fin N, (if a = i ∧ b = j then F i j else 0) = F a b := fun a b ↦ by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hed_sum : ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then F i j else 0) =
        2 * ∑ e : G.edgeFinset, F (src e) (tgt e) := by
      simp_rw [he_term]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hcomm : ∀ i j : Fin N,
          (if src e = j ∧ tgt e = i then F i j else 0) =
            (if tgt e = i ∧ src e = j then F i j else 0) := fun i j ↦ by simp [and_comm]
      simp_rw [Finset.sum_add_distrib, hsingle (src e) (tgt e), hcomm, hsingle (tgt e) (src e),
        hF (tgt e) (src e)]
      ring
    have hbij : ∑ e : G.edgeFinset, F (src e) (tgt e) =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
      rw [← Finset.sum_coe_sort G.edgeFinset (fun e ↦ Sym2.lift ⟨F, hF⟩ e)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hs : Sym2.lift ⟨F, hF⟩ e.1 = F (src e) (tgt e) := by
        rw [← hspec e]; exact Sym2.lift_mk (f := ⟨F, hF⟩) (src e) (tgt e)
      exact hs.symm
    rw [hnb_eq ⟨0, hT⟩, hed_sum, hbij]
  have hedge_t : ∀ t : Fin T,
      ∑ e ∈ G.edgeFinset, edgeγ t e *
        Sym2.lift ⟨fun u v ↦ (x t u - x t v) ^ 2, fun u v ↦ by simp only [sub_sq_comm]⟩ e =
      ∑ i : Fin N, (∑ j ∈ G.neighborFinset i, |γ t i j|) * (x t i) ^ 2 +
        ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, γ t i j * (x t i * x t j) := fun t ↦ by
    have hsym_sq : ∀ u v : Fin N, |γ t u v| * (x t u - x t v) ^ 2 =
        |γ t v u| * (x t v - x t u) ^ 2 := fun u v ↦ by
      rw [show γ t u v = γ t v u from by simp [γ, add_comm], sub_sq_comm]
    have hlhs : ∑ e ∈ G.edgeFinset, edgeγ t e *
          Sym2.lift ⟨fun u v ↦ (x t u - x t v) ^ 2, fun u v ↦ by simp only [sub_sq_comm]⟩ e =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |γ t u v| * (x t u - x t v) ^ 2, hsym_sq⟩ e :=
      Finset.sum_congr rfl fun e _ ↦ Sym2.inductionOn e fun _ _ ↦ rfl
    have h2 : 2 * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ |γ t u v| * (x t u - x t v) ^ 2, hsym_sq⟩ e =
        ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t i - x t j) ^ 2 :=
      (hF_sum _ hsym_sq).symm
    have hsplit : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t i - x t j) ^ 2 =
        (∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t i) ^ 2) +
        (∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t j) ^ 2) -
        2 * ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t i * x t j) := by
      simp_rw [show ∀ a b : Fin N, |γ t a b| * (x t a - x t b) ^ 2 =
        (|γ t a b| * (x t a) ^ 2 + |γ t a b| * (x t b) ^ 2) -
          2 * (|γ t a b| * (x t a * x t b)) by intro _ _; ring,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hsym_j : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t j) ^ 2 =
        ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t i) ^ 2 := by
      rw [hnb_eq t (fun i j ↦ |γ t i j| * (x t j) ^ 2),
        hnb_eq t (fun i j ↦ |γ t i j| * (x t i) ^ 2), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : G.Adj i j
      · simp only [hadj, hadj.symm, ↓reduceIte, show γ t j i = γ t i j by simp [γ, add_comm]]
      · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
        simp only [hadj, hadj', ↓reduceIte]
    have hneg_abs : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t i * x t j) =
        - ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, γ t i j * (x t i * x t j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : γ t i j ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (hη_nonpos t i j ((G.mem_neighborFinset i j).1 hj)) (by norm_num)
      rw [abs_of_nonpos hle]; ring
    have hsum_i : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, |γ t i j| * (x t i) ^ 2 =
        ∑ i : Fin N, (∑ j ∈ G.neighborFinset i, |γ t i j|) * (x t i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    linarith [hlhs, h2, hsplit, hsym_j, hneg_abs, hsum_i]
  have hsw_tel : ∑ t : Fin T, ∑ i : Fin N, (b t i / 2) * (x t i - prev t i) ^ 2 -
        ∑ i : Fin N, (b ⟨0, hT⟩ i / 2) * (x0 i) ^ 2 =
      ∑ t : Fin T, ∑ i : Fin N,
        ((b t i + bNext t i) / 2 * (x t i) ^ 2 - b t i * x t i * prev t i) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun t i ↦ (b t i + bNext t i) / 2 * (x t i) ^ 2 -
        b t i * x t i * prev t i), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hquad_exp : ∑ t : Fin T, (b t i / 2) * (x t i - prev t i) ^ 2 =
        ∑ t : Fin T, (b t i / 2) * (x t i) ^ 2 - ∑ t : Fin T, b t i * x t i * prev t i +
          ∑ t : Fin T, (b t i / 2) * (prev t i) ^ 2 := by
      simp_rw [show ∀ t : Fin T, (b t i / 2) * (x t i - prev t i) ^ 2 =
        (b t i / 2) * (x t i) ^ 2 - b t i * x t i * prev t i + (b t i / 2) * (prev t i) ^ 2
        by intro _; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hshift : ∑ t : Fin T, (b t i / 2) * (prev t i) ^ 2 - (b ⟨0, hT⟩ i / 2) * (x0 i) ^ 2 =
        ∑ t : Fin T, (bNext t i / 2) * (x t i) ^ 2 := by
      let g : ℕ → ℝ := fun m ↦
        if hm : m < T then (b ⟨m, hm⟩ i / 2) * (prev ⟨m, hm⟩ i) ^ 2 else 0
      let gB : ℕ → ℝ := fun m ↦
        if hm : m < T then (bNext ⟨m, hm⟩ i / 2) * (x ⟨m, hm⟩ i) ^ 2 else 0
      have htel : ∑ t : Fin T, (bNext t i / 2) * (x t i) ^ 2 -
            ∑ t : Fin T, (b t i / 2) * (prev t i) ^ 2 =
          ∑ m ∈ Finset.range T, (g (m + 1) - g m) := by
        rw [(Finset.sum_congr rfl fun t _ ↦ by simp [gB, t.isLt]).trans
          (Fin.sum_univ_eq_sum_range gB T),
          (Finset.sum_congr rfl fun t _ ↦ by simp [g, t.isLt]).trans
          (Fin.sum_univ_eq_sum_range g T), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmT : m < T := Finset.mem_range.1 hm
        simp only [hmT, ↓reduceDIte, g, gB, bNext, prev]
        by_cases h1 : m + 1 < T
        · simp only [h1, ↓reduceDIte, Nat.succ_ne_zero m, ↓reduceIte, Nat.add_sub_cancel]
        · simp only [h1, ↓reduceDIte, zero_div, zero_mul, zero_sub]
      rw [Finset.sum_range_sub g T] at htel
      have hgT : g T = 0 := by simp [g]
      have hg0 : g 0 = (b ⟨0, hT⟩ i / 2) * (x0 i) ^ 2 := by
        have h0T : 0 < T := hT
        dsimp only [g, prev]; simp [h0T]
      rw [hgT, hg0, zero_sub] at htel; linarith
    have hsplit_r : ∑ t : Fin T, ((b t i + bNext t i) / 2 * (x t i) ^ 2 -
          b t i * x t i * prev t i) =
        ∑ t : Fin T, (b t i / 2) * (x t i) ^ 2 - ∑ t : Fin T, b t i * x t i * prev t i +
          ∑ t : Fin T, (bNext t i / 2) * (x t i) ^ 2 := by
      simp_rw [show ∀ t : Fin T, (b t i + bNext t i) / 2 * (x t i) ^ 2 -
          b t i * x t i * prev t i =
        (b t i / 2) * (x t i) ^ 2 - b t i * x t i * prev t i + (bNext t i / 2) * (x t i) ^ 2
        by intro _; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith [hquad_exp, hshift, hsplit_r]
  have hsq_comp : ∑ t : Fin T, ∑ i : Fin N, ξ t i * (x t i - a t i / (2 * ξ t i)) ^ 2 -
        ∑ t : Fin T, ∑ i : Fin N, (a t i) ^ 2 / (4 * ξ t i) =
      ∑ t : Fin T, ∑ i : Fin N, (ξ t i * (x t i) ^ 2 - a t i * x t i) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : ξ t i ≠ 0 := hξ_ne t i
    field_simp [hne]; ring
  have hrev : (- ∑ t : Fin T, ∑ i : Fin N, x t i * d t i) =
      ∑ t : Fin T, (- ∑ i : Fin N, x t i * (a t i - k t i * x t i + b t i * prev t i) +
        ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, γ t i j * (x t i * x t j)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hterm : ∑ i : Fin N, x t i * d t i =
        ∑ i : Fin N, x t i * (a t i - k t i * x t i + b t i * prev t i) -
          ∑ i : Fin N, x t i * (∑ j ∈ G.neighborFinset i, η t i j * x t j) := by
      simp_rw [d, show ∀ i : Fin N, x t i * (a t i - k t i * x t i -
        (∑ j ∈ G.neighborFinset i, η t i j * x t j) + b t i * prev t i) =
        x t i * (a t i - k t i * x t i + b t i * prev t i) -
          x t i * (∑ j ∈ G.neighborFinset i, η t i j * x t j) by intro _; ring,
        Finset.sum_sub_distrib]
    rw [hterm, hcross_eq t]; ring
  rw [hrev, Finset.sum_add_distrib]
  symm
  calc
    ∑ t : Fin T, (∑ i : Fin N, ξ t i * (x t i - a t i / (2 * ξ t i)) ^ 2 +
        ∑ i : Fin N, (b t i / 2) * (x t i - prev t i) ^ 2 +
        ∑ e ∈ G.edgeFinset, edgeγ t e *
          Sym2.lift ⟨fun u v ↦ (x t u - x t v) ^ 2, fun u v ↦ by simp only [sub_sq_comm]⟩ e) -
      (∑ t : Fin T, ∑ i : Fin N, (a t i) ^ 2 / (4 * ξ t i) +
        ∑ i : Fin N, (b ⟨0, hT⟩ i / 2) * (x0 i) ^ 2)
      = (∑ t : Fin T, ∑ i : Fin N, ξ t i * (x t i - a t i / (2 * ξ t i)) ^ 2 -
          ∑ t : Fin T, ∑ i : Fin N, (a t i) ^ 2 / (4 * ξ t i)) +
        (∑ t : Fin T, ∑ i : Fin N, (b t i / 2) * (x t i - prev t i) ^ 2 -
          ∑ i : Fin N, (b ⟨0, hT⟩ i / 2) * (x0 i) ^ 2) +
        (∑ t : Fin T, ∑ i : Fin N, (∑ j ∈ G.neighborFinset i, |γ t i j|) * (x t i) ^ 2) +
        ∑ t : Fin T, ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, γ t i j * (x t i * x t j) := by
          simp_rw [hedge_t, Finset.sum_add_distrib]; ring
    _ = ((∑ t : Fin T, ∑ i : Fin N, (ξ t i * (x t i) ^ 2 - a t i * x t i)) +
          (∑ t : Fin T, ∑ i : Fin N,
            ((b t i + bNext t i) / 2 * (x t i) ^ 2 - b t i * x t i * prev t i)) +
          ∑ t : Fin T, ∑ i : Fin N, (∑ j ∈ G.neighborFinset i, |γ t i j|) * (x t i) ^ 2) +
        ∑ t : Fin T, ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, γ t i j * (x t i * x t j) := by
          rw [hsq_comp, hsw_tel]
    _ = (∑ t : Fin T, - ∑ i : Fin N, x t i * (a t i - k t i * x t i + b t i * prev t i)) +
        ∑ t : Fin T, ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, γ t i j * (x t i * x t j) := by
          apply congrArg (· + ∑ t : Fin T, ∑ i : Fin N, ∑ j ∈ G.neighborFinset i,
            γ t i j * (x t i * x t j))
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [ξ]; ring

/-- Concrete counterexample on `K₂` (`T = 1, N = 2`, `a = 3 > 0`, `k = 2 > 0`, `b = 1 > 0`,
`η = -1/2 < 0`, `ξ = 1 > 0`, `x0 = 0`) witnessing that the negated cumulative revenue differs
from the paper's `ξ_t^i (x_t^i - a_t^i / ξ_t^i)^2` form at `main.tex:641` even up to any
`x`-independent additive constant `C : ℝ`. -/
theorem dynamic_pricing_reformulation_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let a : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 3
    let k : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 2
    let b : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let η : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ -(1 / 2)
    let x0 : Fin 2 → ℝ := fun _ ↦ 0
    let prev : (Fin 1 → Fin 2 → ℝ) → Fin 1 → Fin 2 → ℝ := fun x t i ↦
      if t.val = 0 then x0 i else x ⟨t.val - 1, by omega⟩ i
    let d : (Fin 1 → Fin 2 → ℝ) → Fin 1 → Fin 2 → ℝ := fun x t i ↦
      a t i - k t i * x t i - (∑ j ∈ G.neighborFinset i, η t i j * x t j) + b t i * prev x t i
    let γ : Fin 1 → Fin 2 → Fin 2 → ℝ := fun t i j ↦ (η t j i + η t i j) / 2
    let bNext : Fin 1 → Fin 2 → ℝ := fun t i ↦ if h : t.val + 1 < 1 then b ⟨t.val + 1, h⟩ i else 0
    let ξ : Fin 1 → Fin 2 → ℝ := fun t i ↦
      k t i - (∑ j ∈ G.neighborFinset i, |γ t i j|) - (b t i + bNext t i) / 2
    let edgeγ : Fin 1 → Sym2 (Fin 2) → ℝ := fun t ↦
      Sym2.lift ⟨fun i j ↦ |γ t i j|, fun i j ↦ by simp only [γ, η]⟩
    let paperObj : (Fin 1 → Fin 2 → ℝ) → ℝ := fun x ↦
      ∑ t : Fin 1, (∑ i : Fin 2, ξ t i * (x t i - a t i / ξ t i) ^ 2 +
        ∑ i : Fin 2, (b t i / 2) * (x t i - prev x t i) ^ 2 +
        ∑ e ∈ G.edgeFinset, edgeγ t e *
          Sym2.lift ⟨fun u v ↦ (x t u - x t v) ^ 2, fun u v ↦ by simp only [sub_sq_comm]⟩ e)
    (∃ u v : Fin 2, G.Adj u v) ∧
      (∀ t i, 0 < a t i ∧ 0 < k t i ∧ 0 < b t i ∧ 0 < ξ t i) ∧
      (∀ t i j, G.Adj i j → η t i j < 0) ∧
      ∀ C : ℝ, ∃ x : Fin 1 → Fin 2 → ℝ,
        (- ∑ t : Fin 1, ∑ i : Fin 2, x t i * d x t i) ≠ paperObj x + C := by
  intro G a k b η x0 prev d γ bNext ξ edgeγ paperObj
  have hadj01 : G.Adj 0 1 := by decide
  have hnb0 : G.neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp [G]
  have hnb1 : G.neighborFinset 1 = {0} := by ext j; fin_cases j <;> simp [G]
  have hξ_eq : ∀ t i, ξ t i = 1 := fun t i ↦ by
    fin_cases t; fin_cases i
    · change ξ 0 0 = 1
      simp only [ξ, k, γ, η, bNext, b, hnb0, Finset.sum_singleton]; norm_num
    · change ξ 0 1 = 1
      simp only [ξ, k, γ, η, bNext, b, hnb1, Finset.sum_singleton]; norm_num
  refine ⟨⟨0, 1, hadj01⟩, fun t i ↦ ⟨by norm_num [a], by norm_num [k], by norm_num [b],
    by rw [hξ_eq]; norm_num⟩, fun _ _ _ _ ↦ by norm_num [η], fun C ↦ ?_⟩
  let x₁ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 3 / 2
  let x₂ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 3
  have hdiff_const : ∀ (x : Fin 1 → Fin 2 → ℝ) (c : ℝ), (∀ t i, x t i = c) →
      (- ∑ t : Fin 1, ∑ i : Fin 2, x t i * d x t i) = 3 * c ^ 2 - 6 * c ∧
      paperObj x = 3 * c ^ 2 - 12 * c + 18 := fun x c hx ↦ by
    have hev : ∀ (t : Fin 1) (i : Fin 2), prev x t i = 0 := fun t i ↦ by
      fin_cases t; simp [prev, x0]
    have hneg_rev : (- ∑ t : Fin 1, ∑ i : Fin 2, x t i * d x t i) = 3 * c ^ 2 - 6 * c := by
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, d, hev, hnb0, hnb1, Finset.sum_singleton,
        a, k, η, b, hx]
      ring
    have hnb_sq : ∑ e ∈ G.edgeFinset, edgeγ 0 e *
        Sym2.lift ⟨fun u v ↦ (x 0 u - x 0 v) ^ 2, fun u v ↦ by simp only [sub_sq_comm]⟩ e = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      induction e using Sym2.inductionOn with
      | _ u v => simp [hx]
    have hpaper : paperObj x = 3 * c ^ 2 - 12 * c + 18 := by
      dsimp only [paperObj]
      rw [Fin.sum_univ_one, hnb_sq, add_zero]
      simp only [Fin.sum_univ_two, hξ_eq, a, b, hev, hx]
      ring
    exact ⟨hneg_rev, hpaper⟩
  obtain ⟨hr1, hp1⟩ := hdiff_const x₁ (3 / 2) (fun _ _ ↦ rfl)
  obtain ⟨hr2, hp2⟩ := hdiff_const x₂ 3 (fun _ _ ↦ rfl)
  by_cases h1 : (- ∑ t : Fin 1, ∑ i : Fin 2, x₁ t i * d x₁ t i) = paperObj x₁ + C
  · refine ⟨x₂, fun h2 ↦ ?_⟩
    rw [hr1, hp1] at h1; rw [hr2, hp2] at h2; linarith
  · exact ⟨x₁, h1⟩

end PracticalDissimilarity

end Papers.arxiv_2411_08355

end
