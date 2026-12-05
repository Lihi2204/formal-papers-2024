module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_10763.Defs
public import Papers.arxiv_2405_10763.ConvexConcave
public import Papers.arxiv_2405_10763.Ritap

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scaling Parameters, BPR Cost, and Wardrop KKT Characterization

Formalization of the scaling parameters (`ρ` and `η`), shortest-path baseline (`H_SP`), Bureau of
Public Roads (BPR) travel-time and congestion cost, and Wardrop's second principle with its
Karush–Kuhn–Tucker (KKT) characterization from Section 3 and Appendices F.2, G.1, and H.1 of
Harfouche, Piccioli, and Zdeborová (`arXiv:2405.10763v1`).

## Main declarations

- **Scaling parameters & shortest-path baseline (`\eqref{eq:rho}`, `\eqref{eq:eta}`)**:
  `Papers.arxiv_2405_10763.rhoParam`, `Papers.arxiv_2405_10763.etaParam`,
  `Papers.arxiv_2405_10763.avgEdgeFlow`,
  `Papers.arxiv_2405_10763.etaParam_eq_avg_offDiag_demand`,
  `Papers.arxiv_2405_10763.energy_id_eq_sum_length`,
  `Papers.arxiv_2405_10763.shortestPathConfig`,
  `Papers.arxiv_2405_10763.shortestPathConfig_isItapGlobalMin_id`.
- **BPR travel time and congestion cost**:
  `Papers.arxiv_2405_10763.bprTravelTime`, `Papers.arxiv_2405_10763.bprCost`,
  `Papers.arxiv_2405_10763.bprCost_strictMonoOn`,
  `Papers.arxiv_2405_10763.bprCost_strictConvexOn`,
  `Papers.arxiv_2405_10763.bprCost_hasDerivAt_zero`.
- **Wardrop's second principle & KKT (`\label{prop:wardrop_2_principle}`, Appendix H.1)**:
  `Papers.arxiv_2405_10763.pathMarginalCost`, `Papers.arxiv_2405_10763.minPathMarginalCost`,
  `Papers.arxiv_2405_10763.supportPaths`, `Papers.arxiv_2405_10763.activeDemandCount`,
  `Papers.arxiv_2405_10763.avgTapDegeneracy`,
  `Papers.arxiv_2405_10763.wardrop_second_principle`,
  `Papers.arxiv_2405_10763.SatisfiesTapKkt`,
  `Papers.arxiv_2405_10763.wardrop_second_principle_iff_kkt`,
  `Papers.arxiv_2405_10763.tapKkt_printed_sign_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`, Section 3 & Appendices
F.2, G.1, H.1):
- `\eqref{eq:rho}`, `\eqref{eq:eta}`, Section 3, Appendix G.1: `rhoParam`, `etaParam`,
  `avgEdgeFlow`, `etaParam_eq_avg_offDiag_demand`, `energy_id_eq_sum_length`,
  `shortestPathConfig_isItapGlobalMin_id`
- `\label{eq:BPR}` (Appendix F.2): `bprTravelTime`, `bprCost`, `bprCost_strictMonoOn`,
  `bprCost_strictConvexOn`, `bprCost_hasDerivAt_zero`
- `\label{prop:wardrop_2_principle}`, `\label{prop:wardrop_2_principle_app}` (Section 3.2 &
  Appendix H.1): `pathMarginalCost`, `minPathMarginalCost`, `supportPaths`, `activeDemandCount`,
  `avgTapDegeneracy`, `wardrop_second_principle`, `SatisfiesTapKkt`,
  `wardrop_second_principle_iff_kkt`, `tapKkt_printed_sign_counterexample`

## Formalization Notes

- In Appendix H.1 (`\eqref{eq:lagrangian_TAP}`–`\eqref{eq:same_traveltime_kkt_wardrop2}`), the
  displayed Lagrangian writes `+\sum \mu_{xy}^\pi h_{xy}^\pi` with `\mu_{xy}^\pi \ge 0` and
  stationarity `\sum_{e \in \pi} \phi'(I_e) + \lambda_{xy} + \mu_{xy}^\pi = 0`, which yields
  `\sum_{e \in \pi} \phi'(I_e) = -\lambda_{xy} - \mu_{xy}^\pi \le -\lambda_{xy}` (satisfied by
  suboptimal flows routing along longer paths, witnessed by `tapKkt_printed_sign_counterexample`).
  Using the standard KKT sign `-\sum \mu_{xy}^\pi h_{xy}^\pi` for nonnegativity constraints
  `h_{xy}^\pi \ge 0` gives stationarity
  `pathMarginalCost G φ' h.edgeFlow p + λ x y - μ x y p = 0`, making `SatisfiesTapKkt`
  equivalent to Wardrop's second principle (and equivalent to TAP optimality under convex
  differentiable edge costs).
-/

@[expose] public section

open Finset Papers.arxiv_2405_10763

/-! ### Section 1: Scaling parameters, shortest-path baseline, and average edge flow -/

/-- Effective congestion scaling parameter `ρ := 2 * M * log N / (N * d * log d)` measuring the
approximate average flow per edge in the sparse `O(1)`-flow regime. -/
noncomputable def Papers.arxiv_2405_10763.rhoParam (M N d : ℕ) : ℝ :=
  (2 * (M : ℝ) * Real.log N) / ((N : ℝ) * (d : ℝ) * Real.log d)

theorem Papers.arxiv_2405_10763.rhoParam_def (M N d : ℕ) :
    rhoParam M N d = (2 * (M : ℝ) * Real.log N) / ((N : ℝ) * (d : ℝ) * Real.log d) := rfl

private lemma Papers.arxiv_2405_10763.natCast_log_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hn)

/-- `rhoParam M N d` is unconditionally nonnegative for all `M, N, d : ℕ`. -/
theorem Papers.arxiv_2405_10763.rhoParam_nonneg (M N d : ℕ) : 0 ≤ rhoParam M N d := by
  rw [rhoParam_def]
  exact div_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) (natCast_log_nonneg N))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg d)) (natCast_log_nonneg d))

/-- `rhoParam M N d` is strictly positive whenever `0 < M`, `1 < N`, and `1 < d`. -/
theorem Papers.arxiv_2405_10763.rhoParam_pos {M N d : ℕ}
    (hM : 0 < M) (hN : 1 < N) (hd : 1 < d) : 0 < rhoParam M N d := by
  rw [rhoParam_def]
  have hN1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hd1 : (1 : ℝ) < (d : ℝ) := Nat.one_lt_cast.mpr hd
  exact div_pos
    (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hM)) (Real.log_pos hN1))
    (mul_pos (mul_pos (zero_lt_one.trans hN1) (zero_lt_one.trans hd1)) (Real.log_pos hd1))

/-- Dense-demand scaling parameter `η := M / (N * (N - 1))` measuring the expected number of
commuters per ordered pair of distinct vertices. -/
noncomputable def Papers.arxiv_2405_10763.etaParam (M N : ℕ) : ℝ :=
  (M : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))

theorem Papers.arxiv_2405_10763.etaParam_def (M N : ℕ) :
    etaParam M N = (M : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl

private lemma Papers.arxiv_2405_10763.natCast_mul_sub_one_nonneg (N : ℕ) :
    0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (Nat.one_le_cast.mpr hN))

/-- `etaParam M N` is unconditionally nonnegative for all `M, N : ℕ`. -/
theorem Papers.arxiv_2405_10763.etaParam_nonneg (M N : ℕ) : 0 ≤ etaParam M N := by
  rw [etaParam_def]
  exact div_nonneg (Nat.cast_nonneg M) (natCast_mul_sub_one_nonneg N)

/-- `etaParam M N` is strictly positive whenever `0 < M` and `1 < N`. -/
theorem Papers.arxiv_2405_10763.etaParam_pos {M N : ℕ} (hM : 0 < M) (hN : 1 < N) :
    0 < etaParam M N := by
  rw [etaParam_def]
  have hN1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  exact div_pos (Nat.cast_pos.mpr hM) (mul_pos (zero_lt_one.trans hN1) (sub_pos.mpr hN1))

/-- Average flow per edge `⟨I⟩ := (1 / |E|) ∑_{e ∈ E} I_e` of an edge flow `I` on `G`. -/
noncomputable def Papers.arxiv_2405_10763.avgEdgeFlow
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Sym2 V → ℝ) : ℝ :=
  (∑ e ∈ G.edgeFinset, I e) / (G.edgeFinset.card : ℝ)

theorem Papers.arxiv_2405_10763.avgEdgeFlow_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Sym2 V → ℝ) :
    avgEdgeFlow G I = (∑ e ∈ G.edgeFinset, I e) / (G.edgeFinset.card : ℝ) := rfl

/-- Average edge flow is nonnegative whenever `I` is nonnegative on `G.edgeFinset`. -/
theorem Papers.arxiv_2405_10763.avgEdgeFlow_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Sym2 V → ℝ} (hI : ∀ e ∈ G.edgeFinset, 0 ≤ I e) :
    0 ≤ avgEdgeFlow G I := by
  rw [avgEdgeFlow_def]
  exact div_nonneg (Finset.sum_nonneg hI) (Nat.cast_nonneg _)

/-- For a path configuration `π`, the average flow per edge equals the total path length divided
by `|E|`. -/
theorem Papers.arxiv_2405_10763.avgEdgeFlow_configEdgeFlow
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    avgEdgeFlow G (configEdgeFlow π) =
      (∑ μ : Fin M, ((π μ : G.Walk (od μ).1 (od μ).2).length : ℝ)) /
        (G.edgeFinset.card : ℝ) := by
  rw [avgEdgeFlow_def, sum_configEdgeFlow_eq_sum_length]

/-- When diagonal demands vanish (`D x x = 0`) and `∑ x, ∑ y, D x y = M`, `etaParam M N` equals
the average of off-diagonal demands `D x y` (`x ≠ y`) over all `N * (N - 1)` distinct ordered
vertex pairs. -/
theorem Papers.arxiv_2405_10763.etaParam_eq_avg_offDiag_demand
    {V : Type*} [Fintype V] (D : V → V → ℕ) {M : ℕ}
    (hdiag : ∀ x : V, D x x = 0) (hsum : ∑ x : V, ∑ y : V, D x y = M) :
    etaParam M (Fintype.card V) =
      (∑ x : V, ∑ y : V, by classical exact if x ≠ y then (D x y : ℝ) else 0) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  classical
  rw [etaParam_def]
  congr 1
  rw [← hsum]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    simp [hdiag x]
  · simp [hxy]

/-- Equivalent form of `etaParam_eq_avg_offDiag_demand` summing over
`(Finset.univ : Finset V).offDiag` and dividing by `(Finset.univ : Finset V).offDiag.card`. -/
theorem Papers.arxiv_2405_10763.etaParam_eq_offDiag_div_card
    {V : Type*} [Fintype V] (D : V → V → ℕ) {M : ℕ}
    (hdiag : ∀ x : V, D x x = 0) (hsum : ∑ x : V, ∑ y : V, D x y = M) :
    etaParam M (Fintype.card V) =
      (∑ z ∈ (Finset.univ : Finset V).offDiag, (D z.1 z.2 : ℝ)) /
        (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) := by
  classical
  rw [etaParam_eq_avg_offDiag_demand D hdiag hsum]
  have hoff : (Finset.univ : Finset V).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter (fun z : V × V ↦ z.1 ≠ z.2) := by
    ext z
    simp [Finset.mem_offDiag]
  have hnum :
      (∑ z ∈ (Finset.univ : Finset V).offDiag, (D z.1 z.2 : ℝ)) =
        ∑ x : V, ∑ y : V, if x ≠ y then (D x y : ℝ) else 0 := by
    rw [hoff, Finset.sum_filter, Finset.sum_product]
  have hden :
      (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      ring
  rw [hnum, hden]

/-- For the non-interacting linear cost `φ = id` (`γ = 1`), the congestion energy of any path
configuration `π` equals the sum of path lengths `∑ μ, (π μ).length`. -/
theorem Papers.arxiv_2405_10763.energy_id_eq_sum_length
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    energy G id (configEdgeFlow π) =
      ∑ μ : Fin M, ((π μ : G.Walk (od μ).1 (od μ).2).length : ℝ) := by
  rw [energy_def]
  simp only [id_eq]
  exact sum_configEdgeFlow_eq_sum_length π

/-- Canonical shortest-path configuration `π_SP` selecting a minimum-length simple path for each
origin-destination pair `(od μ).1, (od μ).2`. -/
noncomputable def Papers.arxiv_2405_10763.shortestPathConfig
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (hconn : ∀ μ : Fin M, Nonempty (G.Path (od μ).1 (od μ).2)) :
    ∀ μ : Fin M, G.Path (od μ).1 (od μ).2 := by
  classical
  exact fun μ ↦ Classical.choose (Finset.exists_min_image
    (Finset.univ : Finset (G.Path (od μ).1 (od μ).2))
    (fun q : G.Path (od μ).1 (od μ).2 ↦ (q : G.Walk (od μ).1 (od μ).2).length)
    (Finset.univ_nonempty_iff.mpr (hconn μ)))

/-- Every path in `shortestPathConfig G od hconn` minimizes walk length among all simple paths
between its endpoints. -/
theorem Papers.arxiv_2405_10763.shortestPathConfig_length_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (hconn : ∀ μ : Fin M, Nonempty (G.Path (od μ).1 (od μ).2))
    (μ : Fin M) (q : G.Path (od μ).1 (od μ).2) :
    (shortestPathConfig G od hconn μ : G.Walk (od μ).1 (od μ).2).length ≤
      (q : G.Walk (od μ).1 (od μ).2).length := by
  classical
  exact (Classical.choose_spec (Finset.exists_min_image
    (Finset.univ : Finset (G.Path (od μ).1 (od μ).2))
    (fun r : G.Path (od μ).1 (od μ).2 ↦ (r : G.Walk (od μ).1 (od μ).2).length)
    (Finset.univ_nonempty_iff.mpr (hconn μ)))).2 q (Finset.mem_univ q)

/-- Any configuration `π` whose components have minimal length among simple paths between their
endpoints achieves `IsItapGlobalMin` for the linear non-interacting cost `φ = id` (`H_SP`). -/
theorem Papers.arxiv_2405_10763.isItapGlobalMin_id_of_minimal_length
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2)
    (hmin : ∀ (μ : Fin M) (q : G.Path (od μ).1 (od μ).2),
      (π μ : G.Walk (od μ).1 (od μ).2).length ≤ (q : G.Walk (od μ).1 (od μ).2).length) :
    IsItapGlobalMin G id (demandMatrixOfOD od) (configEdgeFlow π) := by
  refine ⟨⟨itapPathFlowOfConfig od π, ?_⟩, ?_⟩
  · ext e
    exact (itapPathFlowOfConfig_edgeFlow od π e).symm
  · rintro I' ⟨h', rfl⟩
    obtain ⟨π', _, hflow⟩ := exists_config_of_itapPathFlow od h'
    rw [← hflow, energy_id_eq_sum_length G π, energy_id_eq_sum_length G π']
    exact Finset.sum_le_sum fun μ _ ↦ Nat.cast_le.mpr (hmin μ (π' μ))

/-- The shortest-path baseline `shortestPathConfig G od hconn` achieves `IsItapGlobalMin` for the
linear non-interacting cost `φ = id` (`H_SP` optimality). -/
theorem Papers.arxiv_2405_10763.shortestPathConfig_isItapGlobalMin_id
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (hconn : ∀ μ : Fin M, Nonempty (G.Path (od μ).1 (od μ).2)) :
    IsItapGlobalMin G id (demandMatrixOfOD od)
      (configEdgeFlow (shortestPathConfig G od hconn)) :=
  isItapGlobalMin_id_of_minimal_length G (shortestPathConfig G od hconn)
    (shortestPathConfig_length_le G od hconn)

/-! ### Section 2: BPR travel time and congestion cost -/

/-- Bureau of Public Roads (BPR) edge travel-time function
`f(x) = t₀ * (1 + α * (x / c) ^ β)`. -/
noncomputable def Papers.arxiv_2405_10763.bprTravelTime (t₀ α β c x : ℝ) : ℝ :=
  t₀ * (1 + α * (x / c) ^ β)

theorem Papers.arxiv_2405_10763.bprTravelTime_def (t₀ α β c x : ℝ) :
    bprTravelTime t₀ α β c x = t₀ * (1 + α * (x / c) ^ β) := rfl

@[simp]
theorem Papers.arxiv_2405_10763.bprTravelTime_zero
    (t₀ α : ℝ) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    bprTravelTime t₀ α β c 0 = t₀ := by
  rw [bprTravelTime_def, zero_div, Real.zero_rpow hβ.ne', mul_zero, add_zero, mul_one]

/-- Total edge congestion cost `φ(x) = x * bprTravelTime t₀ α β c x` associated with the BPR
travel-time function. -/
noncomputable def Papers.arxiv_2405_10763.bprCost (t₀ α β c x : ℝ) : ℝ :=
  x * bprTravelTime t₀ α β c x

theorem Papers.arxiv_2405_10763.bprCost_def (t₀ α β c x : ℝ) :
    bprCost t₀ α β c x = x * bprTravelTime t₀ α β c x := rfl

@[simp]
theorem Papers.arxiv_2405_10763.bprCost_zero (t₀ α β c : ℝ) :
    bprCost t₀ α β c 0 = 0 := by
  rw [bprCost_def, zero_mul]

/-- For positive parameters `t₀, α, c > 0` and `0 ≤ β`, `bprCost t₀ α β c` is strictly monotone
increasing on `[0, ∞)`. -/
theorem Papers.arxiv_2405_10763.bprCost_strictMonoOn
    {t₀ α β c : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (hc : 0 < c) (hβ : 0 ≤ β) :
    StrictMonoOn (bprCost t₀ α β c) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [bprCost_def, bprCost_def, bprTravelTime_def, bprTravelTime_def]
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [zero_mul]
    have hy_pos : 0 < y := hxy
    have hpow : 0 < (y / c) ^ β := Real.rpow_pos_of_pos (div_pos hy_pos hc) β
    exact mul_pos hy_pos (mul_pos ht₀ (by linarith [mul_pos hα hpow]))
  · have hdiv_lt : x / c < y / c := div_lt_div_of_pos_right hxy hc
    have hpow_le : (x / c) ^ β ≤ (y / c) ^ β :=
      Real.rpow_le_rpow (div_nonneg hx_pos.le hc.le) hdiv_lt.le hβ
    have hf_pos : 0 < t₀ * (1 + α * (x / c) ^ β) :=
      mul_pos ht₀ (by linarith [mul_pos hα (Real.rpow_pos_of_pos (div_pos hx_pos hc) β)])
    have hf_le : t₀ * (1 + α * (x / c) ^ β) ≤ t₀ * (1 + α * (y / c) ^ β) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hpow_le hα.le]) ht₀.le
    exact mul_lt_mul_of_pos_of_nonneg' hxy hf_le hf_pos (hx_pos.trans hxy).le

/-- For positive parameters `t₀, α, c > 0` and `1 ≤ β`, `bprCost t₀ α β c` is strictly convex on
`[0, ∞)`. -/
theorem Papers.arxiv_2405_10763.bprCost_strictConvexOn
    {t₀ α β c : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (hc : 0 < c) (hβ : 1 ≤ β) :
    StrictConvexOn ℝ (Set.Ici 0) (bprCost t₀ α β c) := by
  let k : ℝ := t₀ * α / c ^ β
  have hk : 0 < k := div_pos (mul_pos ht₀ hα) (Real.rpow_pos_of_pos hc β)
  let g : ℝ → ℝ := fun x ↦ t₀ * x + k * x ^ (β + 1)
  have hg_conv : StrictConvexOn ℝ (Set.Ici 0) g := by
    have hlin : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ t₀ * x) :=
      (convexOn_id (convex_Ici 0)).smul ht₀.le
    have hpow : StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (β + 1)) :=
      strictConvexOn_rpow (by linarith)
    have hkpow : StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ k * x ^ (β + 1)) := by
      refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
      simpa [smul_eq_mul, mul_add, mul_left_comm] using
        mul_lt_mul_of_pos_left (hpow.2 hx hy hxy ha hb hab) hk
    exact hlin.add_strictConvexOn hkpow
  have heq : Set.EqOn (bprCost t₀ α β c) g (Set.Ici 0) := by
    intro x hx
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    rw [bprCost_def, bprTravelTime_def]
    dsimp only [g, k]
    rw [Real.div_rpow hx0 hc.le, Real.rpow_add_one' hx0 (by linarith)]
    field_simp [(Real.rpow_pos_of_pos hc β).ne']
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [heq hx, heq hy, heq (convex_Ici 0 hx hy ha.le hb.le hab)]
  exact hg_conv.2 hx hy hxy ha hb hab

/-- At `x = 0`, for any `0 < β`, `bprCost t₀ α β c` has right derivative `t₀` along `[0, ∞)`. -/
theorem Papers.arxiv_2405_10763.bprCost_hasDerivAt_zero
    (t₀ α c : ℝ) {β : ℝ} (hβ : 0 < β) :
    HasDerivWithinAt (bprCost t₀ α β c) t₀ (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcont : Continuous (fun y : ℝ ↦ t₀ * (1 + α * (y / c) ^ β)) :=
    continuous_const.mul (continuous_const.add
      (continuous_const.mul ((continuous_id.div_const c).rpow_const (fun _ ↦ Or.inr hβ.le))))
  have hlim : Filter.Tendsto (fun y : ℝ ↦ t₀ * (1 + α * (y / c) ^ β))
      (nhdsWithin 0 (Set.Ici 0 \ {0})) (nhds t₀) := by
    have htend : Filter.Tendsto (fun y : ℝ ↦ t₀ * (1 + α * (y / c) ^ β))
        (nhds 0) (nhds t₀) := by
      convert hcont.continuousAt.tendsto using 2
      simp [hβ.ne']
    exact htend.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : y ≠ 0 := hy.2
  rw [slope_def_field, bprCost_zero, sub_zero, sub_zero, bprCost_def, bprTravelTime_def,
    mul_div_cancel_left₀ _ hy0]

/-! ### Section 3: Wardrop's second principle and KKT characterization -/

/-- Marginal path cost `∑_{e ∈ p} φ'(I_e)` along a simple path `p : G.Path x y` at edge flow
`I`. -/
noncomputable def Papers.arxiv_2405_10763.pathMarginalCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (p : G.Path x y) : ℝ :=
  ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * φ' (I e)

theorem Papers.arxiv_2405_10763.pathMarginalCost_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (p : G.Path x y) :
    pathMarginalCost G φ' I p = ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * φ' (I e) := rfl

theorem Papers.arxiv_2405_10763.pathMarginalCost_eq_fwPathCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (p : G.Path x y) :
    pathMarginalCost G φ' I p = fwPathCost G (fun e ↦ φ' (I e)) p := by
  rw [pathMarginalCost_def, fwPathCost_def]

theorem Papers.arxiv_2405_10763.sum_deriv_mul_edgeFlow_eq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {D : V → V → ℝ} (h : TapPathFlow G D) :
    ∑ e ∈ G.edgeFinset, φ' (I e) * h.edgeFlow e =
      ∑ x : V, ∑ y : V, ∑ p : G.Path x y,
        h.flow x y p * pathMarginalCost G φ' I p := by
  simp_rw [TapPathFlow.edgeFlow_def, pathMarginalCost_def, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Minimum marginal path cost `min_{p ∈ Π_{xy}} ∑_{e ∈ p} φ'(I_e)` over all simple paths from
`x` to `y`. -/
noncomputable def Papers.arxiv_2405_10763.minPathMarginalCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) (x y : V) (hconn : Nonempty (G.Path x y)) : ℝ := by
  classical
  exact (Finset.univ.image (pathMarginalCost G φ' I : G.Path x y → ℝ)).min'
    (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr hconn))

theorem Papers.arxiv_2405_10763.minPathMarginalCost_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) (x y : V) (hconn : Nonempty (G.Path x y)) :
    minPathMarginalCost G φ' I x y hconn = by
      classical
      exact (Finset.univ.image (pathMarginalCost G φ' I : G.Path x y → ℝ)).min'
        (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr hconn)) := rfl

theorem Papers.arxiv_2405_10763.minPathMarginalCost_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (hconn : Nonempty (G.Path x y))
    (q : G.Path x y) :
    minPathMarginalCost G φ' I x y hconn ≤ pathMarginalCost G φ' I q := by
  classical
  rw [minPathMarginalCost_def]
  exact Finset.min'_le _ (pathMarginalCost G φ' I q)
    (Finset.mem_image_of_mem _ (Finset.mem_univ q))

theorem Papers.arxiv_2405_10763.le_minPathMarginalCost_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (hconn : Nonempty (G.Path x y)) (c : ℝ) :
    c ≤ minPathMarginalCost G φ' I x y hconn ↔
      ∀ q : G.Path x y, c ≤ pathMarginalCost G φ' I q := by
  classical
  rw [minPathMarginalCost_def, Finset.le_min'_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Set `S_{xy}(I) = argmin_{p ∈ Π_{xy}} ∑_{e ∈ p} φ'(I_e)` of Wardrop support paths between
`x` and `y`. -/
noncomputable def Papers.arxiv_2405_10763.supportPaths
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) (x y : V) : Finset (G.Path x y) := by
  classical
  exact Finset.univ.filter
    (fun p : G.Path x y ↦ ∀ q : G.Path x y, pathMarginalCost G φ' I p ≤ pathMarginalCost G φ' I q)

theorem Papers.arxiv_2405_10763.supportPaths_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) (x y : V) :
    supportPaths G φ' I x y = by
      classical
      exact Finset.univ.filter
        (fun p : G.Path x y ↦
          ∀ q : G.Path x y, pathMarginalCost G φ' I p ≤ pathMarginalCost G φ' I q) := rfl

theorem Papers.arxiv_2405_10763.mem_supportPaths_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (p : G.Path x y) :
    p ∈ supportPaths G φ' I x y ↔
      ∀ q : G.Path x y, pathMarginalCost G φ' I p ≤ pathMarginalCost G φ' I q := by
  classical
  simp only [supportPaths_def, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Papers.arxiv_2405_10763.mem_supportPaths_iff_eq_min
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (p : G.Path x y) :
    p ∈ supportPaths G φ' I x y ↔
      pathMarginalCost G φ' I p = minPathMarginalCost G φ' I x y ⟨p⟩ := by
  rw [mem_supportPaths_iff]
  exact ⟨fun hle ↦ le_antisymm ((le_minPathMarginalCost_iff G φ' I ⟨p⟩ _).mpr hle)
    (minPathMarginalCost_le G φ' I ⟨p⟩ p),
    fun heq q ↦ heq ▸ minPathMarginalCost_le G φ' I ⟨p⟩ q⟩

theorem Papers.arxiv_2405_10763.supportPaths_nonempty
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (hconn : Nonempty (G.Path x y)) :
    (supportPaths G φ' I x y).Nonempty := by
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image
    (Finset.univ : Finset (G.Path x y)) (pathMarginalCost G φ' I)
    (Finset.univ_nonempty_iff.mpr hconn)
  exact ⟨p, (mem_supportPaths_iff G φ' I p).mpr fun q ↦ hp q (Finset.mem_univ q)⟩

theorem Papers.arxiv_2405_10763.card_supportPaths_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {x y : V} (hconn : Nonempty (G.Path x y)) :
    0 < (supportPaths G φ' I x y).card :=
  (supportPaths_nonempty G φ' I hconn).card_pos

/-- Number `Q := ∑_{x, y} 𝕀[D x y > 0]` of active origin-destination pairs. -/
noncomputable def Papers.arxiv_2405_10763.activeDemandCount
    {V : Type*} [Fintype V] (D : V → V → ℝ) : ℕ := by
  classical exact #{z : V × V | 0 < D z.1 z.2}

theorem Papers.arxiv_2405_10763.activeDemandCount_def
    {V : Type*} [Fintype V] (D : V → V → ℝ) :
    activeDemandCount D = by classical exact #{z : V × V | 0 < D z.1 z.2} := rfl

theorem Papers.arxiv_2405_10763.activeDemandCount_cast_eq_sum
    {V : Type*} [Fintype V] (D : V → V → ℝ) :
    (activeDemandCount D : ℝ) =
      ∑ x : V, ∑ y : V, by classical exact if 0 < D x y then (1 : ℝ) else 0 := by
  classical
  rw [activeDemandCount_def, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- Average TAP path degeneracy `K := (1 / Q) ∑_{x, y} 𝕀[D x y > 0] |S_{xy}(I)|`. -/
noncomputable def Papers.arxiv_2405_10763.avgTapDegeneracy
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) (D : V → V → ℝ) : ℝ :=
  (∑ x : V, ∑ y : V, by
    classical exact if 0 < D x y then ((supportPaths G φ' I x y).card : ℝ) else 0) /
    (activeDemandCount D : ℝ)

theorem Papers.arxiv_2405_10763.avgTapDegeneracy_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) (D : V → V → ℝ) :
    avgTapDegeneracy G φ' I D =
      (∑ x : V, ∑ y : V, by
        classical exact if 0 < D x y then ((supportPaths G φ' I x y).card : ℝ) else 0) /
        (activeDemandCount D : ℝ) := rfl

theorem Papers.arxiv_2405_10763.one_le_avgTapDegeneracy_of_conn
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {D : V → V → ℝ}
    (hQ : 0 < activeDemandCount D)
    (hconn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y)) :
    1 ≤ avgTapDegeneracy G φ' I D := by
  classical
  rw [avgTapDegeneracy_def, one_le_div (Nat.cast_pos.mpr hQ), activeDemandCount_cast_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hpos
  · exact Nat.one_le_cast.mpr (card_supportPaths_pos G φ' I (hconn x y hpos))
  · exact le_rfl

private noncomputable def Papers.arxiv_2405_10763.shiftSinglePathFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p q : G.Path x y) (hpq : p ≠ q) :
    TapPathFlow G D where
  flow x' y' r := by
    classical
    exact if hx : x' = x then
      if hy : y' = y then
        if hx ▸ hy ▸ r = q then h.flow x y q + h.flow x y p
        else if hx ▸ hy ▸ r = p then 0
        else h.flow x' y' r
      else h.flow x' y' r
    else h.flow x' y' r
  nonneg x' y' r := by
    classical
    split_ifs
    · exact add_nonneg (h.nonneg x y q) (h.nonneg x y p)
    · exact le_rfl
    · exact h.nonneg x' y' r
    · exact h.nonneg x' y' r
    · exact h.nonneg x' y' r
  demand_eq x' y' := by
    classical
    by_cases hx : x' = x
    · subst hx
      by_cases hy : y' = y
      · subst hy
        simp only [↓reduceDIte]
        have hp_mem : p ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ hp_mem]
        simp only [↓reduceIte, hpq]
        have hrest :
            (∑ r ∈ (Finset.univ.erase q).erase p,
              if r = q then h.flow x' y' q + h.flow x' y' p
              else if r = p then 0
              else h.flow x' y' r) =
              ∑ r ∈ (Finset.univ.erase q).erase p, h.flow x' y' r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
          have hrq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hrq, hrp]
        rw [hrest]
        have horig := h.demand_eq x' y'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ hp_mem] at horig
        linarith
      · have hcongr : (∑ r : G.Path x' y',
            if hx' : x' = x' then
              if hy' : y' = y then
                if hx' ▸ hy' ▸ r = q then h.flow x' y q + h.flow x' y p
                else if hx' ▸ hy' ▸ r = p then 0
                else h.flow x' y' r
              else h.flow x' y' r
            else h.flow x' y' r) = ∑ r : G.Path x' y', h.flow x' y' r :=
          Finset.sum_congr rfl fun r _ ↦ by simp [hy]
        rw [hcongr, h.demand_eq]
    · have hcongr : (∑ r : G.Path x' y',
          if hx' : x' = x then
            if hy' : y' = y then
              if hx' ▸ hy' ▸ r = q then h.flow x y q + h.flow x y p
              else if hx' ▸ hy' ▸ r = p then 0
              else h.flow x' y' r
            else h.flow x' y' r
          else h.flow x' y' r) = ∑ r : G.Path x' y', h.flow x' y' r :=
        Finset.sum_congr rfl fun r _ ↦ by simp [hx]
      rw [hcongr, h.demand_eq]

private lemma Papers.arxiv_2405_10763.shiftSinglePathFlow_edgeFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p q : G.Path x y) (hpq : p ≠ q)
    (e : Sym2 V) :
    (shiftSinglePathFlow h x y p q hpq).edgeFlow e =
      h.edgeFlow e + h.flow x y p * (pathEdgeIndicator q e - pathEdgeIndicator p e) := by
  classical
  rw [TapPathFlow.edgeFlow_def, TapPathFlow.edgeFlow_def]
  have hsub :
      (∑ x' : V, ∑ y' : V, ∑ r : G.Path x' y',
        pathEdgeIndicator r e * (shiftSinglePathFlow h x y p q hpq).flow x' y' r) -
      (∑ x' : V, ∑ y' : V, ∑ r : G.Path x' y',
        pathEdgeIndicator r e * h.flow x' y' r) =
      h.flow x y p * (pathEdgeIndicator q e - pathEdgeIndicator p e) := by
    simp_rw [← Finset.sum_sub_distrib]
    have hx_other : ∀ x' : V, x' ≠ x → (∑ y' : V, ∑ r : G.Path x' y',
        (pathEdgeIndicator r e * (shiftSinglePathFlow h x y p q hpq).flow x' y' r -
          pathEdgeIndicator r e * h.flow x' y' r)) = 0 := fun x' hx' ↦
      Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        dsimp only [shiftSinglePathFlow]
        simp [hx']
    have hy_other : ∀ y' : V, y' ≠ y → (∑ r : G.Path x y',
        (pathEdgeIndicator r e * (shiftSinglePathFlow h x y p q hpq).flow x y' r -
          pathEdgeIndicator r e * h.flow x y' r)) = 0 := fun y' hy' ↦
      Finset.sum_eq_zero fun r _ ↦ by
        dsimp only [shiftSinglePathFlow]
        simp [hy']
    rw [Finset.sum_eq_single x (fun x' _ hx' ↦ hx_other x' hx') (by simp),
      Finset.sum_eq_single y (fun y' _ hy' ↦ hy_other y' hy') (by simp)]
    have hp_mem : p ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ hp_mem]
    have hrest : (∑ r ∈ (Finset.univ.erase q).erase p,
        (pathEdgeIndicator r e * (shiftSinglePathFlow h x y p q hpq).flow x y r -
          pathEdgeIndicator r e * h.flow x y r)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hrq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      dsimp only [shiftSinglePathFlow]
      simp [hrq, hrp]
    rw [hrest]
    dsimp only [shiftSinglePathFlow]
    simp only [↓reduceDIte, ↓reduceIte, hpq]
    ring
  linarith

private lemma Papers.arxiv_2405_10763.variational_ineq_of_isTapLocalMin
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℝ} {I I' : Sym2 V → ℝ}
    (hloc : IsTapLocalMin G φ D I)
    (hderiv : ∀ e ∈ G.edgeFinset, HasDerivWithinAt φ (φ' (I e)) (Set.Ici 0) (I e))
    (hI' : IsTapFeasibleEdgeFlow G D I') :
    0 ≤ ∑ e ∈ G.edgeFinset, φ' (I e) * (I' e - I e) := by
  obtain ⟨h, rfl⟩ := hloc.1
  obtain ⟨h', rfl⟩ := hI'
  have hex : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t ≤ 1 / ((n : ℝ) + 2) ∧
      energy G φ h.edgeFlow ≤
        energy G φ (fun e ↦ h.edgeFlow e + t * (h'.edgeFlow e - h.edgeFlow e)) := by
    intro n
    let δ : ℝ := 1 / ((n : ℝ) + 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hIδ : IsTapFeasibleEdgeFlow G D (δ • h'.edgeFlow + (1 - δ) • h.edgeFlow) :=
      isTapFeasibleEdgeFlow_convex G D ⟨h', rfl⟩ ⟨h, rfl⟩
        hδ_pos.le (sub_nonneg.mpr hδ_le) (add_sub_cancel δ 1)
    obtain ⟨ε, hε_pos, hε_le, hle⟩ := hloc.2 _ hIδ
    refine ⟨ε * δ, mul_pos hε_pos hδ_pos, mul_le_of_le_one_left hδ_pos.le hε_le, ?_⟩
    have hcongr : (fun e ↦ ε * (δ • h'.edgeFlow + (1 - δ) • h.edgeFlow) e +
        (1 - ε) * h.edgeFlow e) =
        (fun e ↦ h.edgeFlow e + (ε * δ) * (h'.edgeFlow e - h.edgeFlow e)) := by
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hcongr] at hle
  choose η hη_pos hη_le hη_energy using hex
  have hη_lt : ∀ n : ℕ, η n < 1 := fun n ↦
    lt_of_le_of_lt (hη_le n) (by rw [div_lt_one (by positivity)]; linarith)
  have hη_mem : ∀ n : ℕ, η n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ ⟨hη_pos n, hη_lt n⟩
  have hη_tendsto0 : Filter.Tendsto η Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp only [Function.comp_apply]
          push_cast
          ring)
      (fun n ↦ (hη_pos n).le) hη_le
  have hη_within : Filter.Tendsto η Filter.atTop (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_tendsto0
      (Filter.Eventually.of_forall hη_mem)
  let E : ℝ → ℝ := fun t ↦
    ∑ e ∈ G.edgeFinset, φ (h.edgeFlow e + t * (h'.edgeFlow e - h.edgeFlow e))
  have hE_deriv : HasDerivWithinAt E
      (∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * (h'.edgeFlow e - h.edgeFlow e))
      (Set.Ioo (0 : ℝ) 1) 0 := by
    refine HasDerivWithinAt.fun_sum fun e he ↦ ?_
    have hmaps : Set.MapsTo (fun t : ℝ ↦ h.edgeFlow e + t * (h'.edgeFlow e - h.edgeFlow e))
        (Set.Ioo 0 1) (Set.Ici 0) := by
      intro t ht
      rw [Set.mem_Ici]
      dsimp only
      have hrew : h.edgeFlow e + t * (h'.edgeFlow e - h.edgeFlow e) =
          t * h'.edgeFlow e + (1 - t) * h.edgeFlow e := by ring
      rw [hrew]
      exact add_nonneg (mul_nonneg ht.1.le (h'.edgeFlow_nonneg e))
        (mul_nonneg (sub_nonneg.mpr ht.2.le) (h.edgeFlow_nonneg e))
    have hg : HasDerivWithinAt (fun t : ℝ ↦ h.edgeFlow e + t * (h'.edgeFlow e - h.edgeFlow e))
        (h'.edgeFlow e - h.edgeFlow e) (Set.Ioo 0 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
        (h'.edgeFlow e - h.edgeFlow e)).const_add (h.edgeFlow e)).hasDerivWithinAt
    have hderiv0 : HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0)
        (h.edgeFlow e + 0 * (h'.edgeFlow e - h.edgeFlow e)) := by
      simpa using hderiv e he
    exact hderiv0.comp 0 hg hmaps
  have hslope_tendsto : Filter.Tendsto (fun n ↦ slope E 0 (η n)) Filter.atTop
      (nhds (∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * (h'.edgeFlow e - h.edgeFlow e))) := by
    have hts := hasDerivWithinAt_iff_tendsto_slope.mp hE_deriv
    have hset : Set.Ioo (0 : ℝ) 1 \ {0} = Set.Ioo (0 : ℝ) 1 :=
      Set.sdiff_singleton_eq_self (by simp)
    rw [hset] at hts
    exact hts.comp hη_within
  have hslope_nonneg : ∀ n : ℕ, 0 ≤ slope E 0 (η n) := by
    intro n
    rw [slope_def_field, sub_zero]
    have hE0 : E 0 = energy G φ h.edgeFlow := by simp [E, energy_def]
    have hEn : E (η n) =
        energy G φ (fun e ↦ h.edgeFlow e + η n * (h'.edgeFlow e - h.edgeFlow e)) := by
      simp [E, energy_def]
    exact div_nonneg (sub_nonneg.mpr (hE0 ▸ hEn ▸ hη_energy n)) (hη_pos n).le
  exact ge_of_tendsto hslope_tendsto (Filter.Eventually.of_forall hslope_nonneg)

/-- Wardrop's second principle: at any TAP local minimum
`h : TapPathFlow G D` with differentiable edge costs `φ` on `[0, ∞)`, every path `p : G.Path x y`
carrying strictly positive flow (`0 < h.flow x y p`) achieves the minimum marginal path cost
`minPathMarginalCost G φ' h.edgeFlow x y ⟨p⟩` (and lies in `supportPaths G φ' h.edgeFlow x y`). -/
theorem Papers.arxiv_2405_10763.wardrop_second_principle
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℝ} {h : TapPathFlow G D}
    (hloc : IsTapLocalMin G φ D h.edgeFlow)
    (hderiv : ∀ e ∈ G.edgeFinset,
      HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e))
    {x y : V} {p : G.Path x y} (hp : 0 < h.flow x y p) :
    pathMarginalCost G φ' h.edgeFlow p =
      minPathMarginalCost G φ' h.edgeFlow x y ⟨p⟩ := by
  refine le_antisymm ?_ (minPathMarginalCost_le G φ' h.edgeFlow ⟨p⟩ p)
  rw [le_minPathMarginalCost_iff]
  intro q
  by_cases hpq : p = q
  · subst hpq
    exact le_rfl
  · let h' := shiftSinglePathFlow h x y p q hpq
    have hineq := variational_ineq_of_isTapLocalMin hloc hderiv ⟨h', rfl⟩
    have hsum_eq :
        (∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * (h'.edgeFlow e - h.edgeFlow e)) =
          h.flow x y p *
            (pathMarginalCost G φ' h.edgeFlow q - pathMarginalCost G φ' h.edgeFlow p) := by
      have h1 : ∀ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * (h'.edgeFlow e - h.edgeFlow e) =
          h.flow x y p * (pathEdgeIndicator q e * φ' (h.edgeFlow e) -
            pathEdgeIndicator p e * φ' (h.edgeFlow e)) := by
        intro e _
        dsimp only [h']
        rw [shiftSinglePathFlow_edgeFlow]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
        pathMarginalCost_def, pathMarginalCost_def]
    rw [hsum_eq] at hineq
    have hdiff : 0 ≤ pathMarginalCost G φ' h.edgeFlow q - pathMarginalCost G φ' h.edgeFlow p :=
      nonneg_of_mul_nonneg_right hineq hp
    linarith

theorem Papers.arxiv_2405_10763.mem_supportPaths_of_isTapLocalMin
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℝ} {h : TapPathFlow G D}
    (hloc : IsTapLocalMin G φ D h.edgeFlow)
    (hderiv : ∀ e ∈ G.edgeFinset,
      HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e))
    {x y : V} {p : G.Path x y} (hp : 0 < h.flow x y p) :
    p ∈ supportPaths G φ' h.edgeFlow x y :=
  (mem_supportPaths_iff_eq_min G φ' h.edgeFlow p).mpr
    (wardrop_second_principle hloc hderiv hp)

theorem Papers.arxiv_2405_10763.supportPathCount_le_card_supportPaths
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℝ} {h : TapPathFlow G D}
    (hloc : IsTapLocalMin G φ D h.edgeFlow)
    (hderiv : ∀ e ∈ G.edgeFinset,
      HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e))
    (x y : V) :
    supportPathCount h x y ≤ (supportPaths G φ' h.edgeFlow x y).card := by
  classical
  rw [supportPathCount_def]
  exact Finset.card_le_card fun p hp ↦
    mem_supportPaths_of_isTapLocalMin hloc hderiv (Finset.mem_filter.mp hp).2

/-- First-order Karush–Kuhn–Tucker (KKT) optimality conditions for a continuous TAP path flow
`h : TapPathFlow G D` with respect to marginal edge costs `φ' : ℝ → ℝ`. -/
def Papers.arxiv_2405_10763.SatisfiesTapKkt
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) {D : V → V → ℝ} (h : TapPathFlow G D) : Prop :=
  ∃ (lam : V → V → ℝ) (mu : ∀ x y : V, G.Path x y → ℝ),
    (∀ x y : V, ∀ p : G.Path x y,
      pathMarginalCost G φ' h.edgeFlow p + lam x y - mu x y p = 0) ∧
    (∀ x y : V, ∀ p : G.Path x y, 0 ≤ mu x y p) ∧
    (∀ x y : V, ∀ p : G.Path x y, mu x y p * h.flow x y p = 0)

theorem Papers.arxiv_2405_10763.SatisfiesTapKkt_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) {D : V → V → ℝ} (h : TapPathFlow G D) :
    SatisfiesTapKkt G φ' h ↔
      ∃ (lam : V → V → ℝ) (mu : ∀ x y : V, G.Path x y → ℝ),
        (∀ x y : V, ∀ p : G.Path x y,
          pathMarginalCost G φ' h.edgeFlow p + lam x y - mu x y p = 0) ∧
        (∀ x y : V, ∀ p : G.Path x y, 0 ≤ mu x y p) ∧
        (∀ x y : V, ∀ p : G.Path x y, mu x y p * h.flow x y p = 0) := Iff.rfl

/-- Equivalence between `SatisfiesTapKkt` and Wardrop's equal-and-minimal marginal cost principle
for any marginal cost function `φ' : ℝ → ℝ`. -/
theorem Papers.arxiv_2405_10763.satisfiesTapKkt_iff_wardrop
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) {D : V → V → ℝ} (h : TapPathFlow G D) :
    SatisfiesTapKkt G φ' h ↔
      ∀ (x y : V) (p : G.Path x y), 0 < h.flow x y p →
        pathMarginalCost G φ' h.edgeFlow p =
          minPathMarginalCost G φ' h.edgeFlow x y ⟨p⟩ := by
  constructor
  · rintro ⟨lam, mu, hstat, hmu_nn, hcomp⟩ x y p hp
    refine le_antisymm ?_ (minPathMarginalCost_le G φ' h.edgeFlow ⟨p⟩ p)
    rw [le_minPathMarginalCost_iff]
    intro q
    have hmu0 : mu x y p = 0 := (mul_eq_zero.mp (hcomp x y p)).resolve_right hp.ne'
    have hp_eq : pathMarginalCost G φ' h.edgeFlow p = -lam x y := by
      have := hstat x y p
      rw [hmu0, sub_zero] at this
      linarith
    have hq_eq : pathMarginalCost G φ' h.edgeFlow q = -lam x y + mu x y q := by
      have := hstat x y q
      linarith
    linarith [hmu_nn x y q]
  · intro hwardrop
    classical
    refine ⟨
      (fun x y ↦ if hconn : Nonempty (G.Path x y) then
        -minPathMarginalCost G φ' h.edgeFlow x y hconn else 0),
      (fun x y p ↦ pathMarginalCost G φ' h.edgeFlow p -
        minPathMarginalCost G φ' h.edgeFlow x y ⟨p⟩),
      ?_, ?_, ?_⟩
    · intro x y p
      have hconn : Nonempty (G.Path x y) := ⟨p⟩
      dsimp only
      split_ifs
      ring
    · intro x y p
      exact sub_nonneg.mpr (minPathMarginalCost_le G φ' h.edgeFlow ⟨p⟩ p)
    · intro x y p
      dsimp only
      rcases eq_or_lt_of_le (h.nonneg x y p) with hp0 | hp_pos
      · rw [← hp0, mul_zero]
      · rw [sub_eq_zero.mpr (hwardrop x y p hp_pos), zero_mul]

private lemma Papers.arxiv_2405_10763.convexOn_add_derivWithin_mul_sub_le
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ)
    {x y f' : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ))
    (hf' : HasDerivWithinAt φ f' (Set.Ici 0) x) :
    φ x + f' * (y - x) ≤ φ y := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hmaps : Filter.Tendsto (fun t : ℝ ↦ x + t * (y - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin x (Set.Ici 0 \ {x})) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun t : ℝ ↦ x + t * (y - x)) :=
          continuous_const.add (continuous_id.mul_const (y - x))
        have htend : Filter.Tendsto (fun t : ℝ ↦ x + t * (y - x)) (nhds 0) (nhds x) := by
          convert hcont.continuousAt.tendsto using 2
          simp
        exact htend.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t ht
        refine ⟨?_, ?_⟩
        · rw [Set.mem_Ici]
          have hrew : x + t * (y - x) = (1 - t) * x + t * y := by ring
          rw [hrew]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (Set.mem_Ici.mp hx))
            (mul_nonneg ht.1.le (Set.mem_Ici.mp hy))
        · intro heq
          rw [Set.mem_singleton_iff] at heq
          have hmul : t * (y - x) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with ht0 | hyx
          · exact ht.1.ne' ht0
          · exact hxy (sub_eq_zero.mp hyx).symm
    have hts : Filter.Tendsto (fun t : ℝ ↦ slope φ x (x + t * (y - x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds f') :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hf').comp hmaps
    have hconv_ineq : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        φ (x + t * (y - x)) - φ x ≤ t * (φ y - φ x) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t ht
      have hrew : x + t * (y - x) = (1 - t) • x + t • y := by
        simp only [smul_eq_mul]
        ring
      have hle := hφ.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← hrew] at hle
      simp only [smul_eq_mul] at hle
      linarith
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hle_slope : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          slope φ x (x + t * (y - x)) ≤ (φ y - φ x) / (y - x) := by
        filter_upwards [hconv_ineq, self_mem_nhdsWithin] with t ht_conv ht_pos
        have ht0 : 0 < t := ht_pos
        have hden : 0 < t * (y - x) := mul_pos ht0 (sub_pos.mpr hlt)
        rw [slope_def_field, add_sub_cancel_left, div_le_div_iff₀ hden (sub_pos.mpr hlt)]
        calc
          (φ (x + t * (y - x)) - φ x) * (y - x)
            ≤ (t * (φ y - φ x)) * (y - x) :=
              mul_le_mul_of_nonneg_right ht_conv (sub_nonneg.mpr hlt.le)
          _ = (φ y - φ x) * (t * (y - x)) := by ring
      have hf'_le : f' ≤ (φ y - φ x) / (y - x) :=
        le_of_tendsto hts hle_slope
      have hmul := mul_le_mul_of_nonneg_right hf'_le (sub_nonneg.mpr hlt.le)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
      linarith
    · have hle_slope : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (φ y - φ x) / (y - x) ≤ slope φ x (x + t * (y - x)) := by
        filter_upwards [hconv_ineq, self_mem_nhdsWithin] with t ht_conv ht_pos
        have ht0 : 0 < t := ht_pos
        have hden : t * (y - x) < 0 := mul_neg_of_pos_of_neg ht0 (sub_neg.mpr hgt)
        rw [slope_def_field, add_sub_cancel_left, le_div_iff_of_neg hden, div_mul_eq_mul_div,
          le_div_iff_of_neg (sub_neg.mpr hgt)]
        calc
          (φ (x + t * (y - x)) - φ x) * (y - x)
            ≥ (t * (φ y - φ x)) * (y - x) :=
              mul_le_mul_of_nonpos_right ht_conv (sub_nonpos.mpr hgt.le)
          _ = (φ y - φ x) * (t * (y - x)) := by ring
      have hf'_ge : (φ y - φ x) / (y - x) ≤ f' :=
        ge_of_tendsto hts hle_slope
      have hmul := mul_le_mul_of_nonpos_right hf'_ge (sub_nonpos.mpr hgt.le)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne)] at hmul
      linarith

/-- Under convex differentiable edge costs `φ` on `[0, ∞)`, `SatisfiesTapKkt G φ' h` is both
necessary and sufficient for `h.edgeFlow` to be a TAP global minimum (`IsTapGlobalMin`). -/
theorem Papers.arxiv_2405_10763.isTapGlobalMin_iff_kkt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℝ}
    (hφ : ConvexOn ℝ (Set.Ici 0) φ)
    (h : TapPathFlow G D)
    (hderiv : ∀ e ∈ G.edgeFinset,
      HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e)) :
    IsTapGlobalMin G φ D h.edgeFlow ↔ SatisfiesTapKkt G φ' h := by
  constructor
  · intro hmin
    rw [satisfiesTapKkt_iff_wardrop]
    exact fun x y p hp ↦ wardrop_second_principle hmin.isTapLocalMin hderiv hp
  · rintro ⟨lam, mu, hstat, hmu_nn, hcomp⟩
    refine ⟨⟨h, rfl⟩, ?_⟩
    rintro I' ⟨h', rfl⟩
    have hconv_sum :
        energy G φ h.edgeFlow +
          ∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * (h'.edgeFlow e - h.edgeFlow e) ≤
          energy G φ h'.edgeFlow := by
      rw [energy_def, energy_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he ↦ ?_
      exact convexOn_add_derivWithin_mul_sub_le hφ (h.edgeFlow_nonneg e) (h'.edgeFlow_nonneg e)
        (hderiv e he)
    have hvar :
        0 ≤ ∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * (h'.edgeFlow e - h.edgeFlow e) := by
      have hsub :
          (∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * (h'.edgeFlow e - h.edgeFlow e)) =
            (∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * h'.edgeFlow e) -
              (∑ e ∈ G.edgeFinset, φ' (h.edgeFlow e) * h.edgeFlow e) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      rw [hsub, sum_deriv_mul_edgeFlow_eq, sum_deriv_mul_edgeFlow_eq]
      have hterm :
          (∑ x : V, ∑ y : V, ∑ p : G.Path x y,
              h'.flow x y p * pathMarginalCost G φ' h.edgeFlow p) -
            (∑ x : V, ∑ y : V, ∑ p : G.Path x y,
              h.flow x y p * pathMarginalCost G φ' h.edgeFlow p) =
            ∑ x : V, ∑ y : V, ∑ p : G.Path x y, mu x y p * h'.flow x y p := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hp_eq : ∀ p : G.Path x y,
            pathMarginalCost G φ' h.edgeFlow p = mu x y p - lam x y := fun p ↦ by
          linarith [hstat x y p]
        simp_rw [hp_eq]
        have hsplit :
            (∑ p : G.Path x y, (h'.flow x y p * (mu x y p - lam x y) -
              h.flow x y p * (mu x y p - lam x y))) =
              (∑ p : G.Path x y, mu x y p * h'.flow x y p) -
                (∑ p : G.Path x y, mu x y p * h.flow x y p) -
                lam x y * ((∑ p : G.Path x y, h'.flow x y p) -
                  (∑ p : G.Path x y, h.flow x y p)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hcomm1 : (∑ p : G.Path x y, h'.flow x y p * mu x y p) =
              ∑ p : G.Path x y, mu x y p * h'.flow x y p :=
            Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
          have hcomm2 : (∑ p : G.Path x y, h.flow x y p * mu x y p) =
              ∑ p : G.Path x y, mu x y p * h.flow x y p :=
            Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
          have hcomm3 : (∑ p : G.Path x y, h'.flow x y p * lam x y) =
              lam x y * ∑ p : G.Path x y, h'.flow x y p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
          have hcomm4 : (∑ p : G.Path x y, h.flow x y p * lam x y) =
              lam x y * ∑ p : G.Path x y, h.flow x y p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
          rw [hcomm1, hcomm2, hcomm3, hcomm4]
          ring
        rw [hsplit, Finset.sum_eq_zero (fun p _ ↦ hcomp x y p), h'.demand_eq, h.demand_eq,
          sub_self, mul_zero, sub_zero, sub_zero]
      rw [hterm]
      exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (hmu_nn x y p) (h'.nonneg x y p)
    linarith

/-- Equivalence between `IsTapLocalMin` and `SatisfiesTapKkt` under convex differentiable edge
costs `φ` on `[0, ∞)`. -/
theorem Papers.arxiv_2405_10763.wardrop_second_principle_iff_kkt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℝ}
    (hφ : ConvexOn ℝ (Set.Ici 0) φ)
    (h : TapPathFlow G D)
    (hderiv : ∀ e ∈ G.edgeFinset,
      HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e)) :
    IsTapLocalMin G φ D h.edgeFlow ↔ SatisfiesTapKkt G φ' h := by
  constructor
  · intro hloc
    rw [satisfiesTapKkt_iff_wardrop]
    exact fun x y p hp ↦ wardrop_second_principle hloc hderiv hp
  · intro hkkt
    exact ((isTapGlobalMin_iff_kkt hφ h hderiv).mpr hkkt).isTapLocalMin

/-- Counterexample on `SimpleGraph.cycleGraph 3` showing that the printed KKT stationarity sign
`pathMarginalCost + λ + μ = 0` (with `μ ≥ 0` and `μ * h = 0`) accepts a strictly suboptimal flow
routing unit demand along the 2-edge path `0 - 1 - 2` instead of the 1-edge path `0 - 2`,
violating both `SatisfiesTapKkt` and `IsTapLocalMin`. -/
theorem Papers.arxiv_2405_10763.tapKkt_printed_sign_counterexample :
    let G := SimpleGraph.cycleGraph 3
    let φ : ℝ → ℝ := fun x ↦ x
    let φ' : ℝ → ℝ := fun _ ↦ 1
    let D : Fin 3 → Fin 3 → ℝ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0
    ∃ (h : TapPathFlow G D) (lam : Fin 3 → Fin 3 → ℝ) (mu : ∀ x y : Fin 3, G.Path x y → ℝ),
      (∀ x y : Fin 3, ∀ p : G.Path x y,
        pathMarginalCost G φ' h.edgeFlow p + lam x y + mu x y p = 0) ∧
      (∀ x y : Fin 3, ∀ p : G.Path x y, 0 ≤ mu x y p) ∧
      (∀ x y : Fin 3, ∀ p : G.Path x y, mu x y p * h.flow x y p = 0) ∧
      ¬ SatisfiesTapKkt G φ' h ∧
      ¬ IsTapLocalMin G φ D h.edgeFlow := by
  intro G φ φ' D
  let p02 : G.Path 0 2 :=
    ⟨@SimpleGraph.Walk.cons _ _ 0 2 2 (by decide) SimpleGraph.Walk.nil,
      by simp [SimpleGraph.Walk.cons_isPath_iff]⟩
  let p012 : G.Path 0 2 :=
    ⟨@SimpleGraph.Walk.cons _ _ 0 1 2 (by decide)
      (@SimpleGraph.Walk.cons _ _ 1 2 2 (by decide) SimpleGraph.Walk.nil),
      by simp [SimpleGraph.Walk.cons_isPath_iff]⟩
  have hp02_eq : ∀ p : G.Path 0 2, p = p02 ∨ p = p012 := by
    rintro ⟨w, hw⟩
    cases w with
    | @cons _ v₁ _ hadj₁ w₁ =>
      fin_cases v₁
      · exact False.elim ((by decide : ¬ G.Adj 0 0) hadj₁)
      · cases w₁ with
        | @cons _ v₂ _ hadj₂ w₂ =>
          fin_cases v₂
          · exact False.elim (((SimpleGraph.Walk.cons_isPath_iff hadj₁ _).mp hw).2 (by simp))
          · exact False.elim ((by decide : ¬ G.Adj 1 1) hadj₂)
          · obtain rfl : w₂ = SimpleGraph.Walk.nil :=
              Subtype.ext_iff.mp (SimpleGraph.Path.loop_eq ⟨w₂, hw.of_cons.of_cons⟩)
            exact Or.inr rfl
      · obtain rfl : w₁ = SimpleGraph.Walk.nil :=
          Subtype.ext_iff.mp (SimpleGraph.Path.loop_eq ⟨w₁, hw.of_cons⟩)
        exact Or.inl rfl
  have hp_ne : p02 ≠ p012 := by
    intro heq
    have hlen := congrArg (fun p : G.Path 0 2 ↦ (p : G.Walk 0 2).length) heq
    norm_num [p02, p012] at hlen
  have huniv : ∀ [Fintype (G.Path 0 2)],
      (Finset.univ : Finset (G.Path 0 2)) = {p02, p012} := by
    intro _
    ext p
    simp [hp02_eq p]
  let h : TapPathFlow G D :=
    { flow := fun x y p ↦
        if hx : x = 0 then
          if hy : y = 2 then
            if hx ▸ hy ▸ p = p012 then 1 else 0
          else 0
        else 0
      nonneg := fun x y p ↦ by split_ifs <;> norm_num
      demand_eq := fun x y ↦ by
        by_cases hx : x = 0
        · subst hx
          by_cases hy : y = 2
          · subst hy
            have hsub : (∑ p : G.Path 0 2,
                if hx' : (0 : Fin 3) = 0 then
                  if hy' : (2 : Fin 3) = 2 then
                    if hx' ▸ hy' ▸ p = p012 then (1 : ℝ) else 0
                  else 0
                else 0) =
                ∑ p ∈ ({p02, p012} : Finset (G.Path 0 2)),
                  if p = p012 then (1 : ℝ) else 0 := by
              rw [huniv]; simp
            rw [hsub, Finset.sum_pair hp_ne]
            simp [D, hp_ne]
          · simp [D, hy]
        · simp [D, hx] }
  let hopt : TapPathFlow G D :=
    { flow := fun x y p ↦
        if hx : x = 0 then
          if hy : y = 2 then
            if hx ▸ hy ▸ p = p02 then 1 else 0
          else 0
        else 0
      nonneg := fun x y p ↦ by split_ifs <;> norm_num
      demand_eq := fun x y ↦ by
        by_cases hx : x = 0
        · subst hx
          by_cases hy : y = 2
          · subst hy
            have hsub : (∑ p : G.Path 0 2,
                if hx' : (0 : Fin 3) = 0 then
                  if hy' : (2 : Fin 3) = 2 then
                    if hx' ▸ hy' ▸ p = p02 then (1 : ℝ) else 0
                  else 0
                else 0) =
                ∑ p ∈ ({p02, p012} : Finset (G.Path 0 2)),
                  if p = p02 then (1 : ℝ) else 0 := by
              rw [huniv]; simp
            rw [hsub, Finset.sum_pair hp_ne]
            simp [D, hp_ne.symm]
          · simp [D, hy]
        · simp [D, hx] }
  let lam : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ -2
  let mu : ∀ x y : Fin 3, G.Path x y → ℝ :=
    fun x y p ↦ 2 - ((p : G.Walk x y).length : ℝ)
  have hmc : ∀ (x y : Fin 3) (I : Sym2 (Fin 3) → ℝ) (p : G.Path x y),
      pathMarginalCost G φ' I p = ((p : G.Walk x y).length : ℝ) := by
    intro x y I p
    rw [pathMarginalCost_def]
    simp_rw [φ', mul_one, sum_pathEdgeIndicator_eq_length]
  refine ⟨h, lam, mu, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y p
    rw [hmc]
    dsimp only [lam, mu]
    ring
  · intro x y p
    dsimp only [mu]
    have h1 : (p : G.Walk x y).length + 1 = (p : G.Walk x y).support.length :=
      (SimpleGraph.Walk.length_support (p : G.Walk x y)).symm
    have h2 : (p : G.Walk x y).support.length ≤ Fintype.card (Fin 3) :=
      p.2.support_nodup.length_le_card
    have hlen : (p : G.Walk x y).length ≤ 2 := by
      simp only [Fintype.card_fin] at h2
      omega
    have hlen_r : ((p : G.Walk x y).length : ℝ) ≤ 2 := Nat.cast_le.mpr hlen
    linarith
  · intro x y p
    by_cases hx : x = 0
    · subst hx
      by_cases hy : y = 2
      · subst hy
        rcases hp02_eq p with rfl | rfl
        · simp [h, hp_ne]
        · dsimp only [mu]
          have hlen2 : ((p012 : G.Walk 0 2).length : ℝ) = 2 := by norm_num [p012]
          rw [hlen2, sub_self, zero_mul]
      · simp [h, hy]
    · simp [h, hx]
  · intro hkkt
    have hwardrop := (satisfiesTapKkt_iff_wardrop G φ' h).mp hkkt 0 2 p012 (by simp [h])
    have hle : pathMarginalCost G φ' h.edgeFlow p012 ≤ pathMarginalCost G φ' h.edgeFlow p02 :=
      hwardrop ▸ minPathMarginalCost_le G φ' h.edgeFlow ⟨p012⟩ p02
    rw [hmc, hmc] at hle
    have hlen1 : ((p02 : G.Walk 0 2).length : ℝ) = 1 := by norm_num [p02]
    have hlen2 : ((p012 : G.Walk 0 2).length : ℝ) = 2 := by norm_num [p012]
    linarith
  · intro hloc
    have hderiv : ∀ e ∈ G.edgeFinset,
        HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e) := fun e _ ↦
      (hasDerivAt_id (h.edgeFlow e)).hasDerivWithinAt
    have hmin := (isTapGlobalMin_iff_kkt (convexOn_id (convex_Ici 0)) h hderiv).mpr
      ((wardrop_second_principle_iff_kkt (convexOn_id (convex_Ici 0)) h hderiv).mp hloc)
    have hle := hmin.2 hopt.edgeFlow ⟨hopt, rfl⟩
    have he_h : energy G φ h.edgeFlow = 2 := by
      rw [energy_def]
      dsimp only [φ]
      rw [h.sum_edgeFlow_eq]
      rw [Finset.sum_eq_single (0 : Fin 3)
        (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun p _ ↦ by
          simp [h, hx])
        (by simp)]
      rw [Finset.sum_eq_single (2 : Fin 3)
        (fun y _ hy ↦ Finset.sum_eq_zero fun p _ ↦ by simp [h, hy])
        (by simp)]
      have hsub : (∑ p : G.Path 0 2, ((p : G.Walk 0 2).length : ℝ) * h.flow 0 2 p) =
          ∑ p ∈ ({p02, p012} : Finset (G.Path 0 2)),
            ((p : G.Walk 0 2).length : ℝ) * h.flow 0 2 p := by
        rw [huniv]
      rw [hsub, Finset.sum_pair hp_ne]
      simp [h, hp_ne, p012]
    have he_opt : energy G φ hopt.edgeFlow = 1 := by
      rw [energy_def]
      dsimp only [φ]
      rw [hopt.sum_edgeFlow_eq]
      rw [Finset.sum_eq_single (0 : Fin 3)
        (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun p _ ↦ by
          simp [hopt, hx])
        (by simp)]
      rw [Finset.sum_eq_single (2 : Fin 3)
        (fun y _ hy ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hopt, hy])
        (by simp)]
      have hsub : (∑ p : G.Path 0 2, ((p : G.Walk 0 2).length : ℝ) * hopt.flow 0 2 p) =
          ∑ p ∈ ({p02, p012} : Finset (G.Path 0 2)),
            ((p : G.Walk 0 2).length : ℝ) * hopt.flow 0 2 p := by
        rw [huniv]
      rw [hsub, Finset.sum_pair hp_ne]
      simp [hopt, hp_ne.symm, p02]
    change energy G φ h.edgeFlow ≤ energy G φ hopt.edgeFlow at hle
    linarith

end
