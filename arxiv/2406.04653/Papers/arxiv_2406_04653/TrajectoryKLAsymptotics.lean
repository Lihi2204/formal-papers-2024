module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher E. Miles, Robert J. Webber,
   "Variational Markov chain mixtures with automatic component selection", arXiv:2406.04653
   (v1), https://arxiv.org/abs/2406.04653, DOI: https://doi.org/10.1007/s11222-026-10842-8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2406_04653.MisclassificationBound

/-!
# Trajectory KL Chain Rule, Linear Growth, and Ergodic KL Rate for Markov Chain Mixtures

This module formalizes the asymptotic trajectory Kullback–Leibler analysis of Section 5
(`\label{sec:analysis}`, lines 586–599) of `arXiv:2406.04653v1` under standard Lean axioms,
assuming only absolute continuity ($\nu_i \ll \nu_j$ and $P_i \ll P_j$) rather than strict
positivity:

1. **Trajectory KL Chain Rule and Linear Growth in $T$** (lines 586–598):
   `stateAvgTransitionKL`, `stateAvgTransitionKL_eq_sum_sum`, `trajectoryKL_zero`,
   `trajectoryKL_succ`, `trajectoryKL_eq_add_sum`, `vecMul_pow_eq_of_isStationaryMeasure`,
   `trajectoryKL_of_isStationaryMeasure`, `trajectoryKL_of_isStationaryMeasure_same_init`,
   `trajectoryKL_two_mul_of_isStationaryMeasure_same_init`, and
   `exp_neg_trajectoryKL_two_mul_of_isStationaryMeasure_same_init`.
2. **Ergodic Trajectory KL Rate Limits** (lines 587–595):
   `tendsto_div_trajectoryKL_of_isStationaryMeasure`,
   `tendsto_div_trajectoryKL_of_tendsto_cesaro`,
   `tendsto_div_trajectoryKL_of_isUnichain`, and
   `tendsto_div_trajectoryKL_of_existsUnique_stationary`.
3. **Intended-Domain Non-Vacuity Witness**: a non-strictly-positive unichain transition matrix
   with an absorbing state (`[[1, 0], [1/2, 1/2]]`, unique stationary distribution `(1, 0)`) and a
   Dirac initial distribution `(0, 1)`, verifying
   `tendsto_div_trajectoryKL_of_existsUnique_stationary` with explicit limit $\log 2$
   (`witness_unichain_zero_entry_tendsto_div_trajectoryKL`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ENNReal Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2406_04653

/-! ### 1. Trajectory KL Chain Rule, Linear Growth in $T$, and Asymptotic KL Rate -/

section TrajectoryKLAsymptotics

variable {S : Type*}

/-- State-averaged transition Kullback–Leibler divergence
$\sum_{\alpha \in S} \pi(\alpha) \mathrm{D}_{\rm KL}(P_i(\alpha, \cdot) \Vert
P_j(\alpha, \cdot))$ weighted by a state distribution $\pi : S \to \mathbb{R}$
(`\label{sec:analysis}`, lines 591–594). -/
noncomputable def stateAvgTransitionKL [Fintype S] (π : S → ℝ) (P_i P_j : Matrix S S ℝ) : ℝ :=
  ∑ α : S, π α * finiteKL (P_i α) (P_j α)

/-- Definitional unfolding of `stateAvgTransitionKL`. -/
lemma stateAvgTransitionKL_def [Fintype S] (π : S → ℝ) (P_i P_j : Matrix S S ℝ) :
    stateAvgTransitionKL π P_i P_j = ∑ α : S, π α * finiteKL (P_i α) (P_j α) := by rfl

/-- Double-sum expansion of `stateAvgTransitionKL` matching lines 591–593 of
`arXiv:2406.04653v1`. -/
theorem stateAvgTransitionKL_eq_sum_sum [Fintype S] (π : S → ℝ) (P_i P_j : Matrix S S ℝ) :
    stateAvgTransitionKL π P_i P_j =
      ∑ α : S, ∑ β : S, π α * P_i α β * Real.log (P_i α β / P_j α β) := by
  rw [stateAvgTransitionKL_def]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [finiteKL_def, mul_sum]
  exact sum_congr rfl fun β _ ↦ by ring

/-- At horizon $T = 0$, the trajectory KL divergence reduces to the initial-state KL divergence
$\mathrm{D}_{\rm KL}(\nu_i \Vert \nu_j)$. -/
@[simp, grind =]
theorem trajectoryKL_zero [Fintype S] (ν_i ν_j : S → ℝ) (P_i P_j : Matrix S S ℝ) :
    trajectoryKL 0 ν_i ν_j P_i P_j = finiteKL ν_i ν_j := by
  rw [trajectoryKL_def, finiteKL_def, finiteKL_def,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) S).symm]
  simp

private lemma trajectoryProb_nonneg_of_nonneg [Fintype S] {T : ℕ}
    {ν : S → ℝ} {P : Matrix S S ℝ} (hν : ∀ α, 0 ≤ ν α) (hP : IsStochasticMatrix P)
    (Y : Fin (T + 1) → S) : 0 ≤ trajectoryProb (T := T) ν P Y :=
  mul_nonneg (hν (Y 0)) (prod_nonneg fun t _ ↦ hP.nonneg (Y t.castSucc) (Y t.succ))

private lemma trajectoryProb_pos_of_ac {T : ℕ}
    {ν_i ν_j : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hν_ac : ∀ α, ν_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β)
    {Y : Fin (T + 1) → S} (hY : trajectoryProb (T := T) ν_i P_i Y ≠ 0) :
    0 < trajectoryProb (T := T) ν_j P_j Y := by
  rw [trajectoryProb_apply] at hY ⊢
  obtain ⟨h0, hprod⟩ := mul_ne_zero_iff.mp hY
  refine mul_pos (hν_ac (Y 0) h0) (prod_pos fun t _ ↦ ?_)
  exact hP_ac (Y t.castSucc) (Y t.succ) (Finset.prod_ne_zero_iff.mp hprod t (mem_univ t))

/-- One-step Markov chain rule for trajectory Kullback–Leibler divergence under absolute
continuity ($\nu_i \ll \nu_j$ and $P_i \ll P_j$):
$\mathrm{D}_{\rm KL}(\mathbb{P}_i^{(T+1)} \Vert \mathbb{P}_j^{(T+1)}) =
\mathrm{D}_{\rm KL}(\mathbb{P}_i^{(T)} \Vert \mathbb{P}_j^{(T)}) +
\sum_{\alpha \in S} (\nu_i P_i^T)(\alpha)
\mathrm{D}_{\rm KL}(P_i(\alpha, \cdot) \Vert P_j(\alpha, \cdot))$. -/
theorem trajectoryKL_succ [Fintype S] [DecidableEq S]
    {ν_i ν_j : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hν_i_nonneg : ∀ α, 0 ≤ ν_i α) (hP_i : IsStochasticMatrix P_i)
    (hν_ac : ∀ α, ν_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) (T : ℕ) :
    trajectoryKL (T + 1) ν_i ν_j P_i P_j =
      trajectoryKL T ν_i ν_j P_i P_j + stateAvgTransitionKL (ν_i ᵥ* (P_i ^ T)) P_i P_j := by
  rw [trajectoryKL_def, finiteKL_def,
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S)), Fintype.sum_prod_type_right]
  have hinner : ∀ Y : Fin (T + 1) → S,
      (∑ β : S,
        trajectoryProb (T := T + 1) ν_i P_i (Fin.snoc Y β) *
        Real.log (trajectoryProb (T := T + 1) ν_i P_i (Fin.snoc Y β) /
          trajectoryProb (T := T + 1) ν_j P_j (Fin.snoc Y β))) =
        trajectoryProb (T := T) ν_i P_i Y *
          Real.log (trajectoryProb (T := T) ν_i P_i Y / trajectoryProb (T := T) ν_j P_j Y) +
        trajectoryProb (T := T) ν_i P_i Y *
          finiteKL (P_i (Y (Fin.last T))) (P_j (Y (Fin.last T))) := by
    intro Y
    have hstep : ∀ β : S,
        trajectoryProb (T := T + 1) ν_i P_i (Fin.snoc Y β) *
        Real.log (trajectoryProb (T := T + 1) ν_i P_i (Fin.snoc Y β) /
          trajectoryProb (T := T + 1) ν_j P_j (Fin.snoc Y β)) =
        trajectoryProb (T := T) ν_i P_i Y *
          Real.log (trajectoryProb (T := T) ν_i P_i Y / trajectoryProb (T := T) ν_j P_j Y) *
          P_i (Y (Fin.last T)) β +
        trajectoryProb (T := T) ν_i P_i Y *
          (P_i (Y (Fin.last T)) β *
            Real.log (P_i (Y (Fin.last T)) β / P_j (Y (Fin.last T)) β)) := fun β ↦ by
      have hsnoc_i : trajectoryProb (T := T + 1) ν_i P_i (Fin.snoc Y β) =
          trajectoryProb (T := T) ν_i P_i Y * P_i (Y (Fin.last T)) β := by
        rw [trajectoryProb_succ]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hsnoc_j : trajectoryProb (T := T + 1) ν_j P_j (Fin.snoc Y β) =
          trajectoryProb (T := T) ν_j P_j Y * P_j (Y (Fin.last T)) β := by
        rw [trajectoryProb_succ]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hY0 : trajectoryProb (T := T) ν_i P_i Y = 0
      · rw [hsnoc_i, hY0]; ring
      · by_cases hP0 : P_i (Y (Fin.last T)) β = 0
        · rw [hsnoc_i, hP0]; ring
        · have hPiY_pos : 0 < trajectoryProb (T := T) ν_i P_i Y :=
            lt_of_le_of_ne (trajectoryProb_nonneg_of_nonneg hν_i_nonneg hP_i Y) (Ne.symm hY0)
          have hPjY_pos : 0 < trajectoryProb (T := T) ν_j P_j Y :=
            trajectoryProb_pos_of_ac hν_ac hP_ac hY0
          have hPiβ_pos : 0 < P_i (Y (Fin.last T)) β :=
            lt_of_le_of_ne (hP_i.nonneg _ _) (Ne.symm hP0)
          have hPjβ_pos : 0 < P_j (Y (Fin.last T)) β := hP_ac _ _ hP0
          rw [hsnoc_i, hsnoc_j, mul_div_mul_comm,
            Real.log_mul (div_pos hPiY_pos hPjY_pos).ne' (div_pos hPiβ_pos hPjβ_pos).ne']
          ring
    simp_rw [hstep]
    rw [sum_add_distrib, ← mul_sum, hP_i.row_sum (Y (Fin.last T)), mul_one, ← mul_sum,
      ← finiteKL_def]
  change (∑ x : Fin (T + 1) → S, ∑ β : S,
    trajectoryProb (T := T + 1) ν_i P_i (Fin.snoc x β) *
      Real.log (trajectoryProb (T := T + 1) ν_i P_i (Fin.snoc x β) /
        trajectoryProb (T := T + 1) ν_j P_j (Fin.snoc x β))) = _
  simp_rw [hinner]
  rw [sum_add_distrib, ← finiteKL_def, ← trajectoryKL_def]
  congr 1
  rw [stateAvgTransitionKL_def]
  simp_rw [← sum_trajectoryProb_last_eq_vecMul_pow, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ ↦ ?_
  have hite :
      (∑ α : S, (if Y (Fin.last T) = α then trajectoryProb ν_i P_i Y else 0) *
        finiteKL (P_i α) (P_j α)) =
        ∑ α : S, if Y (Fin.last T) = α then
          trajectoryProb ν_i P_i Y * finiteKL (P_i α) (P_j α) else 0 :=
    sum_congr rfl fun α _ ↦ by split_ifs <;> ring
  rw [hite, sum_ite_eq]; simp

/-- Finite-$T$ chain rule decomposition for trajectory Kullback–Leibler divergence under absolute
continuity:
$\mathrm{D}_{\rm KL}(\mathbb{P}_i^{(T)} \Vert \mathbb{P}_j^{(T)}) =
\mathrm{D}_{\rm KL}(\nu_i \Vert \nu_j) +
\sum_{t=0}^{T-1} \sum_{\alpha \in S} (\nu_i P_i^t)(\alpha)
\mathrm{D}_{\rm KL}(P_i(\alpha, \cdot) \Vert P_j(\alpha, \cdot))$. -/
theorem trajectoryKL_eq_add_sum [Fintype S] [DecidableEq S]
    {ν_i ν_j : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hν_i_nonneg : ∀ α, 0 ≤ ν_i α) (hP_i : IsStochasticMatrix P_i)
    (hν_ac : ∀ α, ν_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) (T : ℕ) :
    trajectoryKL T ν_i ν_j P_i P_j =
      finiteKL ν_i ν_j +
        ∑ t ∈ Finset.range T, stateAvgTransitionKL (ν_i ᵥ* (P_i ^ t)) P_i P_j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [trajectoryKL_succ hν_i_nonneg hP_i hν_ac hP_ac T, ih, sum_range_succ, add_assoc]

/-- If $\pi$ is a stationary measure for $P$ ($\pi P = \pi$), then $\pi P^t = \pi$ for every
$t \in \mathbb{N}$. -/
theorem vecMul_pow_eq_of_isStationaryMeasure [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hπ : IsStationaryMeasure P π) (t : ℕ) :
    π ᵥ* (P ^ t) = π := by
  induction t with
  | zero => simp [pow_zero]
  | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ]

/-- Exact linear-in-$T$ formula for `trajectoryKL` when component $i$ starts from its stationary
distribution $\pi_i$ under absolute continuity (`\label{sec:analysis}`, lines 587–595):
$\mathrm{D}_{\rm KL}(\mathbb{P}_i^{(T)} \Vert \mathbb{P}_j^{(T)}) =
\mathrm{D}_{\rm KL}(\pi_i \Vert \nu_j) +
T \sum_{\alpha \in S} \pi_i(\alpha)
\mathrm{D}_{\rm KL}(P_i(\alpha, \cdot) \Vert P_j(\alpha, \cdot))$. -/
theorem trajectoryKL_of_isStationaryMeasure [Fintype S]
    {π_i ν_j : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hπ_stat : IsStationaryMeasure P_i π_i)
    (hπ_nonneg : ∀ α, 0 ≤ π_i α) (hP_i : IsStochasticMatrix P_i)
    (hπ_ac : ∀ α, π_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) (T : ℕ) :
    trajectoryKL T π_i ν_j P_i P_j =
      finiteKL π_i ν_j + (T : ℝ) * stateAvgTransitionKL π_i P_i P_j := by
  classical
  rw [trajectoryKL_eq_add_sum hπ_nonneg hP_i hπ_ac hP_ac T]
  simp_rw [vecMul_pow_eq_of_isStationaryMeasure hπ_stat]
  rw [sum_const, card_range, nsmul_eq_mul]

/-- When both chains start from the stationary distribution $\pi_i$ of $P_i$ and $P_i \ll P_j$,
the trajectory KL divergence is strictly proportional to the horizon length $T$
(`\label{sec:analysis}`, lines 595–598). -/
theorem trajectoryKL_of_isStationaryMeasure_same_init [Fintype S]
    {π_i : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hπ_stat : IsStationaryMeasure P_i π_i) (hπ_nonneg : ∀ α, 0 ≤ π_i α)
    (hP_i : IsStochasticMatrix P_i)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) (T : ℕ) :
    trajectoryKL T π_i π_i P_i P_j = (T : ℝ) * stateAvgTransitionKL π_i P_i P_j := by
  rw [trajectoryKL_of_isStationaryMeasure hπ_stat hπ_nonneg hP_i
    (fun α hα ↦ lt_of_le_of_ne (hπ_nonneg α) (Ne.symm hα)) hP_ac T,
    finiteKL_self, zero_add]

/-- Trajectory-doubling law for KL divergence (`\label{sec:analysis}`, lines 596–598):
*"If the trajectory length doubles, the KL divergence doubles"*. -/
theorem trajectoryKL_two_mul_of_isStationaryMeasure_same_init [Fintype S]
    {π_i : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hπ_stat : IsStationaryMeasure P_i π_i) (hπ_nonneg : ∀ α, 0 ≤ π_i α)
    (hP_i : IsStochasticMatrix P_i)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) (T : ℕ) :
    trajectoryKL (2 * T) π_i π_i P_i P_j = 2 * trajectoryKL T π_i π_i P_i P_j := by
  rw [trajectoryKL_of_isStationaryMeasure_same_init hπ_stat hπ_nonneg hP_i hP_ac (2 * T),
    trajectoryKL_of_isStationaryMeasure_same_init hπ_stat hπ_nonneg hP_i hP_ac T]
  push_cast; ring

/-- Trajectory-doubling law for the exponential KL misclassification factor
(`\label{sec:analysis}`, lines 596–598):
*"If the trajectory length doubles, the KL divergence doubles, and the misclassification rate
squares"*. -/
theorem exp_neg_trajectoryKL_two_mul_of_isStationaryMeasure_same_init [Fintype S]
    {π_i : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hπ_stat : IsStationaryMeasure P_i π_i) (hπ_nonneg : ∀ α, 0 ≤ π_i α)
    (hP_i : IsStochasticMatrix P_i)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) (T : ℕ) :
    Real.exp (-trajectoryKL (2 * T) π_i π_i P_i P_j) =
      (Real.exp (-trajectoryKL T π_i π_i P_i P_j)) ^ 2 := by
  rw [trajectoryKL_two_mul_of_isStationaryMeasure_same_init hπ_stat hπ_nonneg hP_i hP_ac T,
    sq, ← Real.exp_add]
  ring_nf

/-- Asymptotic Kullback–Leibler divergence rate as $T \to \infty$ starting from stationary $\pi_i$
under absolute continuity (`\label{sec:analysis}`, lines 588–594):
$\lim_{T \to \infty} \frac{1}{T} \mathrm{D}_{\rm KL}(\mathbb{P}_i^{(T)} \Vert
\mathbb{P}_j^{(T)}) =
\sum_{\alpha \in S} \pi_i(\alpha)
\mathrm{D}_{\rm KL}(P_i(\alpha, \cdot) \Vert P_j(\alpha, \cdot))$. -/
theorem tendsto_div_trajectoryKL_of_isStationaryMeasure [Fintype S]
    {π_i ν_j : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hπ_stat : IsStationaryMeasure P_i π_i)
    (hπ_nonneg : ∀ α, 0 ≤ π_i α) (hP_i : IsStochasticMatrix P_i)
    (hπ_ac : ∀ α, π_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * trajectoryKL T π_i ν_j P_i P_j)
      Filter.atTop (nhds (stateAvgTransitionKL π_i P_i P_j)) := by
  have hlim :
      Filter.Tendsto
        (fun T : ℕ ↦ finiteKL π_i ν_j * (T : ℝ)⁻¹ + stateAvgTransitionKL π_i P_i P_j)
        Filter.atTop (nhds (finiteKL π_i ν_j * 0 + stateAvgTransitionKL π_i P_i P_j)) :=
    ((tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds)
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [trajectoryKL_of_isStationaryMeasure hπ_stat hπ_nonneg hP_i hπ_ac hP_ac T]
  field_simp [hT_ne]

/-- General Cesàro-ergodic Kullback–Leibler divergence rate limit under absolute continuity
(`\label{sec:analysis}`, lines 587–595): for any nonnegative initial distribution $\nu_i$ whose
Cesàro state-occupation averages $\frac{1}{T} \sum_{t=0}^{T-1} (\nu_i P_i^t)(\alpha)$ converge to
$\pi_i(\alpha)$ for every $\alpha \in S$,
$$\lim_{T \to \infty} \frac{1}{T} \mathrm{D}_{\rm KL}(\mathbb{P}_i^{(T)} \Vert
\mathbb{P}_j^{(T)}) =
\sum_{\alpha \in S} \pi_i(\alpha)
\mathrm{D}_{\rm KL}(P_i(\alpha, \cdot) \Vert P_j(\alpha, \cdot)).$$ -/
theorem tendsto_div_trajectoryKL_of_tendsto_cesaro [Fintype S] [DecidableEq S]
    {ν_i ν_j π_i : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hν_i_nonneg : ∀ α, 0 ≤ ν_i α) (hP_i : IsStochasticMatrix P_i)
    (hν_ac : ∀ α, ν_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β)
    (hcesaro : ∀ α : S,
      Filter.Tendsto
        (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (ν_i ᵥ* (P_i ^ t)) α)
        Filter.atTop (nhds (π_i α))) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * trajectoryKL T ν_i ν_j P_i P_j)
      Filter.atTop (nhds (stateAvgTransitionKL π_i P_i P_j)) := by
  have hsum_lim :
      Filter.Tendsto
        (fun T : ℕ ↦
          finiteKL ν_i ν_j * (T : ℝ)⁻¹ +
            ∑ α : S, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (ν_i ᵥ* (P_i ^ t)) α) *
              finiteKL (P_i α) (P_j α))
        Filter.atTop
        (nhds (finiteKL ν_i ν_j * 0 +
          ∑ α : S, π_i α * finiteKL (P_i α) (P_j α))) :=
    (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add
      (tendsto_finsetSum univ fun α _ ↦ (hcesaro α).mul tendsto_const_nhds)
  rw [mul_zero, zero_add, ← stateAvgTransitionKL_def] at hsum_lim
  refine hsum_lim.congr fun T ↦ ?_
  rw [trajectoryKL_eq_add_sum hν_i_nonneg hP_i hν_ac hP_ac T, mul_add]
  congr 1
  · ring
  · simp_rw [stateAvgTransitionKL_def]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [← sum_mul, ← mul_assoc]

/-- Ergodic Kullback–Leibler divergence rate limit for a unichain Markov chain $P_i$ starting from
an arbitrary initial probability distribution $\nu_i$ under absolute continuity
(`\label{sec:analysis}`, lines 587–595). -/
theorem tendsto_div_trajectoryKL_of_isUnichain [Fintype S] [DecidableEq S]
    {ν_i ν_j π_i : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hP_uni : P_i.IsUnichain) (hπ_prob : IsProbDist π_i) (hπ_stat : IsStationaryMeasure P_i π_i)
    (hν_i_prob : IsProbDist ν_i) (hν_ac : ∀ α, ν_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * trajectoryKL T ν_i ν_j P_i P_j)
      Filter.atTop (nhds (stateAvgTransitionKL π_i P_i P_j)) := by
  refine tendsto_div_trajectoryKL_of_tendsto_cesaro hν_i_prob.nonneg hP_uni.isStochasticMatrix
    hν_ac hP_ac fun α ↦ ?_
  have hvec := hP_uni.tendsto_cesaro_vecMul_pow_of_isProbDist hν_i_prob
  rw [← hP_uni.eq_stationary hπ_prob hπ_stat] at hvec
  have hα := (tendsto_pi_nhds.mp hvec) α
  simpa [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using hα

/-- Ergodic Kullback–Leibler divergence rate limit under unique stationary probability distribution
$\pi_i$ and absolute continuity $\nu_i \ll \nu_j$, $P_i \ll P_j$ (`\label{sec:analysis}`,
lines 587–595):
*"If the Markov chain $i$ has a unique stationary measure $\bm{\pi}_i \in [0, 1]^s$, then in the
limit $T \to \infty$ the ergodic theorem for Markov chains guarantees
$\frac{1}{T} \mathrm{D}_{\rm KL}(\mathbb{P}_i \Vert \mathbb{P}_j) \to
\sum_{\alpha=1}^s \pi_i(\alpha) \mathrm{D}_{\rm KL}(P_i(\alpha, \cdot) \Vert
P_j(\alpha, \cdot))$"*. -/
theorem tendsto_div_trajectoryKL_of_existsUnique_stationary [Fintype S]
    {ν_i ν_j π_i : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hP_i : IsStochasticMatrix P_i)
    (h_uniq : ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P_i π)
    (hπ_prob : IsProbDist π_i) (hπ_stat : IsStationaryMeasure P_i π_i)
    (hν_i_prob : IsProbDist ν_i) (hν_ac : ∀ α, ν_i α ≠ 0 → 0 < ν_j α)
    (hP_ac : ∀ α β, P_i α β ≠ 0 → 0 < P_j α β) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * trajectoryKL T ν_i ν_j P_i P_j)
      Filter.atTop (nhds (stateAvgTransitionKL π_i P_i P_j)) := by
  classical
  exact tendsto_div_trajectoryKL_of_isUnichain
    ((Matrix.isUnichain_iff_existsUnique_stationary hP_i).mpr h_uniq)
    hπ_prob hπ_stat hν_i_prob hν_ac hP_ac

end TrajectoryKLAsymptotics

/-! ### 2. Non-Vacuity Witness with a Zero-Entry Unichain and Dirac Initial Distribution -/

section NonVacuityWitness

/-- Non-strictly-positive unichain transition matrix `[[1, 0], [1/2, 1/2]]` on `Fin 2`, where
state `0` is absorbing and state `1` is transient. -/
noncomputable def witnessAbsorbingTrans : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β : Fin 2 ↦ if α = 0 then (if β = 0 then 1 else 0) else 1 / 2

/-- Uniform $2 \times 2$ comparison transition matrix `[[1/2, 1/2], [1/2, 1/2]]`. -/
noncomputable def witnessUniformTrans : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ 1 / 2

/-- Dirac point mass $(1, 0)$ at absorbing state `0` on `Fin 2`. -/
def witnessDiracZero : Fin 2 → ℝ := fun α ↦ if α = 0 then 1 else 0

/-- Dirac point mass $(0, 1)$ at transient state `1` on `Fin 2`. -/
def witnessDiracOne : Fin 2 → ℝ := fun α ↦ if α = 1 then 1 else 0

/-- Uniform initial distribution $(1/2, 1/2)$ on `Fin 2`. -/
noncomputable def witnessUniformInit : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma isStochasticMatrix_witnessAbsorbingTrans :
    IsStochasticMatrix witnessAbsorbingTrans := by
  refine ⟨fun α β ↦ ?_, fun α ↦ ?_⟩
  · fin_cases α <;> fin_cases β <;> norm_num [witnessAbsorbingTrans]
  · fin_cases α <;> norm_num [witnessAbsorbingTrans, Fin.sum_univ_two]

private lemma isProbDist_witnessDiracZero : IsProbDist witnessDiracZero :=
  ⟨fun α ↦ by fin_cases α <;> norm_num [witnessDiracZero],
    by norm_num [witnessDiracZero, Fin.sum_univ_two]⟩

private lemma isProbDist_witnessDiracOne : IsProbDist witnessDiracOne :=
  ⟨fun α ↦ by fin_cases α <;> norm_num [witnessDiracOne],
    by norm_num [witnessDiracOne, Fin.sum_univ_two]⟩

private lemma isStationaryMeasure_witnessAbsorbingTrans :
    IsStationaryMeasure witnessAbsorbingTrans witnessDiracZero := by
  ext β
  fin_cases β <;>
    norm_num [witnessAbsorbingTrans, witnessDiracZero, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma existsUnique_stationary_witnessAbsorbingTrans :
    ∃! π : Fin 2 → ℝ, IsProbDist π ∧ IsStationaryMeasure witnessAbsorbingTrans π := by
  refine ⟨witnessDiracZero,
    ⟨isProbDist_witnessDiracZero, isStationaryMeasure_witnessAbsorbingTrans⟩, ?_⟩
  rintro π ⟨hπ_prob, hπ_stat⟩
  have h1 : π 1 = 0 := by
    have hstat1 := congr_fun hπ_stat 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, witnessAbsorbingTrans,
      Matrix.of_apply] at hstat1
    norm_num at hstat1
    linarith
  have h0 : π 0 = 1 := by
    have hsum := hπ_prob.sum_eq_one
    rw [Fin.sum_univ_two, h1, add_zero] at hsum
    exact hsum
  ext α
  fin_cases α <;> simp [witnessDiracZero, h0, h1]

private lemma stateAvgTransitionKL_witnessAbsorbingTrans :
    stateAvgTransitionKL witnessDiracZero witnessAbsorbingTrans witnessUniformTrans =
      Real.log 2 := by
  rw [stateAvgTransitionKL_def, Fin.sum_univ_two]
  simp only [witnessDiracZero, finiteKL_def, Fin.sum_univ_two, witnessAbsorbingTrans,
    witnessUniformTrans, Matrix.of_apply]
  norm_num

/-- Non-vacuity witness for `tendsto_div_trajectoryKL_of_existsUnique_stationary` on a
non-strictly-positive unichain transition matrix (`witnessAbsorbingTrans 0 1 = 0`, unique
stationary distribution `(1, 0)`) starting from the Dirac initial distribution `(0, 1)`
(`witnessDiracOne 0 = 0`), converging to the exact ergodic KL rate $\log 2$. -/
theorem witness_unichain_zero_entry_tendsto_div_trajectoryKL :
    witnessAbsorbingTrans 0 1 = 0 ∧
    witnessDiracOne 0 = 0 ∧
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) *
        trajectoryKL T witnessDiracOne witnessUniformInit
          witnessAbsorbingTrans witnessUniformTrans)
      Filter.atTop (nhds (Real.log 2)) := by
  refine ⟨by norm_num [witnessAbsorbingTrans], by norm_num [witnessDiracOne], ?_⟩
  rw [← stateAvgTransitionKL_witnessAbsorbingTrans]
  exact tendsto_div_trajectoryKL_of_existsUnique_stationary
    isStochasticMatrix_witnessAbsorbingTrans
    existsUnique_stationary_witnessAbsorbingTrans
    isProbDist_witnessDiracZero
    isStationaryMeasure_witnessAbsorbingTrans
    isProbDist_witnessDiracOne
    (fun _ _ ↦ by norm_num [witnessUniformInit])
    (fun _ _ _ ↦ by norm_num [witnessUniformTrans])

end NonVacuityWitness

end Papers.arxiv_2406_04653
