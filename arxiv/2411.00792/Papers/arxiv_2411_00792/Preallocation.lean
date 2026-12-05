module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan
   Li, Jianghua Liu, Zhi-Ming Ma, "Erlang Model for Multi-type Data Flow", arXiv:2411.00792
   (v1), https://arxiv.org/abs/2411.00792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00792.Defs
public import PaperLib.Probability.Queueing.KaufmanRoberts
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Resource Pre-Allocation Algorithm, Toy Example, and Errata Witnesses

This module formalizes Section 4 (`\label{section4}`) of `arXiv:2411.00792v1` under standard Lean
axioms, together with concrete counterexample witnesses documenting three formula discrepancies in
the source preprint.

## Main declarations

- `algoDepartureRate`, `algoDepartureRate_pos`: effective continuous-time departure rate
  `μ = -ln p / t_s` matching discrete-time survival probability `p ∈ (0, 1)` over step `t_s > 0`.
- `algoInitCap`, `algoMaxCap`: initial capacity `max_k b_k` and truncation ceiling
  `N * max_k b_k` in Algorithm `\ref{al}` (`\label{alg:AOA}`).
- `algoNormDist`, `algoNormDist_nonneg`, `sum_algoNormDist_eq_one`: truncated Kaufman–Roberts
  stationary occupancy distribution `q(j)` normalized over `{0, …, N * max_k b_k}`.
- `algoBlockingProb`, `algoBlockingProb_nonneg`, `algoBlockingProb_anti`,
  `algoBlockingProb_eq_zero_of_le`: estimated tolerance blocking probability `ℙ(S > C / α)`
  and its monotonicity and vanishing properties.
- `exists_cap_algoBlockingProb_le`, `preallocateResources`,
  `algoInitCap_le_preallocateResources`, `algoBlockingProb_preallocateResources_le`,
  `preallocateResources_le_of_le`: termination, blocking-probability feasibility, and exact
  minimality of the linear capacity search in Algorithm `\ref{al}` (`\label{alg:AOA}`).
- `toyExampleSystem2`, `algoDepartureRate_toyExampleSystem2`,
  `toyExampleSystem1_weights_sum_ne_one`: non-vacuity instantiation of the six-class numerical
  example `X_2` from Section 4.2 and sum check on the four-class weights tabulated for `X_1`.
- `erratum_delay1_extra_binomial_counterexample`,
  `erratum_tt1_extraneous_ts_factor_counterexample`,
  `erratum_t1_truncation_tail_counterexample`: counterexample witnesses for `\eqref{delay1}`,
  `\eqref{dis}`, and `\eqref{bp2}`.

## Source correspondence

All labels below refer to `black.tex` (`arXiv:2411.00792v1`):

- Section 4.1 (`black.tex:629-654`), Algorithm `\ref{al}` (`\label{alg:AOA}`):
  `algoDepartureRate`, `algoInitCap`, `algoMaxCap`, `algoNormDist`, `algoBlockingProb`,
  `exists_cap_algoBlockingProb_le`, `preallocateResources`,
  `algoInitCap_le_preallocateResources`, `algoBlockingProb_preallocateResources_le`,
  `preallocateResources_le_of_le`.
- Section 4.2 (`black.tex:656-679`), Toy Example:
  `toyExampleSystem2`, `algoDepartureRate_toyExampleSystem2`,
  `toyExampleSystem1_weights_sum_ne_one`.

## Formalization notes

Three source discrepancies from `README.md#formalization-notes` are witnessed at the end of
this module:
1. Duplicate binomial factor `C_k^l` in `\eqref{delay1}` (`black.tex:258`), inflating the `k = 2`
   probability mass at `T = 1, λ = 1, N = 1` from `2 * exp (-2)` to `3 * exp (-2)`.
2. Extraneous `t_s` factor in the Poisson rate `\eqref{dis}` (`black.tex:477`) of Theorem
   `\ref{tt1}`, causing the rate to vanish as `t_s → 0^+` instead of converging to `λ N a_k / μ`.
3. Finite-support truncation at `N * max_k b_k` in `\eqref{bp2}` (`black.tex:508-514`) of Theorem
   `\ref{t1}`, giving `0` at `N = 1, b_0 = 1, C = 1, α = 1` whereas the infinite-population EMLM
   tail probability equals `1 - 2 * exp (-1) > 0`.
-/

public section

noncomputable section

open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2411_00792

/-! ### 1. Algorithm `\ref{al}` (`\label{alg:AOA}`) for Pre-allocating Resources -/

/-- Effective continuous-time exponential departure rate `μ = -ln p / t_s` matching discrete-time
survival probability `p ∈ (0, 1)` over step `t_s > 0` (`\label{alg:AOA}`, Step 1). -/
def algoDepartureRate (p t_s : ℝ) : ℝ :=
  -Real.log p / t_s

/-- Definitional unfolding of `algoDepartureRate`. -/
theorem algoDepartureRate_def (p t_s : ℝ) :
    algoDepartureRate p t_s = -Real.log p / t_s := by
  unfold algoDepartureRate
  rfl

/-- Strict positivity of `algoDepartureRate p t_s` when `0 < p < 1` and `0 < t_s`. -/
theorem algoDepartureRate_pos {p t_s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t_s) :
    0 < algoDepartureRate p t_s := by
  rw [algoDepartureRate_def]
  exact div_pos (neg_pos.mpr (Real.log_neg hp0 hp1)) ht

/-- Initial resource capacity `C = max_k b_k` in Step 1 of Algorithm `\ref{al}`
(`\label{alg:AOA}`). -/
def algoInitCap {K : ℕ} (sys : MDFSystem K) : ℕ :=
  Finset.univ.sup sys.b

/-- Definitional unfolding of `algoInitCap`. -/
theorem algoInitCap_def {K : ℕ} (sys : MDFSystem K) :
    algoInitCap sys = Finset.univ.sup sys.b := by
  unfold algoInitCap
  rfl

/-- Maximum reachable occupancy `N * max_k b_k` used as truncation ceiling in Step 3 of
Algorithm `\ref{al}` (`\label{alg:AOA}`). -/
def algoMaxCap {K : ℕ} (sys : MDFSystem K) : ℕ :=
  sys.N * Finset.univ.sup sys.b

/-- Definitional unfolding of `algoMaxCap`. -/
theorem algoMaxCap_def {K : ℕ} (sys : MDFSystem K) :
    algoMaxCap sys = sys.N * Finset.univ.sup sys.b := by
  unfold algoMaxCap
  rfl

/-- Normalized finite-capacity stationary occupancy distribution `q(j)` truncated at
`algoMaxCap sys = N * max_k b_k` with effective departure rate `μ = -ln p / t_s`
(`\label{alg:AOA}`, Steps 2–3). -/
def algoNormDist {K : ℕ} (sys : MDFSystem K) (j : ℕ) : ℝ :=
  kaufmanRobertsTruncProb (sys.emlmClassLoad (algoDepartureRate sys.p sys.t_s))
    sys.b (algoMaxCap sys) j

/-- Definitional unfolding of `algoNormDist`. -/
theorem algoNormDist_def {K : ℕ} (sys : MDFSystem K) (j : ℕ) :
    algoNormDist sys j =
      kaufmanRobertsTruncProb (sys.emlmClassLoad (algoDepartureRate sys.p sys.t_s))
        sys.b (algoMaxCap sys) j := by
  unfold algoNormDist
  rfl

/-- Nonnegativity of `algoNormDist sys j`. -/
theorem algoNormDist_nonneg {K : ℕ} (sys : MDFSystem K) (j : ℕ) :
    0 ≤ algoNormDist sys j := by
  rw [algoNormDist_def]
  have hmu : 0 < algoDepartureRate sys.p sys.t_s :=
    algoDepartureRate_pos sys.hp_pos sys.hp_lt_one sys.ht_s
  exact kaufmanRobertsTruncProb_nonneg (sys.emlmClassLoad_nonneg hmu) sys.b (algoMaxCap sys) j

/-- Normalization `∑_{j=0}^{N max_k b_k} q(j) = 1` of `algoNormDist` (`\eqref{constrain_EMLM}`). -/
theorem sum_algoNormDist_eq_one {K : ℕ} (sys : MDFSystem K) :
    ∑ j ∈ Finset.range (algoMaxCap sys + 1), algoNormDist sys j = 1 := by
  have hmu : 0 < algoDepartureRate sys.p sys.t_s :=
    algoDepartureRate_pos sys.hp_pos sys.hp_lt_one sys.ht_s
  have hsum :
      ∑ j ∈ Finset.range (algoMaxCap sys + 1),
        kaufmanRobertsTruncProb (sys.emlmClassLoad (algoDepartureRate sys.p sys.t_s))
          sys.b (algoMaxCap sys) j = 1 :=
    sum_kaufmanRobertsTruncProb_eq_one (sys.emlmClassLoad_nonneg hmu) sys.b (algoMaxCap sys)
  simpa only [algoNormDist_def] using hsum

/-- Estimated tolerance blocking probability `ℙ(S > C / α)` at candidate capacity `C` computed via
the truncated Kaufman–Roberts distribution (`\label{alg:AOA}`, Step 5 and `\eqref{gs}`). -/
def algoBlockingProb {K : ℕ} (sys : MDFSystem K) (α : ℝ) (C : ℕ) : ℝ :=
  kaufmanRobertsTruncBlockingProb (sys.emlmClassLoad (algoDepartureRate sys.p sys.t_s))
    sys.b (algoMaxCap sys) ((C : ℝ) / α)

/-- Definitional unfolding of `algoBlockingProb`. -/
theorem algoBlockingProb_def {K : ℕ} (sys : MDFSystem K) (α : ℝ) (C : ℕ) :
    algoBlockingProb sys α C =
      kaufmanRobertsTruncBlockingProb (sys.emlmClassLoad (algoDepartureRate sys.p sys.t_s))
        sys.b (algoMaxCap sys) ((C : ℝ) / α) := by
  unfold algoBlockingProb
  rfl

/-- Nonnegativity of `algoBlockingProb sys α C`. -/
theorem algoBlockingProb_nonneg {K : ℕ} (sys : MDFSystem K) (α : ℝ) (C : ℕ) :
    0 ≤ algoBlockingProb sys α C := by
  rw [algoBlockingProb_def]
  have hmu : 0 < algoDepartureRate sys.p sys.t_s :=
    algoDepartureRate_pos sys.hp_pos sys.hp_lt_one sys.ht_s
  exact kaufmanRobertsTruncBlockingProb_nonneg (sys.emlmClassLoad_nonneg hmu)
    sys.b (algoMaxCap sys) ((C : ℝ) / α)

/-- Antitonicity of `algoBlockingProb sys α C` in the allocated capacity `C` for `0 < α`. -/
theorem algoBlockingProb_anti {K : ℕ} (sys : MDFSystem K) {α : ℝ} (hα : 0 < α)
    {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) :
    algoBlockingProb sys α C₂ ≤ algoBlockingProb sys α C₁ := by
  rw [algoBlockingProb_def, algoBlockingProb_def]
  have hmu : 0 < algoDepartureRate sys.p sys.t_s :=
    algoDepartureRate_pos sys.hp_pos sys.hp_lt_one sys.ht_s
  have ht : ((C₁ : ℝ) / α) ≤ ((C₂ : ℝ) / α) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hC) hα.le
  exact kaufmanRobertsTruncBlockingProb_anti_threshold (sys.emlmClassLoad_nonneg hmu)
    sys.b (algoMaxCap sys) ht

/-- Exact vanishing of `algoBlockingProb sys α C` whenever `α * (algoMaxCap sys : ℝ) ≤ (C : ℝ)`
and `0 < α`. -/
theorem algoBlockingProb_eq_zero_of_le {K : ℕ} (sys : MDFSystem K) {α : ℝ} (hα : 0 < α)
    {C : ℕ} (hC : α * (algoMaxCap sys : ℝ) ≤ (C : ℝ)) :
    algoBlockingProb sys α C = 0 := by
  rw [algoBlockingProb_def]
  have ht : (algoMaxCap sys : ℝ) ≤ (C : ℝ) / α := by
    rw [le_div_iff₀ hα, mul_comm]
    exact hC
  exact kaufmanRobertsTruncBlockingProb_eq_zero_of_le
    (sys.emlmClassLoad (algoDepartureRate sys.p sys.t_s)) sys.b (algoMaxCap sys) ht

/-- Finite termination witness for Algorithm `\ref{al}`: for every `α > 0` and `ε > 0`, there
exists an integer capacity `C ≥ max_k b_k` satisfying `algoBlockingProb sys α C ≤ ε`. -/
theorem exists_cap_algoBlockingProb_le {K : ℕ} (sys : MDFSystem K) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ C : ℕ, algoInitCap sys ≤ C ∧ algoBlockingProb sys α C ≤ ε := by
  let C₀ : ℕ := max (algoInitCap sys) (Nat.ceil (α * (algoMaxCap sys : ℝ)))
  refine ⟨C₀, le_max_left _ _, ?_⟩
  have hceil : α * (algoMaxCap sys : ℝ) ≤ (C₀ : ℝ) := by
    have h1 : α * (algoMaxCap sys : ℝ) ≤ (Nat.ceil (α * (algoMaxCap sys : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (α * (algoMaxCap sys : ℝ)) : ℝ) ≤ (C₀ : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    exact le_trans h1 h2
  rw [algoBlockingProb_eq_zero_of_le sys hα hceil]
  exact hε.le

/-- Minimum integer capacity `C ≥ max_k b_k` satisfying `algoBlockingProb sys α C ≤ ε`, returned
by the linear search in Algorithm `\ref{al}` (`\label{alg:AOA}`). -/
def preallocateResources {K : ℕ} (sys : MDFSystem K) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε) : ℕ :=
  Nat.find (exists_cap_algoBlockingProb_le sys hα hε)

/-- Definitional unfolding of `preallocateResources`. -/
theorem preallocateResources_def {K : ℕ} (sys : MDFSystem K) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε) :
    preallocateResources sys α ε hα hε =
      Nat.find (exists_cap_algoBlockingProb_le sys hα hε) := by
  unfold preallocateResources
  rfl

/-- Lower bound `max_k b_k ≤ preallocateResources sys α ε hα hε` from Step 1 of
Algorithm `\ref{al}`. -/
theorem algoInitCap_le_preallocateResources {K : ℕ} (sys : MDFSystem K) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    algoInitCap sys ≤ preallocateResources sys α ε hα hε :=
  (Nat.find_spec (exists_cap_algoBlockingProb_le sys hα hε)).1

/-- Blocking probability guarantee `algoBlockingProb sys α (preallocateResources sys α ε hα hε) ≤ ε`
at termination of Algorithm `\ref{al}`. -/
theorem algoBlockingProb_preallocateResources_le {K : ℕ} (sys : MDFSystem K) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    algoBlockingProb sys α (preallocateResources sys α ε hα hε) ≤ ε :=
  (Nat.find_spec (exists_cap_algoBlockingProb_le sys hα hε)).2

/-- Exact minimality of `preallocateResources sys α ε hα hε`: every integer capacity `C ≥ max_k b_k`
achieving `algoBlockingProb sys α C ≤ ε` satisfies `preallocateResources sys α ε hα hε ≤ C`. -/
theorem preallocateResources_le_of_le {K : ℕ} (sys : MDFSystem K) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {C : ℕ} (hinit : algoInitCap sys ≤ C)
    (hblk : algoBlockingProb sys α C ≤ ε) :
    preallocateResources sys α ε hα hε ≤ C :=
  Nat.find_min' (exists_cap_algoBlockingProb_le sys hα hε) ⟨hinit, hblk⟩

/-! ### 2. Section 4.2 Toy Example and Non-Vacuity Witness (`black.tex:656-671`) -/

/-- Six-class `MDF(λ, p, t_s)` system corresponding to the second demand distribution `X_2` in
Section 4.2 (`black.tex:658-671`) with `N = 10000`, `λ = 0.001`, `t_s = 0.0001`,
`p = exp (-0.5 * 0.0001)`, `b = (1, 3, 5, 7, 9, 11)`, and
`a = (0.15, 0.1, 0.3, 0.25, 0.15, 0.05)`. -/
def toyExampleSystem2 : MDFSystem 6 where
  N := 10000
  lam := 0.001
  p := Real.exp (-0.5 * 0.0001)
  t_s := 0.0001
  b := ![1, 3, 5, 7, 9, 11]
  a := ![0.15, 0.1, 0.3, 0.25, 0.15, 0.05]
  hN := by decide
  hlam := by norm_num
  hp_pos := Real.exp_pos _
  hp_lt_one := Real.exp_lt_one_iff.mpr (by norm_num)
  ht_s := by norm_num
  hb_pos := by
    intro k
    fin_cases k <;> decide
  ha_nonneg := by
    intro k
    fin_cases k <;> norm_num
  ha_sum := by
    simp [Fin.sum_univ_six]
    norm_num

/-- Exact recovery `algoDepartureRate toyExampleSystem2.p toyExampleSystem2.t_s = 0.5` of the
benchmark departure rate `μ = 0.5` in Section 4.2 (`black.tex:658`). -/
theorem algoDepartureRate_toyExampleSystem2 :
    algoDepartureRate toyExampleSystem2.p toyExampleSystem2.t_s = 0.5 := by
  rw [algoDepartureRate_def]
  change -Real.log (Real.exp (-0.5 * 0.0001)) / 0.0001 = 0.5
  rw [Real.log_exp]
  norm_num

/-- In Section 4.2 (`black.tex:660-663`), the tabulated weights `(0.45, 0.35, 0.15, 0.5)` for `X_1`
sum to `1.45 ≠ 1`. -/
theorem toyExampleSystem1_weights_sum_ne_one :
    (∑ k : Fin 4, (![0.45, 0.35, 0.15, 0.5] : Fin 4 → ℝ) k) ≠ 1 := by
  simp [Fin.sum_univ_four]
  norm_num

/-! ### 3. Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample to the duplicate binomial factor `C_k^l` in `\eqref{delay1}` (`black.tex:258`):
for `T = 1`, `λ = 1`, `N = 1`, and `k = 2` (with all active demand configurations exceeding
`C / α`), the printed `k = 2` summand evaluates to `3 * exp (-2)`, whereas the true
`Poi(λ N (T + 1))` mass at `k = 2` is `2 * exp (-2)`. -/
theorem erratum_delay1_extra_binomial_counterexample :
    (∑ l ∈ Finset.range 3,
      (Nat.choose 2 l : ℝ) * Real.exp (-(1 : ℝ) * (1 : ℝ) * ((1 : ℕ) + 1 : ℝ)) *
        ((1 : ℝ) * (1 : ℝ)) ^ 2 / ((l.factorial : ℝ) * ((2 - l).factorial : ℝ))) =
      3 * Real.exp (-2) ∧
    poissonArrivalPMF ((1 : ℝ) * (1 : ℝ) * ((1 : ℕ) + 1 : ℝ)) 2 = 2 * Real.exp (-2) ∧
    3 * Real.exp (-2) ≠ 2 * Real.exp (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose, Nat.factorial]
    ring
  · rw [poissonArrivalPMF_def]
    norm_num [Nat.factorial]
    ring
  · intro h
    have hexp : Real.exp (-2 : ℝ) ≠ 0 := Real.exp_ne_zero _
    exact hexp (by linarith)

/-- Counterexample to the extraneous `t_s` factor in the Poisson parameter `\eqref{dis}`
(`black.tex:477`) of Theorem `\ref{tt1}`: for `λ > 0`, `N > 0`, `a_k > 0`, `μ > 0`, and
`p(t_s) = exp (-μ t_s)`, the printed rate `λ N t_s a_k (1 - p(t_s) t_s / ln p(t_s))` converges
to `0` as `t_s → 0^+`, differing from the true limiting EMLM load `λ N a_k / μ > 0`. -/
theorem erratum_tt1_extraneous_ts_factor_counterexample {lam a_k mu : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hN : 0 < N) (ha : 0 < a_k) (hmu : 0 < mu) :
    Tendsto
      (fun t_s : ℝ ↦
        lam * (N : ℝ) * t_s * a_k *
          (1 - Real.exp (-mu * t_s) * t_s / Real.log (Real.exp (-mu * t_s))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    0 < lam * (N : ℝ) * a_k / mu := by
  refine ⟨?_, ?_⟩
  · have heq : Set.EqOn
        (fun t_s : ℝ ↦
          lam * (N : ℝ) * t_s * a_k *
            (1 - Real.exp (-mu * t_s) * t_s / Real.log (Real.exp (-mu * t_s))))
        (fun t_s : ℝ ↦ lam * (N : ℝ) * t_s * a_k * (1 + Real.exp (-mu * t_s) / mu))
        (Set.Ioi 0) := by
      intro t_s ht_s
      dsimp only
      have hts_ne : t_s ≠ 0 := ne_of_gt ht_s
      have hmu_ne : mu ≠ 0 := ne_of_gt hmu
      rw [Real.log_exp]
      field_simp [hts_ne, hmu_ne]
      ring
    have hcont : Tendsto
        (fun t_s : ℝ ↦ lam * (N : ℝ) * t_s * a_k * (1 + Real.exp (-mu * t_s) / mu))
        (nhds 0)
        (nhds (lam * (N : ℝ) * 0 * a_k * (1 + Real.exp (-mu * 0) / mu))) :=
      (by fun_prop : Continuous fun t_s : ℝ ↦
        lam * (N : ℝ) * t_s * a_k * (1 + Real.exp (-mu * t_s) / mu)).tendsto 0
    have hval : lam * (N : ℝ) * 0 * a_k * (1 + Real.exp (-mu * 0) / mu) = 0 := by
      simp
    rw [hval] at hcont
    exact (hcont.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ (heq hx).symm)
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity

/-- Counterexample to the finite-support truncation `j ≤ N max_k b_k` in `\eqref{bp2}`
(`black.tex:508-514`) of Theorem `\ref{t1}`: for a single-class system (`K = 1`) with `N = 1`,
`b_0 = 1`, `a_0 = 1`, `λ = 1`, `μ = 1`, `C = 1`, and `α = 1`, the truncated formula evaluates to
`0` whereas the infinite-population EMLM blocking probability `ℙ(Poi(1) > 1)` equals
`1 - 2 * exp (-1) > 0`. -/
theorem erratum_t1_truncation_tail_counterexample :
    kaufmanRobertsTruncBlockingProb (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ 1) 1 1 = 0 ∧
      kaufmanRobertsBlockingProb (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ 1) 1 =
        1 - 2 * Real.exp (-1) ∧
      0 < 1 - 2 * Real.exp (-1) := by
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  let b : Fin 1 → ℕ := fun _ ↦ 1
  have hρ : ∀ i : Fin 1, 0 ≤ ρ i := fun _ ↦ zero_le_one
  have hb : ∀ i : Fin 1, 0 < b i := fun _ ↦ zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · exact kaufmanRobertsTruncBlockingProb_eq_zero_of_le ρ b 1 (by simp)
  · have hsum_prob : (∑' j : ℕ, kaufmanRobertsProb ρ b j) = 1 :=
      tsum_kaufmanRobertsProb hρ hb
    have hsummable : Summable (kaufmanRobertsProb ρ b) :=
      (hasSum_kaufmanRobertsProb hρ hb).summable
    let g : ℕ → ℝ := fun j ↦ if (1 : ℝ) < (j : ℝ) then kaufmanRobertsProb ρ b j else 0
    have hsummable_g : Summable g :=
      Summable.of_nonneg_of_le
        (fun j ↦ by simp only [g]; split_ifs; exacts [kaufmanRobertsProb_nonneg hρ b j, le_rfl])
        (fun j ↦ by simp only [g]; split_ifs; exacts [le_rfl, kaufmanRobertsProb_nonneg hρ b j])
        hsummable
    have hsplit_prob := hsummable.sum_add_tsum_nat_add 2
    have hsplit_g := hsummable_g.sum_add_tsum_nat_add 2
    have hg_tail : (∑' i : ℕ, g (i + 2)) = ∑' i : ℕ, kaufmanRobertsProb ρ b (i + 2) := by
      refine tsum_congr fun i ↦ ?_
      simp [g]
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 0 := by simp [g]
    have hw0 : kaufmanRobertsWeight ρ b 0 = 1 := kaufmanRobertsWeight_zero ρ b
    have hw1 : kaufmanRobertsWeight ρ b 1 = 1 := by
      rw [kaufmanRobertsWeight_succ]
      simp [ρ, b, hw0]
    have hp0 : kaufmanRobertsProb ρ b 0 = Real.exp (-1) := by
      simp [kaufmanRobertsProb_apply, ρ, hw0]
    have hp1 : kaufmanRobertsProb ρ b 1 = Real.exp (-1) := by
      simp [kaufmanRobertsProb_apply, ρ, hw1]
    have hblk_eq : kaufmanRobertsBlockingProb ρ b 1 = ∑' j : ℕ, g j := rfl
    rw [hblk_eq, ← hsplit_g, Finset.sum_range_succ, Finset.sum_range_one, hg0, hg1, hg_tail]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1, hsum_prob] at hsplit_prob
    linarith
  · have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hexp_inv : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith

end Papers.arxiv_2411_00792
