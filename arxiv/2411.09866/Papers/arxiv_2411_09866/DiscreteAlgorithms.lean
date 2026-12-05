module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanwei Zhang, Jamie Evans, Jingge Zhu,
   "Power Allocation for Compute-and-Forward over Fading Channels", arXiv:2411.09866 (v1),
   https://arxiv.org/abs/2411.09866v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09866.SymmetricPolicy
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete Power Allocation Algorithms, Ordering Criteria, and Numerical Benchmarks

Formalizes Algorithm 1 (`\label{algo_optimal_simple}`, `T_W_Com_v2.tex:351-369`), Section III-B
(`\label{sec_algo_d}`, Algorithms A0–A3 and Ordering Methods 1–2, `T_W_Com_v2.tex:464-615`), and
the 2-user 4-state benchmark model of Section III-C Example 1 (`\label{tab_csi_1}`,
`T_W_Com_v2.tex:617-701`) of Lanwei Zhang, Jamie Evans, and Jingge Zhu,
*Power Allocation for Compute-and-Forward over Fading Channels* (`arXiv:2411.09866v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09866.kktTotalPower`, `Papers.arxiv_2411_09866.bisectStep`,
  `Papers.arxiv_2411_09866.bisectIter`, `Papers.arxiv_2411_09866.bisectMid`: Algorithm 1 total
  KKT power function $q(\lambda) = \sum_{m \in \mathcal{S}} f_m (P_m^{\mathrm{KKT}}(\lambda))^+$
  and bisection iterates, with `kktTotalPower_antitone`, `kktTotalPower_strictAnti_of_pos`,
  `bisectIter_width`, `bisectIter_le`, `bisectIter_subset`, `bisectIter_invariant`,
  `bisectIter_dist_le`, `tendsto_bisectMid`, and `isOptimalDP2Sym_of_kktTotalPower_eq`.
- `Papers.arxiv_2411_09866.constPowerSym`, `Papers.arxiv_2411_09866.constPowerAsym`:
  Algorithm A0 constant-power benchmark policies for $DP1^{(s)}$ and
  $DP1$, with feasibility, objective equivalence, and optimality bounds.
- `Papers.arxiv_2411_09866.wfPolicy1`, `Papers.arxiv_2411_09866.wfSupport2`,
  `Papers.arxiv_2411_09866.wfPolicy2`: Algorithm A1 two-step
  water-filling policies and positive-rate active support filter
  $\mathcal{S}^{(2)} = \{m \in \mathcal{G} \mid R_m(P_m^{(1)}) > 0\}$, with Stage-2 positive rate
  and objective improvement (`rawRateSym_pos_wfPolicy2_of_mem_wfSupport2`) and large-power
  optimality under $\bar{P} > \bar{P}_o$ (`isOptimalDP1Sym_wfPolicy1_of_large_power`).
- `Papers.arxiv_2411_09866.orderMetric1`, `Papers.arxiv_2411_09866.zeroRatePower`,
  `Papers.arxiv_2411_09866.orderMetric2`, `Papers.arxiv_2411_09866.iterOrderSolveStep`,
  `Papers.arxiv_2411_09866.iterOrderLoop`, `Papers.arxiv_2411_09866.iterOrderAlgo`:
  Algorithm A2 Ordering Methods 1–2 (Equations (27)–(28)) and iterative active-set shrinkage
  loop with feasibility
  (`isFeasibleDP1Sym_iterOrderAlgo`) and monotonicity (`dp1SymObj_iterOrderLoop_mono`,
  `dp1SymObj_first_step_le_iterOrderAlgo`).
- `Papers.arxiv_2411_09866.exhaustiveCand`,
  `exhaustiveSearch_isOptimalDP1Sym`: unconditional Algorithm A3 exhaustive active-set search
  global optimality for $DP1^{(s)}$.
- `Papers.arxiv_2411_09866.example1Model`: the 2-user, 4-state discrete fading channel model of
  Section III-C Example 1 (Tables I–II), with
  `goodSet_example1Model`, `badSet_example1Model`, Ordering Methods 1–2 evaluations, explicit
  threshold upper bound `PbarO_example1Model_lt` ($\bar{P}_o < 2.2$), Theorem 2 and Algorithm A1
  instantiations (`example1Model_large_power_opt`, `example1Model_algoA1_opt`), and non-vacuity
  witness (`example1Model_nonvacuity`).

## Source correspondence

- Algorithm 1 `\label{algo_optimal_simple}` (`T_W_Com_v2.tex:351-369`): `kktTotalPower`,
  `bisectStep`, `bisectIter`, `bisectMid`, `bisectIter_width`, `bisectIter_invariant`,
  `bisectIter_dist_le`, `tendsto_bisectMid`, `isOptimalDP2Sym_of_kktTotalPower_eq`.
- Algorithm A0 `\label{algo_const_power}` (`T_W_Com_v2.tex:473-488`): `constPowerSym`,
  `constPowerAsym`, `isFeasibleDP1Sym_constPowerSym`, `isFeasibleDP1_constPowerAsym`,
  `dp1Obj_constPowerAsym_eq_dp1SymObj_constPowerSym`,
  `dp1SymObj_constPowerSym_le_of_isOptimalDP1Sym`, `dp1Obj_constPowerAsym_le_of_isOptimalDP1`.
- Algorithm A1 `\label{algo_water_filling}` (`T_W_Com_v2.tex:492-519`): `wfPolicy1`, `wfSupport2`,
  `wfPolicy2`, `isFeasibleDP1Sym_wfPolicy1`, `isFeasibleDP1Sym_wfPolicy2`,
  `rawRateSym_pos_wfPolicy2_of_mem_wfSupport2`, `wfPolicy1_eq_goodSetKKTPolicy`,
  `wfSupport2_wfPolicy1_eq_goodSet`, `isOptimalDP1Sym_wfPolicy1_of_large_power`.
- Algorithm A2 `\label{algo_iter_order}` and Equations (27)–(28) `\label{eq_c1}`,
  `\label{eq_crtr2}` (`T_W_Com_v2.tex:521-581`): `orderMetric1`, `zeroRatePower`, `orderMetric2`,
  `tendsto_rawRateSym_atTop`, `iterOrderSolveStep`, `iterOrderLoop`, `iterOrderAlgo`,
  `isFeasibleDP1Sym_iterOrderAlgo`, `dp1SymObj_iterOrderLoop_mono`,
  `dp1SymObj_first_step_le_iterOrderAlgo`.
- Algorithm A3 `\label{algo_exhaustive_search}` (`T_W_Com_v2.tex:583-612`): `exhaustiveCand`,
  `isFeasibleDP1Sym_exhaustiveCand`, `exhaustiveSearch_isOptimalDP1Sym`.
- Section III-C Example 1, Tables I–II `\label{tab_csi_1}`, `\label{tab_joint_csi_1}`
  (`T_W_Com_v2.tex:619-649`): `example1Model`, `goodSet_example1Model`,
  `goodSet_example1Model_nonempty`, `PbarO_example1Model_lt`, `example1Model_large_power_opt`,
  `example1Model_algoA1_opt`, `example1Model_nonvacuity`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2411_09866

open Real Filter
open scoped InnerProductSpace BigOperators Topology

section Algorithm1Bisection

variable {L M : ℕ}

/-- Total average KKT power
$q(\lambda) = \sum_{m \in \mathcal{S}} f_m (P_m^{\mathrm{KKT}}(\lambda))^+$
on support set $\mathcal{S}$ as defined in Line 1 of Algorithm 1. -/
noncomputable def kktTotalPower (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam : ℝ) : ℝ :=
  ∑ m ∈ S, model.f m * posPart (pKKT (model.h m) model.a lam)

theorem kktTotalPower_def (model : DiscreteFadingModel L M) (S : Finset (Fin M)) (lam : ℝ) :
    kktTotalPower model S lam =
      ∑ m ∈ S, model.f m * posPart (pKKT (model.h m) model.a lam) := rfl

@[simp]
theorem kktTotalPower_empty (model : DiscreteFadingModel L M) (lam : ℝ) :
    kktTotalPower model ∅ lam = 0 := by
  simp [kktTotalPower]

theorem kktTotalPower_nonneg (model : DiscreteFadingModel L M) (S : Finset (Fin M)) (lam : ℝ) :
    0 ≤ kktTotalPower model S lam :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (model.f_nonneg m) (posPart_nonneg _)

/-- Because $P_m^{\mathrm{KKT}}(\lambda)$ is antitone in $\lambda > 0$ for every channel state,
the total KKT power $q(\lambda)$ is antitone on $(0, \infty)$. -/
theorem kktTotalPower_antitone (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hle : lam1 ≤ lam2) :
    kktTotalPower model S lam2 ≤ kktTotalPower model S lam1 := by
  unfold kktTotalPower
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hp : pKKT (model.h m) model.a lam2 ≤ pKKT (model.h m) model.a lam1 :=
    pKKT_antitone model.a_ne_zero hlam1 hle
  exact mul_le_mul_of_nonneg_left (posPart_mono hp) (model.f_nonneg m)

/-- Whenever $q(\lambda_2) > 0$, the total KKT power $q(\lambda)$ is strictly decreasing at
$\lambda_2$: for $0 < \lambda_1 < \lambda_2$, $q(\lambda_2) < q(\lambda_1)$. -/
theorem kktTotalPower_strictAnti_of_pos (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlt : lam1 < lam2)
    (hpos : 0 < kktTotalPower model S lam2) :
    kktTotalPower model S lam2 < kktTotalPower model S lam1 := by
  have hlam2 : 0 < lam2 := lt_trans hlam1 hlt
  have hex : ∃ m ∈ S, 0 < model.f m * posPart (pKKT (model.h m) model.a lam2) := by
    by_contra hall
    push Not at hall
    have hle : kktTotalPower model S lam2 ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨m, hm, hm_pos⟩ := hex
  have hp2_pos : 0 < pKKT (model.h m) model.a lam2 :=
    posPart_pos_iff.mp (pos_of_mul_pos_right hm_pos (model.f_nonneg m))
  have hp_lt : pKKT (model.h m) model.a lam2 < pKKT (model.h m) model.a lam1 := by
    by_cases hh : model.h m = 0
    · have hcol : AreCollinear (model.h m) model.a := hh ▸ zero_areCollinear model.a
      rw [pKKT_collinear hcol, pKKT_collinear hcol]
      have hinv : 1 / lam2 < 1 / lam1 := one_div_lt_one_div_of_lt hlam1 hlt
      linarith
    · have hinner_m : ⟪model.h m, model.a⟫_ℝ ≠ 0 := by
        intro h0
        have hlt2 := (pKKT_pos_iff model.a_ne_zero hh hlam2).mp hp2_pos
        rw [h0] at hlt2
        simp at hlt2
        linarith
      exact pKKT_strictAnti model.a_ne_zero hinner_m hlam1 hlt
  unfold kktTotalPower
  refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
    (posPart_mono (pKKT_antitone model.a_ne_zero hlam1 (le_of_lt hlt))) (model.f_nonneg k))
    ⟨m, hm, mul_lt_mul_of_pos_left ?_ (model.f_pos m)⟩
  rw [posPart_eq_self_iff.mpr (le_of_lt hp2_pos),
    posPart_eq_self_iff.mpr (le_of_lt (lt_trans hp2_pos hp_lt))]
  exact hp_lt

/-- Single bisection update of Algorithm 1: given lower and upper multipliers
$(\lambda_l, \lambda_u)$ and midpoint $\lambda = (\lambda_l + \lambda_u) / 2$, updates
$\lambda_u \gets \lambda$ if $\bar{P} - q(\lambda) > 0$ and $\lambda_l \gets \lambda$ otherwise. -/
noncomputable def bisectStep (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) : ℝ × ℝ :=
  let lam := (lam_l + lam_u) / 2
  if model.Pbar - kktTotalPower model S lam > 0 then (lam_l, lam) else (lam, lam_u)

theorem bisectStep_def (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) :
    bisectStep model S lam_l lam_u =
      let lam := (lam_l + lam_u) / 2
      if model.Pbar - kktTotalPower model S lam > 0 then (lam_l, lam) else (lam, lam_u) := rfl

/-- Each bisection step in Algorithm 1 halves the interval width $\lambda_u - \lambda_l$. -/
theorem bisectStep_width (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) :
    (bisectStep model S lam_l lam_u).2 - (bisectStep model S lam_l lam_u).1 =
      (lam_u - lam_l) / 2 := by
  dsimp [bisectStep]
  split_ifs <;> ring

/-- If $\lambda_l \le \lambda_u$, the bisection step preserves ordering of the endpoints. -/
theorem bisectStep_le (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u : ℝ} (hle : lam_l ≤ lam_u) :
    (bisectStep model S lam_l lam_u).1 ≤ (bisectStep model S lam_l lam_u).2 := by
  have hw := bisectStep_width model S lam_l lam_u
  linarith

/-- If $\lambda_l \le \lambda_u$, the bisection step stays inside $[\lambda_l, \lambda_u]$. -/
theorem bisectStep_subset (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u : ℝ} (hle : lam_l ≤ lam_u) :
    lam_l ≤ (bisectStep model S lam_l lam_u).1 ∧
      (bisectStep model S lam_l lam_u).2 ≤ lam_u := by
  dsimp [bisectStep]
  split_ifs <;> constructor <;> linarith

/-- Bracketing invariant of Algorithm 1: if $q(\lambda_u) \le \bar{P} \le q(\lambda_l)$, then the
updated interval $(\lambda_l', \lambda_u') = \mathrm{bisectStep}(\lambda_l, \lambda_u)$ satisfies
$q(\lambda_u') \le \bar{P} \le q(\lambda_l')$. -/
theorem bisectStep_invariant (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u : ℝ}
    (hu : kktTotalPower model S lam_u ≤ model.Pbar)
    (hl : model.Pbar ≤ kktTotalPower model S lam_l) :
    kktTotalPower model S (bisectStep model S lam_l lam_u).2 ≤ model.Pbar ∧
      model.Pbar ≤ kktTotalPower model S (bisectStep model S lam_l lam_u).1 := by
  dsimp [bisectStep]
  split_ifs with hcond
  · exact ⟨by linarith, hl⟩
  · exact ⟨hu, by linarith⟩

/-- The $n$-th bisection interval $(\lambda_l^{(n)}, \lambda_u^{(n)})$ produced by Algorithm 1
starting from $(\lambda_l, \lambda_u)$ (`\label{algo_optimal_simple}`,
`T_W_Com_v2.tex:351-369`). -/
noncomputable def bisectIter (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) : ℕ → ℝ × ℝ :=
  fun n ↦ Nat.iterate (fun p ↦ bisectStep model S p.1 p.2) n (lam_l, lam_u)

@[simp]
theorem bisectIter_zero (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) :
    bisectIter model S lam_l lam_u 0 = (lam_l, lam_u) := rfl

theorem bisectIter_succ (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) (n : ℕ) :
    bisectIter model S lam_l lam_u (n + 1) =
      bisectStep model S (bisectIter model S lam_l lam_u n).1
        (bisectIter model S lam_l lam_u n).2 :=
  Function.iterate_succ_apply' (fun p : ℝ × ℝ ↦ bisectStep model S p.1 p.2) n (lam_l, lam_u)

/-- The $n$-th bisection midpoint $\lambda^{(n)} = (\lambda_l^{(n)} + \lambda_u^{(n)}) / 2$ of
Algorithm 1 (`\label{algo_optimal_simple}`, `T_W_Com_v2.tex:358-366`). -/
noncomputable def bisectMid (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) (n : ℕ) : ℝ :=
  ((bisectIter model S lam_l lam_u n).1 + (bisectIter model S lam_l lam_u n).2) / 2

theorem bisectMid_def (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) (n : ℕ) :
    bisectMid model S lam_l lam_u n =
      ((bisectIter model S lam_l lam_u n).1 + (bisectIter model S lam_l lam_u n).2) / 2 := rfl

/-- After $n$ bisection iterations, the interval width shrinks geometrically to
$(\lambda_u - \lambda_l) / 2^n$. -/
theorem bisectIter_width (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (lam_l lam_u : ℝ) (n : ℕ) :
    (bisectIter model S lam_l lam_u n).2 - (bisectIter model S lam_l lam_u n).1 =
      (lam_u - lam_l) / 2 ^ n := by
  induction n with
  | zero => simp [bisectIter]
  | succ n ih =>
    rw [bisectIter_succ, bisectStep_width, ih, pow_succ]
    ring

/-- If $\lambda_l \le \lambda_u$, every bisection iterate satisfies
$\lambda_l^{(n)} \le \lambda_u^{(n)}$. -/
theorem bisectIter_le (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u : ℝ} (hle : lam_l ≤ lam_u) (n : ℕ) :
    (bisectIter model S lam_l lam_u n).1 ≤ (bisectIter model S lam_l lam_u n).2 := by
  have hw := bisectIter_width model S lam_l lam_u n
  have hnonneg : 0 ≤ (lam_u - lam_l) / 2 ^ n := div_nonneg (sub_nonneg.mpr hle) (by positivity)
  linarith

/-- If $\lambda_l \le \lambda_u$, every bisection iterate remains nested in
$[\lambda_l, \lambda_u]$. -/
theorem bisectIter_subset (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u : ℝ} (hle : lam_l ≤ lam_u) (n : ℕ) :
    lam_l ≤ (bisectIter model S lam_l lam_u n).1 ∧
      (bisectIter model S lam_l lam_u n).2 ≤ lam_u := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    rw [bisectIter_succ]
    have hstep := bisectStep_subset model S (bisectIter_le model S hle n)
    exact ⟨le_trans ih.1 hstep.1, le_trans hstep.2 ih.2⟩

/-- Bracketing invariant across all $n$ bisection iterations of Algorithm 1:
$q(\lambda_u^{(n)}) \le \bar{P} \le q(\lambda_l^{(n)})$. -/
theorem bisectIter_invariant (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u : ℝ}
    (hu : kktTotalPower model S lam_u ≤ model.Pbar)
    (hl : model.Pbar ≤ kktTotalPower model S lam_l) (n : ℕ) :
    kktTotalPower model S (bisectIter model S lam_l lam_u n).2 ≤ model.Pbar ∧
      model.Pbar ≤ kktTotalPower model S (bisectIter model S lam_l lam_u n).1 := by
  induction n with
  | zero => exact ⟨hu, hl⟩
  | succ n ih =>
    rw [bisectIter_succ]
    exact bisectStep_invariant model S ih.1 ih.2

/-- Quantitative bisection error bound for Algorithm 1: whenever $\bar{P} > 0$,
$0 < \lambda_l \le \lambda_u$ brackets the root $\lambda^* > 0$ of $q(\lambda^*) = \bar{P}$,
every iterate satisfies $\lambda_l^{(n)} \le \lambda^* \le \lambda_u^{(n)}$ and
$|\lambda^{(n)} - \lambda^*| \le (\lambda_u - \lambda_l) / 2^{n+1}$. -/
theorem bisectIter_dist_le (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u lamStar : ℝ} (hPbar : 0 < model.Pbar)
    (hl_pos : 0 < lam_l) (hle : lam_l ≤ lam_u)
    (hu : kktTotalPower model S lam_u ≤ model.Pbar)
    (hl : model.Pbar ≤ kktTotalPower model S lam_l)
    (hlamStar : 0 < lamStar) (hroot : kktTotalPower model S lamStar = model.Pbar) (n : ℕ) :
    ((bisectIter model S lam_l lam_u n).1 ≤ lamStar ∧
      lamStar ≤ (bisectIter model S lam_l lam_u n).2) ∧
      |bisectMid model S lam_l lam_u n - lamStar| ≤ (lam_u - lam_l) / 2 ^ (n + 1) := by
  have hinv := bisectIter_invariant model S hu hl n
  have hsub := bisectIter_subset model S hle n
  have hord := bisectIter_le model S hle n
  have hw := bisectIter_width model S lam_l lam_u n
  have h1_le : (bisectIter model S lam_l lam_u n).1 ≤ lamStar := by
    by_contra hnot
    push Not at hnot
    have hq_pos : 0 < kktTotalPower model S (bisectIter model S lam_l lam_u n).1 :=
      lt_of_lt_of_le hPbar hinv.2
    have hlt := kktTotalPower_strictAnti_of_pos model S hlamStar hnot hq_pos
    linarith
  have hle_2 : lamStar ≤ (bisectIter model S lam_l lam_u n).2 := by
    by_contra hnot
    push Not at hnot
    have h2_pos : 0 < (bisectIter model S lam_l lam_u n).2 :=
      lt_of_lt_of_le hl_pos (le_trans hsub.1 hord)
    have hq_pos : 0 < kktTotalPower model S lamStar := by rwa [hroot]
    have hlt := kktTotalPower_strictAnti_of_pos model S h2_pos hnot hq_pos
    linarith
  refine ⟨⟨h1_le, hle_2⟩, ?_⟩
  rw [bisectMid_def, abs_le]
  have hw2 : ((bisectIter model S lam_l lam_u n).2 - (bisectIter model S lam_l lam_u n).1) / 2 =
      (lam_u - lam_l) / 2 ^ (n + 1) := by
    rw [hw, pow_succ]
    ring
  constructor <;> linarith

/-- Convergence of Algorithm 1 (`\label{algo_optimal_simple}`, `T_W_Com_v2.tex:351-369`): the
bisection midpoints $\lambda^{(n)}$ converge to the unique positive KKT multiplier $\lambda^*$. -/
theorem tendsto_bisectMid (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    {lam_l lam_u lamStar : ℝ} (hPbar : 0 < model.Pbar)
    (hl_pos : 0 < lam_l) (hle : lam_l ≤ lam_u)
    (hu : kktTotalPower model S lam_u ≤ model.Pbar)
    (hl : model.Pbar ≤ kktTotalPower model S lam_l)
    (hlamStar : 0 < lamStar) (hroot : kktTotalPower model S lamStar = model.Pbar) :
    Tendsto (bisectMid model S lam_l lam_u) atTop (nhds lamStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ ↦ (lam_u - lam_l) / 2 ^ (n + 1))
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (bisectIter_dist_le model S hPbar hl_pos hle hu hl hlamStar hroot n).2
  · have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun n : ℕ ↦ ((lam_u - lam_l) / 2) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      simpa using hpow.const_mul ((lam_u - lam_l) / 2)
    refine hmul.congr fun n ↦ ?_
    rw [one_div_pow, pow_succ]; ring

/-- Connecting Algorithm 1 to Lemma 3: when $\lambda^* > 0$ satisfies the power equality
$q(\lambda^*) = \bar{P}$ on a support set $\mathcal{S}$ of nonzero channel states, the Algorithm 1
output $P_m^* = (P_m^{\mathrm{KKT}}(\lambda^*))^+$ is globally optimal for $DP2^{(s)}$ on
$\mathcal{S}$. -/
theorem isOptimalDP2Sym_of_kktTotalPower_eq (model : DiscreteFadingModel L M)
    (S : Finset (Fin M)) (hS : ∀ m ∈ S, model.h m ≠ 0)
    {lamStar : ℝ} (hlam : 0 < lamStar)
    (hsum : kktTotalPower model S lamStar = model.Pbar) :
    IsOptimalDP2Sym model S (fun m ↦ posPart (pKKT (model.h m) model.a lamStar)) :=
  isOptimalDP2Sym_posPart_pKKT model S hS hlam hsum

end Algorithm1Bisection

section AlgorithmA0ConstantPower

variable {L M : ℕ}

theorem dp1SymObj_nonneg (model : DiscreteFadingModel L M) (P : SymmetricPolicy M) :
    0 ≤ dp1SymObj model P :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (model.f_nonneg m) (compRateSym_nonneg _ _ _)

/-- Algorithm A0 symmetric constant-power policy for $DP1^{(s)}$: allocates $P_m = \bar{P}$ to
every good-set state $m \in \mathcal{G}$ and $P_m = 0$ to $m \notin \mathcal{G}$. -/
noncomputable def constPowerSym (model : DiscreteFadingModel L M) : SymmetricPolicy M := by
  classical
  exact fun m ↦ if m ∈ goodSet model then model.Pbar else 0

theorem constPowerSym_of_mem (model : DiscreteFadingModel L M) {m : Fin M}
    (hm : m ∈ goodSet model) :
    constPowerSym model m = model.Pbar := by
  classical
  simp [constPowerSym, hm]

theorem constPowerSym_of_notMem (model : DiscreteFadingModel L M) {m : Fin M}
    (hm : m ∉ goodSet model) :
    constPowerSym model m = 0 := by
  classical
  simp [constPowerSym, hm]

/-- Algorithm A0 general constant-power policy for $DP1$: allocates $P_{lm} = \bar{P}$ to every
user $l \in \{1, \ldots, L\}$ at every channel state $m \in \{1, \ldots, M\}$. -/
def constPowerAsym (model : DiscreteFadingModel L M) : DiscretePolicy L M :=
  fun _ ↦ model.Pbar • onesVec L

@[simp]
theorem constPowerAsym_apply (model : DiscreteFadingModel L M) (m : Fin M) :
    constPowerAsym model m = model.Pbar • onesVec L := rfl

/-- The symmetric constant-power policy `constPowerSym` is feasible for $DP1^{(s)}$. -/
theorem isFeasibleDP1Sym_constPowerSym (model : DiscreteFadingModel L M) :
    IsFeasibleDP1Sym model (constPowerSym model) where
  nonneg m := by
    by_cases hm : m ∈ goodSet model
    · rw [constPowerSym_of_mem model hm]
      exact model.Pbar_nonneg
    · rw [constPowerSym_of_notMem model hm]
  avg_power_le := by
    have hle :
        (∑ m : Fin M, model.f m * constPowerSym model m) ≤
          ∑ m : Fin M, model.f m * model.Pbar := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hm : m ∈ goodSet model
      · rw [constPowerSym_of_mem model hm]
      · rw [constPowerSym_of_notMem model hm, mul_zero]
        exact mul_nonneg (model.f_nonneg m) model.Pbar_nonneg
    have hsum : (∑ m : Fin M, model.f m * model.Pbar) = model.Pbar := by
      rw [← Finset.sum_mul, model.sum_f, one_mul]
    linarith

/-- The general constant-power policy `constPowerAsym` is feasible for $DP1$. -/
theorem isFeasibleDP1_constPowerAsym (model : DiscreteFadingModel L M) :
    IsFeasibleDP1 model (constPowerAsym model) where
  nonneg _ := isNonnegVec_smul_onesVec model.Pbar_nonneg
  avg_power_le l := by
    have hsum :
        (∑ m : Fin M, model.f m * (constPowerAsym model m).ofLp l) =
          (∑ m : Fin M, model.f m) * model.Pbar := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [constPowerAsym]
    rw [hsum, model.sum_f, one_mul]

/-- Because bad-set states have zero clipped symmetric computation rate at any non-negative power,
allocating $\bar{P}$ to all states (`constPowerAsym`) achieves the exact same average computation
rate as allocating $\bar{P}$ only on the good set (`constPowerSym`). -/
theorem dp1Obj_constPowerAsym_eq_dp1SymObj_constPowerSym (model : DiscreteFadingModel L M) :
    dp1Obj model (constPowerAsym model) = dp1SymObj model (constPowerSym model) := by
  change (∑ m : Fin M, model.f m * compRate (model.h m) model.a (constPowerAsym model m)) =
    ∑ m : Fin M, model.f m * compRateSym (model.h m) model.a (constPowerSym model m)
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [constPowerAsym_apply, compRate_smul_onesVec_eq_compRateSym _ _ model.Pbar_nonneg]
  by_cases hm : m ∈ goodSet model
  · rw [constPowerSym_of_mem model hm]
  · rw [constPowerSym_of_notMem model hm,
      compRateSym_eq_zero_of_mem_badSet (mem_badSet_of_notMem_goodSet hm) model.Pbar_nonneg,
      compRateSym_zero_eq_zero _ model.one_le_norm_a_sq]

/-- Any optimal symmetric policy $P^*$ for $DP1^{(s)}$ achieves an average computation rate at
least that of the Algorithm A0 benchmark `constPowerSym`. -/
theorem dp1SymObj_constPowerSym_le_of_isOptimalDP1Sym {model : DiscreteFadingModel L M}
    {Pstar : SymmetricPolicy M} (hOpt : IsOptimalDP1Sym model Pstar) :
    dp1SymObj model (constPowerSym model) ≤ dp1SymObj model Pstar :=
  hOpt.2 (constPowerSym model) (isFeasibleDP1Sym_constPowerSym model)

/-- Any optimal general policy $\mathbf{P}^*$ for $DP1$ achieves an average computation rate at
least that of the Algorithm A0 benchmark `constPowerAsym`. -/
theorem dp1Obj_constPowerAsym_le_of_isOptimalDP1 {model : DiscreteFadingModel L M}
    {Pstar : DiscretePolicy L M} (hOpt : IsOptimalDP1 model Pstar) :
    dp1Obj model (constPowerAsym model) ≤ dp1Obj model Pstar :=
  hOpt.2 (constPowerAsym model) (isFeasibleDP1_constPowerAsym model)

end AlgorithmA0ConstantPower

section AlgorithmA1WaterFilling

variable {L M : ℕ}

/-- First-stage power allocation policy $P^{(1)}$ of Algorithm A1 (water-filling on
$\mathcal{S}^{(1)} = \mathcal{G}$): allocates $(P_m^{\mathrm{KKT}}(\lambda_1))^+$ on
$m \in \mathcal{G}$ and $0$ outside $\mathcal{G}$. -/
noncomputable def wfPolicy1 (model : DiscreteFadingModel L M) (lam1 : ℝ) :
    SymmetricPolicy M := by
  classical
  exact fun m ↦ if m ∈ goodSet model then posPart (pKKT (model.h m) model.a lam1) else 0

theorem wfPolicy1_of_mem (model : DiscreteFadingModel L M) (lam1 : ℝ) {m : Fin M}
    (hm : m ∈ goodSet model) :
    wfPolicy1 model lam1 m = posPart (pKKT (model.h m) model.a lam1) := by
  classical
  simp [wfPolicy1, hm]

theorem wfPolicy1_of_notMem (model : DiscreteFadingModel L M) (lam1 : ℝ) {m : Fin M}
    (hm : m ∉ goodSet model) :
    wfPolicy1 model lam1 m = 0 := by
  classical
  simp [wfPolicy1, hm]

/-- Second-stage support set $\mathcal{S}^{(2)} = \{m \in \mathcal{G} \mid R_m(P_m^{(1)}) > 0\}$
of Algorithm A1 (Line 4), retaining only good-set states with strictly positive computation rate
under $P^{(1)}$. -/
noncomputable def wfSupport2 (model : DiscreteFadingModel L M) (P1 : SymmetricPolicy M) :
    Finset (Fin M) := by
  classical
  exact (goodSet model).filter (fun m ↦ 0 < rawRateSym (model.h m) model.a (P1 m))

@[simp]
theorem mem_wfSupport2_iff (model : DiscreteFadingModel L M) (P1 : SymmetricPolicy M)
    (m : Fin M) :
    m ∈ wfSupport2 model P1 ↔
      m ∈ goodSet model ∧ 0 < rawRateSym (model.h m) model.a (P1 m) := by
  classical
  simp [wfSupport2]

theorem wfSupport2_subset_goodSet (model : DiscreteFadingModel L M) (P1 : SymmetricPolicy M) :
    wfSupport2 model P1 ⊆ goodSet model := by
  intro m hm
  exact ((mem_wfSupport2_iff model P1 m).mp hm).1

theorem rawRateSym_pos_of_mem_wfSupport2 {model : DiscreteFadingModel L M}
    {P1 : SymmetricPolicy M} {m : Fin M} (hm : m ∈ wfSupport2 model P1) :
    0 < rawRateSym (model.h m) model.a (P1 m) :=
  ((mem_wfSupport2_iff model P1 m).mp hm).2

/-- Second-stage power allocation policy $P^{(2)}$ of Algorithm A1 (water-filling on
$\mathcal{S}^{(2)}$): allocates $(P_m^{\mathrm{KKT}}(\lambda_2))^+$ on
$m \in \mathcal{S}^{(2)}$ and $0$ outside $\mathcal{S}^{(2)}$. -/
noncomputable def wfPolicy2 (model : DiscreteFadingModel L M) (P1 : SymmetricPolicy M)
    (lam2 : ℝ) : SymmetricPolicy M := by
  classical
  exact fun m ↦ if m ∈ wfSupport2 model P1 then posPart (pKKT (model.h m) model.a lam2) else 0

theorem wfPolicy2_of_mem (model : DiscreteFadingModel L M) (P1 : SymmetricPolicy M) (lam2 : ℝ)
    {m : Fin M} (hm : m ∈ wfSupport2 model P1) :
    wfPolicy2 model P1 lam2 m = posPart (pKKT (model.h m) model.a lam2) := by
  classical
  simp [wfPolicy2, hm]

theorem wfPolicy2_of_notMem (model : DiscreteFadingModel L M) (P1 : SymmetricPolicy M) (lam2 : ℝ)
    {m : Fin M} (hm : m ∉ wfSupport2 model P1) :
    wfPolicy2 model P1 lam2 m = 0 := by
  classical
  simp [wfPolicy2, hm]

/-- When $q_{\mathcal{G}}(\lambda_1) \le \bar{P}$, the first-stage water-filling policy
`wfPolicy1 model lam1` is feasible for $DP1^{(s)}$. -/
theorem isFeasibleDP1Sym_wfPolicy1 (model : DiscreteFadingModel L M) {lam1 : ℝ}
    (hpow : kktTotalPower model (goodSet model) lam1 ≤ model.Pbar) :
    IsFeasibleDP1Sym model (wfPolicy1 model lam1) where
  nonneg m := by
    by_cases hm : m ∈ goodSet model
    · rw [wfPolicy1_of_mem model lam1 hm]
      exact posPart_nonneg _
    · rw [wfPolicy1_of_notMem model lam1 hm]
  avg_power_le := by
    have hsum :
        (∑ m : Fin M, model.f m * wfPolicy1 model lam1 m) =
          kktTotalPower model (goodSet model) lam1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (goodSet model)), kktTotalPower_def]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [wfPolicy1_of_mem model lam1 hm]
      · intro m _ hm
        rw [wfPolicy1_of_notMem model lam1 hm, mul_zero]
    rwa [hsum]

/-- When $q_{\mathcal{S}^{(2)}}(\lambda_2) \le \bar{P}$, the second-stage water-filling policy
`wfPolicy2 model P1 lam2` is feasible for $DP1^{(s)}$. -/
theorem isFeasibleDP1Sym_wfPolicy2 (model : DiscreteFadingModel L M) (P1 : SymmetricPolicy M)
    {lam2 : ℝ} (hpow : kktTotalPower model (wfSupport2 model P1) lam2 ≤ model.Pbar) :
    IsFeasibleDP1Sym model (wfPolicy2 model P1 lam2) where
  nonneg m := by
    by_cases hm : m ∈ wfSupport2 model P1
    · rw [wfPolicy2_of_mem model P1 lam2 hm]
      exact posPart_nonneg _
    · rw [wfPolicy2_of_notMem model P1 lam2 hm]
  avg_power_le := by
    have hsum :
        (∑ m : Fin M, model.f m * wfPolicy2 model P1 lam2 m) =
          kktTotalPower model (wfSupport2 model P1) lam2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (wfSupport2 model P1)), kktTotalPower_def]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [wfPolicy2_of_mem model P1 lam2 hm]
      · intro m _ hm
        rw [wfPolicy2_of_notMem model P1 lam2 hm, mul_zero]
    rwa [hsum]

/-- Stage-2 positive-rate guarantee of Algorithm A1 (`\label{algo_water_filling}`,
`T_W_Com_v2.tex:519`): after removing zero-rate states from $\mathcal{G}$ to form
$\mathcal{S}^{(2)} = \{m \in \mathcal{G} \mid R_m(P_m^{(1)}) > 0\}$ and re-running Algorithm 1 on
$\mathcal{S}^{(2)}$ (with $\bar{P} > 0$), the Stage-2 multiplier satisfies $\lambda_2 \le
\lambda_1$,
every state $m \in \mathcal{S}^{(2)}$ receives at least its Stage-1 power and strictly positive
computation rate $R_m(P_m^{(2)}) > 0$, the active set of $P^{(2)}$ equals $\mathcal{S}^{(2)}$, and
the $DP1^{(s)}$ objective does not decrease. -/
theorem rawRateSym_pos_wfPolicy2_of_mem_wfSupport2 (model : DiscreteFadingModel L M)
    (hPbar : 0 < model.Pbar) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hsum1 : kktTotalPower model (goodSet model) lam1 = model.Pbar)
    (hsum2 : kktTotalPower model (wfSupport2 model (wfPolicy1 model lam1)) lam2 = model.Pbar) :
    lam2 ≤ lam1 ∧
      (∀ m ∈ wfSupport2 model (wfPolicy1 model lam1),
        0 < wfPolicy1 model lam1 m ∧
          wfPolicy1 model lam1 m ≤ wfPolicy2 model (wfPolicy1 model lam1) lam2 m ∧
          0 < rawRateSym (model.h m) model.a
            (wfPolicy2 model (wfPolicy1 model lam1) lam2 m)) ∧
      activeSetSym (wfPolicy2 model (wfPolicy1 model lam1) lam2) =
        wfSupport2 model (wfPolicy1 model lam1) ∧
      dp1SymObj model (wfPolicy1 model lam1) ≤
        dp1SymObj model (wfPolicy2 model (wfPolicy1 model lam1) lam2) := by
  set P1 := wfPolicy1 model lam1
  set S2 := wfSupport2 model P1
  set P2 := wfPolicy2 model P1 lam2
  have hq1_le : kktTotalPower model S2 lam1 ≤ kktTotalPower model (goodSet model) lam1 :=
    Finset.sum_le_sum_of_subset_of_nonneg (wfSupport2_subset_goodSet model P1)
      fun m _ _ ↦ mul_nonneg (model.f_nonneg m) (posPart_nonneg _)
  have hlam2_le : lam2 ≤ lam1 := by
    by_contra hnot
    push Not at hnot
    have hq2_pos : 0 < kktTotalPower model S2 lam2 := by rwa [hsum2]
    have hlt := kktTotalPower_strictAnti_of_pos model S2 hlam1 hnot hq2_pos
    linarith
  have hmem_props : ∀ m ∈ S2,
      0 < P1 m ∧ P1 m ≤ P2 m ∧ 0 < rawRateSym (model.h m) model.a (P2 m) := by
    intro m hm
    have hm_good : m ∈ goodSet model := wfSupport2_subset_goodSet model P1 hm
    have hr1 : 0 < rawRateSym (model.h m) model.a (P1 m) :=
      rawRateSym_pos_of_mem_wfSupport2 hm
    have hP1_nn : 0 ≤ P1 m := by
      dsimp only [P1]; rw [wfPolicy1_of_mem model lam1 hm_good]; exact posPart_nonneg _
    have hP1_pos : 0 < P1 m :=
      (pos_and_inner_ne_zero_of_rawRateSym_pos model.one_le_norm_a_sq hP1_nn hr1).1
    have hP1_le_P2 : P1 m ≤ P2 m := by
      dsimp only [P1, P2]
      rw [wfPolicy1_of_mem model lam1 hm_good,
        wfPolicy2_of_mem model (wfPolicy1 model lam1) lam2 hm]
      exact posPart_mono (pKKT_antitone model.a_ne_zero hlam2 hlam2_le)
    have hr_le : rawRateSym (model.h m) model.a (P1 m) ≤ rawRateSym (model.h m) model.a (P2 m) :=
      (rawRateSym_strictMonoOn model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm_good)).monotoneOn
        hP1_nn (le_trans hP1_nn hP1_le_P2) hP1_le_P2
    exact ⟨hP1_pos, hP1_le_P2, lt_of_lt_of_le hr1 hr_le⟩
  have hact : activeSetSym P2 = S2 := by
    ext m; rw [mem_activeSetSym_iff]
    by_cases hm : m ∈ S2
    · exact ⟨fun _ ↦ hm, fun _ ↦ lt_of_lt_of_le (hmem_props m hm).1 (hmem_props m hm).2.1⟩
    · simp [P2, wfPolicy2_of_notMem model P1 lam2 hm, hm]
  have hobj_le : dp1SymObj model P1 ≤ dp1SymObj model P2 := by
    rw [dp1SymObj_def, dp1SymObj_def]
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (model.f_nonneg m)
    by_cases hm : m ∈ S2
    · have hm_good : m ∈ goodSet model := wfSupport2_subset_goodSet model P1 hm
      have hP1_nn : 0 ≤ P1 m := le_of_lt (hmem_props m hm).1
      have hP1_le_P2 : P1 m ≤ P2 m := (hmem_props m hm).2.1
      rw [compRateSym_def, compRateSym_def]
      exact posPart_mono ((rawRateSym_strictMonoOn model.a_ne_zero
        (inner_ne_zero_of_mem_goodSet hm_good)).monotoneOn
        hP1_nn (le_trans hP1_nn hP1_le_P2) hP1_le_P2)
    · have hc1 : compRateSym (model.h m) model.a (P1 m) = 0 := by
        by_cases hmg : m ∈ goodSet model
        · have hnotpos : ¬ 0 < rawRateSym (model.h m) model.a (P1 m) := fun hpos ↦
            hm ((mem_wfSupport2_iff model P1 m).mpr ⟨hmg, hpos⟩)
          rw [compRateSym_def, posPart_eq_zero_iff]; exact not_lt.mp hnotpos
        · dsimp only [P1]
          rw [wfPolicy1_of_notMem model lam1 hmg,
            compRateSym_zero_eq_zero (model.h m) model.one_le_norm_a_sq]
      rw [hc1]; exact compRateSym_nonneg _ _ _
  exact ⟨hlam2_le, hmem_props, hact, hobj_le⟩

/-- Whenever $P_m^{\mathrm{KKT}}(\lambda_g) \ge 0$ for all $m \in \mathcal{G}$, the first-stage
water-filling policy `wfPolicy1 model lam_g` coincides with `goodSetKKTPolicy model lam_g`. -/
theorem wfPolicy1_eq_goodSetKKTPolicy (model : DiscreteFadingModel L M) {lam_g : ℝ}
    (hP : ∀ m ∈ goodSet model, 0 ≤ pKKT (model.h m) model.a lam_g) :
    wfPolicy1 model lam_g = goodSetKKTPolicy model lam_g := by
  ext m
  by_cases hm : m ∈ goodSet model
  · rw [wfPolicy1_of_mem model lam_g hm, goodSetKKTPolicy_of_mem lam_g hm,
      posPart_eq_self_iff.mpr (hP m hm)]
  · rw [wfPolicy1_of_notMem model lam_g hm, goodSetKKTPolicy_of_notMem lam_g hm]

/-- In the large-power regime $\bar{P} > \bar{P}_o$ ($0 < \lambda_g < \lambda_o$), every good-set
state achieves strictly positive computation rate under `wfPolicy1 model lam_g`, so the
second-stage support $\mathcal{S}^{(2)}$ of Algorithm A1 equals the entire good set
$\mathcal{G}$. -/
theorem wfSupport2_wfPolicy1_eq_goodSet (model : DiscreteFadingModel L M)
    {lam_o lam_g : ℝ} (hlam_g_pos : 0 < lam_g) (hlam_lt : lam_g < lam_o)
    (hP_lam_o : ∀ m ∈ goodSet model, 0 ≤ pKKT (model.h m) model.a lam_o)
    (hgap_lam_o :
      ∀ m ∈ goodSet model,
        0 ≤ tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam_o)) :
    wfSupport2 model (wfPolicy1 model lam_g) = goodSet model := by
  ext m
  rw [mem_wfSupport2_iff]
  refine ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, ?_⟩⟩
  have hPg_pos : 0 < pKKT (model.h m) model.a lam_g := by
    have hlt :=
      pKKT_strictAnti model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm) hlam_g_pos hlam_lt
    exact lt_of_le_of_lt (hP_lam_o m hm) hlt
  have hgap_g_pos :
      0 < tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam_g) := by
    have hlt := tangentGap_pKKT_lt_of_lt hm hlam_g_pos hlam_lt (hP_lam_o m hm)
    exact lt_of_le_of_lt (hgap_lam_o m hm) hlt
  have hderiv_g :
      rawRateSymDeriv (model.h m) model.a (pKKT (model.h m) model.a lam_g) =
        lam_g / (2 * Real.log 2) :=
    rawRateSymDeriv_pKKT model.a_ne_zero (h_ne_zero_of_mem_goodSet hm) hlam_g_pos
      (le_of_lt hPg_pos)
  have hlog_pos : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hslope_pos : 0 < lam_g / (2 * Real.log 2) := div_pos hlam_g_pos hlog_pos
  rw [wfPolicy1_of_mem model lam_g hm, posPart_eq_self_iff.mpr (le_of_lt hPg_pos)]
  rw [tangentGap_def, hderiv_g] at hgap_g_pos
  have hprod_pos : 0 < (lam_g / (2 * Real.log 2)) * pKKT (model.h m) model.a lam_g :=
    mul_pos hslope_pos hPg_pos
  linarith

/-- In the large-power regime of Theorem 2 ($\bar{P} > \bar{P}_o$), Algorithm A1 (`wfPolicy1` and
`wfPolicy2`) solves $DP1^{(s)}$ to global optimality in a single water-filling pass on
$\mathcal{G}$ (`\label{algo_water_filling}`, `T_W_Com_v2.tex:492-519`). -/
theorem isOptimalDP1Sym_wfPolicy1_of_large_power (model : DiscreteFadingModel L M)
    (hG : (goodSet model).Nonempty) (hPbar : PbarO model hG < model.Pbar) :
    ∃! lam_g : ℝ, 0 < lam_g ∧
      kktTotalPower model (goodSet model) lam_g = model.Pbar ∧
      wfPolicy1 model lam_g = goodSetKKTPolicy model lam_g ∧
      wfSupport2 model (wfPolicy1 model lam_g) = goodSet model ∧
      wfPolicy2 model (wfPolicy1 model lam_g) lam_g = wfPolicy1 model lam_g ∧
      IsOptimalDP1Sym model (wfPolicy1 model lam_g) := by
  have hPbar_pos : 0 < model.Pbar := lt_of_le_of_lt (PbarO_nonneg model hG) hPbar
  obtain ⟨lam_g, ⟨hlam_g_pos, hlam_lt, hsum_g, hOpt, _, _, _⟩, _⟩ :=
    thm_opt_large_p model hG hPbar
  have hP_lam_o : ∀ m ∈ goodSet model, 0 ≤ pKKT (model.h m) model.a (lambdaO model hG) :=
    fun _ hm ↦ pKKT_lambdaO_nonneg model hG hm
  have hgap_lam_o :
      ∀ m ∈ goodSet model,
        0 ≤ tangentGap (model.h m) model.a (pKKT (model.h m) model.a (lambdaO model hG)) :=
    fun _ hm ↦ tangentGap_pKKT_lambdaO_nonneg model hG hm
  have hPg_nonneg : ∀ m ∈ goodSet model, 0 ≤ pKKT (model.h m) model.a lam_g := fun m hm ↦
    le_of_lt (lt_of_le_of_lt (hP_lam_o m hm)
      (pKKT_strictAnti model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm) hlam_g_pos hlam_lt))
  have hq_eq : kktTotalPower model (goodSet model) lam_g = model.Pbar := by
    rw [kktTotalPower_def, ← hsum_g]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [posPart_eq_self_iff.mpr (hPg_nonneg m hm)]
  have hwf1_eq := wfPolicy1_eq_goodSetKKTPolicy model hPg_nonneg
  have hsupp_eq := wfSupport2_wfPolicy1_eq_goodSet model hlam_g_pos hlam_lt hP_lam_o hgap_lam_o
  have hwf2_eq : wfPolicy2 model (wfPolicy1 model lam_g) lam_g = wfPolicy1 model lam_g := by
    ext m
    by_cases hm : m ∈ goodSet model
    · have hm2 : m ∈ wfSupport2 model (wfPolicy1 model lam_g) := hsupp_eq.symm ▸ hm
      rw [wfPolicy2_of_mem model _ lam_g hm2, wfPolicy1_of_mem model lam_g hm]
    · have hm2 : m ∉ wfSupport2 model (wfPolicy1 model lam_g) := hsupp_eq.symm ▸ hm
      rw [wfPolicy2_of_notMem model _ lam_g hm2, wfPolicy1_of_notMem model lam_g hm]
  refine ⟨lam_g, ⟨hlam_g_pos, hq_eq, hwf1_eq, hsupp_eq, hwf2_eq, hwf1_eq.symm ▸ hOpt⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hq'_eq, -⟩
  rcases lt_trichotomy lam' lam_g with hlt | heq | hgt
  · have hq_pos : 0 < kktTotalPower model (goodSet model) lam_g := by rwa [hq_eq]
    linarith [kktTotalPower_strictAnti_of_pos model (goodSet model) hlam'_pos hlt hq_pos]
  · exact heq
  · have hq'_pos : 0 < kktTotalPower model (goodSet model) lam' := by rwa [hq'_eq]
    linarith [kktTotalPower_strictAnti_of_pos model (goodSet model) hlam_g_pos hgt hq'_pos]

end AlgorithmA1WaterFilling

section AlgorithmA2OrderingMethods

variable {L M : ℕ}

/-- Ordering Method 1 metric $O^{(1)}_m = \|\mathbf{h}_m\|^2 -
\left(\|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 - (\mathbf{h}_m^T \mathbf{a})^2\right)$
(Equation (27), `T_W_Com_v2.tex:568-572`). -/
noncomputable def orderMetric1 (h a : Vec L) : ℝ :=
  ‖h‖ ^ 2 - misalignment h a

theorem orderMetric1_def (h a : Vec L) :
    orderMetric1 h a = ‖h‖ ^ 2 - misalignment h a := rfl

/-- A channel state $m$ belongs to the good set $\mathcal{G}$ if and only if its Ordering Method 1
metric is strictly positive: $O^{(1)}_m > 0$. -/
theorem mem_goodSet_iff_orderMetric1_pos (model : DiscreteFadingModel L M) (m : Fin M) :
    m ∈ goodSet model ↔ 0 < orderMetric1 (model.h m) model.a := by
  rw [mem_goodSet_iff, orderMetric1_def, sub_pos]

/-- Zero-rate threshold power
$P_m^{(0)} = \frac{\|\mathbf{a}\|^2 - 1}{\|\mathbf{h}_m\|^2 - \epsilon(\mathbf{h}_m, \mathbf{a})}$
at which the unclipped symmetric rate satisfies $R_m(P_m^{(0)}) = 0$ (`T_W_Com_v2.tex:568`). -/
noncomputable def zeroRatePower (h a : Vec L) : ℝ :=
  (‖a‖ ^ 2 - 1) / orderMetric1 h a

theorem zeroRatePower_def (h a : Vec L) :
    zeroRatePower h a = (‖a‖ ^ 2 - 1) / orderMetric1 h a := rfl

theorem zeroRatePower_nonneg {h a : Vec L} (hO : 0 < orderMetric1 h a) (ha : 1 ≤ ‖a‖ ^ 2) :
    0 ≤ zeroRatePower h a :=
  div_nonneg (sub_nonneg.mpr ha) (le_of_lt hO)

theorem zeroRatePower_pos {h a : Vec L} (hO : 0 < orderMetric1 h a) (ha : 1 < ‖a‖ ^ 2) :
    0 < zeroRatePower h a :=
  div_pos (sub_pos.mpr ha) hO

/-- For any good-set channel vector ($O^{(1)} > 0$) and decoding vector with
$\|\mathbf{a}\|^2 \ge 1$, evaluating the unclipped symmetric rate at `zeroRatePower h a` gives
$R_m(P_m^{(0)}) = 0$ (`T_W_Com_v2.tex:568`). -/
theorem rawRateSym_zeroRatePower_eq_zero {h a : Vec L} (hO : 0 < orderMetric1 h a)
    (ha : 1 ≤ ‖a‖ ^ 2) :
    rawRateSym h a (zeroRatePower h a) = 0 := by
  have ha_ne : a ≠ 0 := by
    intro h0
    have : ‖a‖ ^ 2 = 0 := by simp [h0]
    linarith
  have hP_nonneg : 0 ≤ zeroRatePower h a := zeroRatePower_nonneg hO ha
  have hden_pos : 0 < ‖a‖ ^ 2 + zeroRatePower h a * misalignment h a :=
    symRate_den_pos h ha_ne hP_nonneg
  have hO_ne : orderMetric1 h a ≠ 0 := ne_of_gt hO
  have hmul : zeroRatePower h a * orderMetric1 h a = ‖a‖ ^ 2 - 1 :=
    div_mul_cancel₀ (‖a‖ ^ 2 - 1) hO_ne
  rw [orderMetric1_def] at hmul
  have hnum_eq_den :
      1 + zeroRatePower h a * ‖h‖ ^ 2 = ‖a‖ ^ 2 + zeroRatePower h a * misalignment h a := by
    linarith
  change (1 / 2 : ℝ) *
    Real.logb 2
      ((1 + zeroRatePower h a * ‖h‖ ^ 2) / (‖a‖ ^ 2 + zeroRatePower h a * misalignment h a)) = 0
  rw [hnum_eq_den, div_self (ne_of_gt hden_pos), Real.logb_one, mul_zero]

/-- For $O^{(1)}_m > 0$, $\|\mathbf{a}\|^2 \ge 1$, and $P \ge 0$, the symmetric computation rate
$R_m(P)$ is strictly positive if and only if $P$ exceeds the threshold power `zeroRatePower h a`
(`T_W_Com_v2.tex:568-572`). -/
theorem rawRateSym_pos_iff_gt_zeroRatePower {h a : Vec L} (hO : 0 < orderMetric1 h a)
    (ha : 1 ≤ ‖a‖ ^ 2) {P : ℝ} (hP : 0 ≤ P) :
    0 < rawRateSym h a P ↔ zeroRatePower h a < P := by
  have ha_ne : a ≠ 0 := by
    intro h0
    have : ‖a‖ ^ 2 = 0 := by simp [h0]
    linarith
  have hnum_pos : 0 < 1 + P * ‖h‖ ^ 2 := symRate_num_pos h hP
  have hden_pos : 0 < ‖a‖ ^ 2 + P * misalignment h a := symRate_den_pos h ha_ne hP
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change 0 < (1 / 2 : ℝ) *
    (Real.log ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)) / Real.log 2) ↔
    zeroRatePower h a < P
  have hfactor_pos : 0 < (1 / 2 : ℝ) / Real.log 2 := by positivity
  have h1 :
      0 < (1 / 2 : ℝ) * (Real.log ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)) /
        Real.log 2) ↔
      0 < Real.log ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)) := by
    constructor
    · intro hpos
      have hdiv_pos :
          0 < Real.log ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)) / Real.log 2 :=
        pos_of_mul_pos_right hpos (by norm_num)
      exact (div_pos_iff_of_pos_right hlog2_pos).mp hdiv_pos
    · intro hlog_pos
      exact mul_pos (by norm_num) (div_pos hlog_pos hlog2_pos)
  rw [h1, Real.log_pos_iff (le_of_lt (div_pos hnum_pos hden_pos)), one_lt_div hden_pos]
  have h2 :
      ‖a‖ ^ 2 + P * misalignment h a < 1 + P * ‖h‖ ^ 2 ↔
        ‖a‖ ^ 2 - 1 < P * orderMetric1 h a := by
    rw [orderMetric1_def]
    constructor <;> intro hlt <;> linarith
  rw [h2, zeroRatePower_def, div_lt_iff₀ hO]

/-- When $\|\mathbf{a}\|^2 > 1$, a larger Ordering Method 1 metric $O^{(1)}_m$ corresponds to a
strictly smaller threshold power needed for the computation rate to become positive
(`T_W_Com_v2.tex:572`). -/
theorem zeroRatePower_lt_iff_orderMetric1_gt {h1 h2 a : Vec L} (ha : 1 < ‖a‖ ^ 2)
    (hO1 : 0 < orderMetric1 h1 a) (hO2 : 0 < orderMetric1 h2 a) :
    zeroRatePower h1 a < zeroRatePower h2 a ↔ orderMetric1 h2 a < orderMetric1 h1 a := by
  unfold zeroRatePower
  have hnum_pos : 0 < ‖a‖ ^ 2 - 1 := sub_pos.mpr ha
  rw [div_lt_div_iff₀ hO1 hO2]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (le_of_lt hnum_pos),
    fun h ↦ mul_lt_mul_of_pos_left h hnum_pos⟩

/-- Ordering Method 2 metric
$O^{(2)}_m = \frac{\|\mathbf{h}_m\|^2}{\|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 -
(\mathbf{h}_m^T \mathbf{a})^2}$
(Equation (28), `T_W_Com_v2.tex:574-578`). -/
noncomputable def orderMetric2 (h a : Vec L) : ℝ :=
  ‖h‖ ^ 2 / misalignment h a

theorem orderMetric2_def (h a : Vec L) :
    orderMetric2 h a = ‖h‖ ^ 2 / misalignment h a := rfl

theorem orderMetric2_pos {h a : Vec L} (hh : h ≠ 0) (hmis : 0 < misalignment h a) :
    0 < orderMetric2 h a :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr hh)) hmis

/-- Every non-collinear channel state $m$ in the good set $\mathcal{G}$ has Ordering Method 2
metric strictly greater than $1$: $O^{(2)}_m > 1$. -/
theorem one_lt_orderMetric2_of_mem_goodSet {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) (hmis : 0 < misalignment (model.h m) model.a) :
    1 < orderMetric2 (model.h m) model.a := by
  rw [orderMetric2_def, one_lt_div hmis]
  exact (mem_goodSet_iff model m).mp hm

/-- High-power asymptotic limit underlying Ordering Method 2 (`T_W_Com_v2.tex:574`): for any
nonzero channel vector $\mathbf{h}_m \ne 0$ that is not collinear with $\mathbf{a}$
($\epsilon(\mathbf{h}_m, \mathbf{a}) > 0$),
$$\lim_{P_m \to \infty} R_m(P_m) = \frac{1}{2}\log_2 O^{(2)}_m =
\frac{1}{2}\log_2 \frac{\|\mathbf{h}_m\|^2}
{\|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 - (\mathbf{h}_m^T \mathbf{a})^2}.$$ -/
theorem tendsto_rawRateSym_atTop {h a : Vec L} (hh : h ≠ 0) (hmis : 0 < misalignment h a) :
    Tendsto (rawRateSym h a) atTop (nhds ((1 / 2 : ℝ) * Real.logb 2 (orderMetric2 h a))) := by
  have hmis_ne : misalignment h a ≠ 0 := ne_of_gt hmis
  have hO2_pos : 0 < orderMetric2 h a := orderMetric2_pos hh hmis
  have h_num : Tendsto (fun P : ℝ ↦ P⁻¹ + ‖h‖ ^ 2) atTop (nhds (0 + ‖h‖ ^ 2)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  have h_den :
      Tendsto (fun P : ℝ ↦ P⁻¹ * ‖a‖ ^ 2 + misalignment h a) atTop
        (nhds (0 * ‖a‖ ^ 2 + misalignment h a)) :=
    (tendsto_inv_atTop_zero.mul tendsto_const_nhds).add tendsto_const_nhds
  rw [zero_add] at h_num
  rw [zero_mul, zero_add] at h_den
  have h_quot :
      Tendsto (fun P : ℝ ↦ (P⁻¹ + ‖h‖ ^ 2) / (P⁻¹ * ‖a‖ ^ 2 + misalignment h a)) atTop
        (nhds (orderMetric2 h a)) := by
    rw [orderMetric2_def]
    exact h_num.div h_den hmis_ne
  have h_ratio :
      Tendsto (fun P : ℝ ↦ (1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)) atTop
        (nhds (orderMetric2 h a)) := by
    refine h_quot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have hP_ne : P ≠ 0 := ne_of_gt hP
    field_simp [hP_ne]
  have h_log :
      Tendsto (fun P : ℝ ↦ Real.log ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)))
        atTop (nhds (Real.log (orderMetric2 h a))) :=
    (Real.continuousAt_log (ne_of_gt hO2_pos)).tendsto.comp h_ratio
  have h_logb :
      Tendsto (fun P : ℝ ↦ Real.logb 2 ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)))
        atTop (nhds (Real.logb 2 (orderMetric2 h a))) :=
    h_log.div_const (Real.log 2)
  exact h_logb.const_mul (1 / 2 : ℝ)

/-- Single support-solving step of Algorithm A2 (`\label{algo_iter_order}`, Lines 7–11,
`T_W_Com_v2.tex:533-538`): runs the $DP2^{(s)}$ solver `solveDP2` on $\mathcal{S}$ (zeroing outside
$\mathcal{S}$), and if any state $m \in \mathcal{S}$ has zero clipped rate $R_m^+(P_m') = 0$,
filters to $\tilde{\mathcal{S}} = \{m \in \mathcal{S} \mid R_m(P_m') > 0\}$ and re-solves on
$\tilde{\mathcal{S}}$ (zeroing outside $\tilde{\mathcal{S}}$). -/
noncomputable def iterOrderSolveStep (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M) (S : Finset (Fin M)) :
    SymmetricPolicy M := by
  classical
  let P1 : SymmetricPolicy M := fun m ↦ if m ∈ S then solveDP2 S m else 0
  exact if ∃ m ∈ S, compRateSym (model.h m) model.a (P1 m) = 0 then
    let Stilde : Finset (Fin M) :=
      S.filter (fun m ↦ 0 < rawRateSym (model.h m) model.a (P1 m))
    fun m ↦ if m ∈ Stilde then solveDP2 Stilde m else 0
  else
    P1

private theorem isFeasibleDP1Sym_restrict {model : DiscreteFadingModel L M}
    {T : Finset (Fin M)} {P : SymmetricPolicy M} (hP : IsFeasibleDP2Sym model T P) :
    IsFeasibleDP1Sym model (fun m ↦ if m ∈ T then P m else 0) := by
  classical
  refine ⟨fun m ↦ ?_, ?_⟩
  · split_ifs with hm
    · exact hP.nonneg m hm
    · exact le_rfl
  · rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine (Finset.sum_congr rfl fun m hm ↦ ?_).trans_le hP.avg_power_le
      simp [hm]
    · intro m _ hm
      simp [hm]

/-- Whenever `solveDP2` returns a $DP2^{(s)}$-feasible policy on each support set,
`iterOrderSolveStep` returns a $DP1^{(s)}$-feasible policy. -/
theorem isFeasibleDP1Sym_iterOrderSolveStep (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M)
    (hsolve : ∀ T : Finset (Fin M), IsFeasibleDP2Sym model T (solveDP2 T))
    (S : Finset (Fin M)) :
    IsFeasibleDP1Sym model (iterOrderSolveStep model solveDP2 S) := by
  classical
  unfold iterOrderSolveStep
  dsimp only
  split_ifs
  · exact isFeasibleDP1Sym_restrict (hsolve _)
  · exact isFeasibleDP1Sym_restrict (hsolve S)

/-- Iterative shrinkage loop of Algorithm A2 (`\label{algo_iter_order}`, Lines 5–13,
`T_W_Com_v2.tex:531-540`): given the current accepted policy `cur` and the remaining ordered channel
list `rem`, evaluates `iterOrderSolveStep` on `rem.toFinset`, accepts the candidate and drops the
head channel state if its $DP1^{(s)}$ objective is at least that of `cur`, and terminates
otherwise. -/
noncomputable def iterOrderLoop (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M) :
    SymmetricPolicy M → List (Fin M) → SymmetricPolicy M
  | cur, [] => cur
  | cur, m :: tail =>
      let cand := iterOrderSolveStep model solveDP2 (m :: tail).toFinset
      have := Classical.dec (dp1SymObj model cur ≤ dp1SymObj model cand)
      if dp1SymObj model cur ≤ dp1SymObj model cand then
        iterOrderLoop model solveDP2 cand tail
      else
        cur

/-- Algorithm A2 (`\label{algo_iter_order}`, `T_W_Com_v2.tex:521-542`) initialized at the zero
policy on the ordered list of good-set channel states `orderedGood`. -/
noncomputable def iterOrderAlgo (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M) (orderedGood : List (Fin M)) :
    SymmetricPolicy M :=
  iterOrderLoop model solveDP2 0 orderedGood

theorem isFeasibleDP1Sym_iterOrderLoop (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M)
    (hsolve : ∀ T : Finset (Fin M), IsFeasibleDP2Sym model T (solveDP2 T))
    (cur : SymmetricPolicy M) (hcur : IsFeasibleDP1Sym model cur) (rem : List (Fin M)) :
    IsFeasibleDP1Sym model (iterOrderLoop model solveDP2 cur rem) := by
  induction rem generalizing cur with
  | nil => exact hcur
  | cons m tail ih =>
    unfold iterOrderLoop; dsimp only; split_ifs
    · exact ih _ (isFeasibleDP1Sym_iterOrderSolveStep model solveDP2 hsolve (m :: tail).toFinset)
    · exact hcur

/-- Feasibility of Algorithm A2 (`\label{algo_iter_order}`, `T_W_Com_v2.tex:521-542`): whenever
`solveDP2` produces a $DP2^{(s)}$-feasible policy on every support set, `iterOrderAlgo` returns a
feasible policy for $DP1^{(s)}$. -/
theorem isFeasibleDP1Sym_iterOrderAlgo (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M)
    (hsolve : ∀ T : Finset (Fin M), IsFeasibleDP2Sym model T (solveDP2 T))
    (orderedGood : List (Fin M)) :
    IsFeasibleDP1Sym model (iterOrderAlgo model solveDP2 orderedGood) :=
  isFeasibleDP1Sym_iterOrderLoop model solveDP2 hsolve 0 (isFeasibleDP1Sym_zero model) orderedGood

/-- Monotonicity of Algorithm A2's iterative loop (`\label{algo_iter_order}`,
`T_W_Com_v2.tex:531-541`): every iteration preserves or improves the $DP1^{(s)}$ objective value. -/
theorem dp1SymObj_iterOrderLoop_mono (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M)
    (cur : SymmetricPolicy M) (rem : List (Fin M)) :
    dp1SymObj model cur ≤ dp1SymObj model (iterOrderLoop model solveDP2 cur rem) := by
  induction rem generalizing cur with
  | nil => exact le_rfl
  | cons m tail ih =>
    unfold iterOrderLoop; dsimp only; split_ifs with hle
    · exact le_trans hle (ih _)
    · exact le_rfl

/-- On any nonempty ordered list of channel states, Algorithm A2 achieves an objective at least as
large as its first solve step on the full initial support `orderedGood.toFinset`. -/
theorem dp1SymObj_first_step_le_iterOrderAlgo (model : DiscreteFadingModel L M)
    (solveDP2 : Finset (Fin M) → SymmetricPolicy M)
    {orderedGood : List (Fin M)} (hne : orderedGood ≠ []) :
    dp1SymObj model (iterOrderSolveStep model solveDP2 orderedGood.toFinset) ≤
      dp1SymObj model (iterOrderAlgo model solveDP2 orderedGood) := by
  rcases orderedGood with _ | ⟨m, tail⟩
  · exact False.elim (hne rfl)
  · unfold iterOrderAlgo iterOrderLoop; dsimp only
    have h0 : dp1SymObj model 0 ≤
        dp1SymObj model (iterOrderSolveStep model solveDP2 (m :: tail).toFinset) := by
      rw [dp1SymObj_zero]; exact dp1SymObj_nonneg model _
    split_ifs
    exact dp1SymObj_iterOrderLoop_mono model solveDP2 _ tail

end AlgorithmA2OrderingMethods

section AlgorithmA3ExhaustiveSearch

variable {L M : ℕ}

/-- Candidate policy produced by Algorithm A3 (`\label{algo_exhaustive_search}`, Lines 3–5,
`T_W_Com_v2.tex:592-596`) for a support set $\mathcal{S} \subseteq \{1, \ldots, M\}$: solves the
unique KKT multiplier $\lambda^* > 0$ on $\mathcal{S}$ via Lemma 3 whenever $\mathcal{S}$ has
nonzero channel states, at least one non-orthogonal state, and $\bar{P} > 0$, allocating
$(P_m^{\mathrm{KKT}}(\lambda^*))^+$ on $\mathcal{S}$ and $0$ outside $\mathcal{S}$; otherwise
returns the zero policy. -/
noncomputable def exhaustiveCand (model : DiscreteFadingModel L M) (S : Finset (Fin M)) :
    SymmetricPolicy M := by
  classical
  exact if hS : (∀ m ∈ S, model.h m ≠ 0) ∧ (∃ m ∈ S, ⟪model.h m, model.a⟫_ℝ ≠ 0) ∧
      0 < model.Pbar then
    let lamStar := (existsUnique_kkt_multiplier model S hS.1 hS.2.1 hS.2.2).choose
    fun m ↦ if m ∈ S then posPart (pKKT (model.h m) model.a lamStar) else 0
  else
    0

/-- Every candidate policy `exhaustiveCand model S` evaluated by Algorithm A3 is feasible for
$DP1^{(s)}$. -/
theorem isFeasibleDP1Sym_exhaustiveCand (model : DiscreteFadingModel L M) (S : Finset (Fin M)) :
    IsFeasibleDP1Sym model (exhaustiveCand model S) := by
  classical
  unfold exhaustiveCand; split_ifs with hS
  · have hspec := (existsUnique_kkt_multiplier model S hS.1 hS.2.1 hS.2.2).choose_spec.1
    refine ⟨fun m ↦ by split_ifs; exacts [posPart_nonneg _, le_rfl], ?_⟩
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine (Finset.sum_congr rfl fun m hm ↦ by simp [hm]).trans_le (le_of_eq hspec.2)
    · intro m _ hm; simp [hm]
  · exact isFeasibleDP1Sym_zero model

/-- Unconditional global optimality of Algorithm A3 (`\label{algo_exhaustive_search}`,
`T_W_Com_v2.tex:583-612`) for $DP1^{(s)}$: there exists a subset $\mathcal{S} \subseteq
\mathcal{G}$ whose KKT candidate policy `exhaustiveCand model S` is globally optimal for
$DP1^{(s)}$ and maximizes `dp1SymObj model (exhaustiveCand model T)` over all subsets
$\mathcal{T} \subseteq \{1, \ldots, M\}$. -/
theorem exhaustiveSearch_isOptimalDP1Sym (model : DiscreteFadingModel L M) :
    ∃ S ∈ (goodSet model).powerset,
      IsOptimalDP1Sym model (exhaustiveCand model S) ∧
        ∀ T : Finset (Fin M),
          dp1SymObj model (exhaustiveCand model T) ≤
            dp1SymObj model (exhaustiveCand model S) := by
  classical
  obtain ⟨Pstar, hOpt⟩ := exists_isOptimalDP1Sym model
  by_cases hPos : 0 < dp1SymObj model Pstar
  · set S := activeSetSym Pstar
    have hS_sub : S ⊆ goodSet model := (thm_noc1 hOpt hPos).2
    have hS_ne : ∀ m ∈ S, model.h m ≠ 0 := fun _ hm ↦ h_ne_zero_of_mem_goodSet (hS_sub hm)
    have hex_rate : ∃ m : Fin M, 0 < rawRateSym (model.h m) model.a (Pstar m) := by
      by_contra hno; push Not at hno
      have h0 : dp1SymObj model Pstar = 0 := by
        rw [dp1SymObj_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [compRateSym_def, posPart_eq_zero_iff.mpr (hno m), mul_zero]
      linarith
    obtain ⟨m0, hm0_rate⟩ := hex_rate
    obtain ⟨hm0_pos, hm0_inner⟩ :=
      pos_and_inner_ne_zero_of_rawRateSym_pos model.one_le_norm_a_sq (hOpt.1.nonneg m0) hm0_rate
    have hm0_S : m0 ∈ S := (mem_activeSetSym_iff Pstar m0).mpr hm0_pos
    have hAlign : ∃ m ∈ S, ⟪model.h m, model.a⟫_ℝ ≠ 0 := ⟨m0, hm0_S, hm0_inner⟩
    have hPbar_pos : 0 < model.Pbar := by
      have hterm : 0 < model.f m0 * Pstar m0 := mul_pos (model.f_pos m0) hm0_pos
      have hle := Finset.single_le_sum
        (fun m _ ↦ mul_nonneg (model.f_nonneg m) (hOpt.1.nonneg m)) (Finset.mem_univ m0)
      linarith [hOpt.1.avg_power_le]
    have hcond : (∀ m ∈ S, model.h m ≠ 0) ∧ (∃ m ∈ S, ⟪model.h m, model.a⟫_ℝ ≠ 0) ∧
        0 < model.Pbar := ⟨hS_ne, hAlign, hPbar_pos⟩
    obtain ⟨hzero, hOpt2, _⟩ := isOptimalDP2Sym_of_isOptimalDP1Sym hOpt hPos
    have hspec := (existsUnique_kkt_multiplier model S hcond.1 hcond.2.1 hcond.2.2).choose_spec.1
    have hEq_on_S := eq_posPart_pKKT_of_isOptimalDP2Sym model S hcond.1 hspec.1 hspec.2 hOpt2
    have hcand_eq : exhaustiveCand model S = Pstar := by
      ext m
      unfold exhaustiveCand
      split_ifs with h1
      · dsimp only
        split_ifs with hm
        · exact (hEq_on_S m hm).symm
        · exact (hzero m hm).symm
      · exact False.elim (h1 hcond)
    refine ⟨S, Finset.mem_powerset.mpr hS_sub, hcand_eq.symm ▸ hOpt, fun T ↦ ?_⟩
    rw [hcand_eq]
    exact hOpt.2 (exhaustiveCand model T) (isFeasibleDP1Sym_exhaustiveCand model T)
  · have hPstar_le : dp1SymObj model Pstar ≤ 0 := not_lt.mp hPos
    have hcand0 : exhaustiveCand model ∅ = 0 := by
      unfold exhaustiveCand; split_ifs with h1
      · rcases h1.2.1 with ⟨m, hm, _⟩; exact False.elim (Finset.notMem_empty m hm)
      · rfl
    have hOpt0 : IsOptimalDP1Sym model (exhaustiveCand model ∅) := by
      rw [hcand0]; refine ⟨isFeasibleDP1Sym_zero model, fun P hP ↦ ?_⟩
      rw [dp1SymObj_zero]; exact le_trans (hOpt.2 P hP) hPstar_le
    exact ⟨∅, Finset.empty_mem_powerset _, hOpt0,
      fun T ↦ hOpt0.2 (exhaustiveCand model T) (isFeasibleDP1Sym_exhaustiveCand model T)⟩

end AlgorithmA3ExhaustiveSearch

section Example1NumericalBenchmark

/-- The 2-user, 4-state discrete fading channel model of Section III-C Example 1
(Tables I and II, `T_W_Com_v2.tex:619-646`):
- $\mathbf{h}_1 = (1, 0.5)^T$ with probability $f_1 = 0.6 \times 0.8 = 0.48$ (index `0`),
- $\mathbf{h}_2 = (1, 2)^T$ with probability $f_2 = 0.6 \times 0.2 = 0.12$ (index `1`),
- $\mathbf{h}_3 = (3, 0.5)^T$ with probability $f_3 = 0.4 \times 0.8 = 0.32$ (index `2`),
- $\mathbf{h}_4 = (3, 2)^T$ with probability $f_4 = 0.4 \times 0.2 = 0.08$ (index `3`),
with decoding coefficient vector $\mathbf{a} = (1, 1)^T$ and power budget $\bar{P} \ge 0$. -/
noncomputable def example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) : DiscreteFadingModel 2 4 where
  h m :=
    match m with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0.5]
    | ⟨1, _⟩ => WithLp.toLp 2 ![1, 2]
    | ⟨2, _⟩ => WithLp.toLp 2 ![3, 0.5]
    | ⟨3, _⟩ => WithLp.toLp 2 ![3, 2]
  f m :=
    match m with
    | ⟨0, _⟩ => 0.48
    | ⟨1, _⟩ => 0.12
    | ⟨2, _⟩ => 0.32
    | ⟨3, _⟩ => 0.08
  a := onesVec 2
  Pbar := Pbar
  f_pos m := by
    fin_cases m <;> norm_num
  sum_f := by
    rw [Fin.sum_univ_four]
    norm_num
  one_le_norm_a_sq := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two, onesVec_apply, onesVec_apply]
    norm_num
  Pbar_nonneg := hPbar

@[simp]
theorem norm_a_sq_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    ‖(example1Model Pbar hPbar).a‖ ^ 2 = 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two]
  norm_num [example1Model]

/-- Explicit channel norm squares $\|\mathbf{h}_m\|^2$ for the four states of Example 1:
$\|\mathbf{h}_1\|^2 = 5/4$, $\|\mathbf{h}_2\|^2 = 5$, $\|\mathbf{h}_3\|^2 = 37/4$,
$\|\mathbf{h}_4\|^2 = 13$. -/
theorem norm_h_sq_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    ‖(example1Model Pbar hPbar).h 0‖ ^ 2 = 5 / 4 ∧
      ‖(example1Model Pbar hPbar).h 1‖ ^ 2 = 5 ∧
      ‖(example1Model Pbar hPbar).h 2‖ ^ 2 = 37 / 4 ∧
      ‖(example1Model Pbar hPbar).h 3‖ ^ 2 = 13 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [norm_sq_eq_sum, Fin.sum_univ_two]
    norm_num [example1Model]

/-- Explicit Cauchy–Schwarz misalignments $\epsilon(\mathbf{h}_m, \mathbf{a})$ for the four states
of Example 1:
$\epsilon(\mathbf{h}_1, \mathbf{a}) = 1/4$, $\epsilon(\mathbf{h}_2, \mathbf{a}) = 1$,
$\epsilon(\mathbf{h}_3, \mathbf{a}) = 25/4$, $\epsilon(\mathbf{h}_4, \mathbf{a}) = 1$. -/
theorem misalignment_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    misalignment ((example1Model Pbar hPbar).h 0) (example1Model Pbar hPbar).a = 1 / 4 ∧
      misalignment ((example1Model Pbar hPbar).h 1) (example1Model Pbar hPbar).a = 1 ∧
      misalignment ((example1Model Pbar hPbar).h 2) (example1Model Pbar hPbar).a = 25 / 4 ∧
      misalignment ((example1Model Pbar hPbar).h 3) (example1Model Pbar hPbar).a = 1 := by
  have hnorm := norm_h_sq_example1Model Pbar hPbar; have ha := norm_a_sq_example1Model Pbar hPbar
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [misalignment_def, hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2, ha,
      inner_eq_sum, Fin.sum_univ_two]; norm_num [example1Model])

/-- Explicit Ordering Method 1 metrics $O^{(1)}_m = \|\mathbf{h}_m\|^2 -
\epsilon(\mathbf{h}_m, \mathbf{a})$ for the four states of Example 1:
$O^{(1)}_1 = 1$, $O^{(1)}_2 = 4$, $O^{(1)}_3 = 3$, $O^{(1)}_4 = 12$.
In particular, Ordering Method 1 orders the states in ascending order as
$O^{(1)}_1 < O^{(1)}_3 < O^{(1)}_2 < O^{(1)}_4$. -/
theorem orderMetric1_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    orderMetric1 ((example1Model Pbar hPbar).h 0) (example1Model Pbar hPbar).a = 1 ∧
      orderMetric1 ((example1Model Pbar hPbar).h 1) (example1Model Pbar hPbar).a = 4 ∧
      orderMetric1 ((example1Model Pbar hPbar).h 2) (example1Model Pbar hPbar).a = 3 ∧
      orderMetric1 ((example1Model Pbar hPbar).h 3) (example1Model Pbar hPbar).a = 12 := by
  have hn := norm_h_sq_example1Model Pbar hPbar; have hm := misalignment_example1Model Pbar hPbar
  exact ⟨by rw [orderMetric1_def, hn.1, hm.1]; norm_num,
    by rw [orderMetric1_def, hn.2.1, hm.2.1]; norm_num,
    by rw [orderMetric1_def, hn.2.2.1, hm.2.2.1]; norm_num,
    by rw [orderMetric1_def, hn.2.2.2, hm.2.2.2]; norm_num⟩

/-- Explicit Ordering Method 2 metrics $O^{(2)}_m = \|\mathbf{h}_m\|^2 /
\epsilon(\mathbf{h}_m, \mathbf{a})$ for the four states of Example 1:
$O^{(2)}_1 = 5$, $O^{(2)}_2 = 5$, $O^{(2)}_3 = 37/25 = 1.48$, $O^{(2)}_4 = 13$.
In particular, Ordering Method 2 ranks state 3 (index `2`) below state 1 (index `0`),
$O^{(2)}_3 < O^{(2)}_1 = O^{(2)}_2 < O^{(2)}_4$, producing a different channel ordering from
Ordering Method 1 (`T_W_Com_v2.tex:691-693`). -/
theorem orderMetric2_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    orderMetric2 ((example1Model Pbar hPbar).h 0) (example1Model Pbar hPbar).a = 5 ∧
      orderMetric2 ((example1Model Pbar hPbar).h 1) (example1Model Pbar hPbar).a = 5 ∧
      orderMetric2 ((example1Model Pbar hPbar).h 2) (example1Model Pbar hPbar).a = 37 / 25 ∧
      orderMetric2 ((example1Model Pbar hPbar).h 3) (example1Model Pbar hPbar).a = 13 := by
  have hn := norm_h_sq_example1Model Pbar hPbar; have hm := misalignment_example1Model Pbar hPbar
  exact ⟨by rw [orderMetric2_def, hn.1, hm.1]; norm_num,
    by rw [orderMetric2_def, hn.2.1, hm.2.1]; norm_num,
    by rw [orderMetric2_def, hn.2.2.1, hm.2.2.1]; norm_num,
    by rw [orderMetric2_def, hn.2.2.2, hm.2.2.2]; norm_num⟩

/-- Explicit zero-rate threshold powers $P_m^{(0)} = (\|\mathbf{a}\|^2 - 1) / O^{(1)}_m$ for the
four states of Example 1:
$P_1^{(0)} = 1$, $P_2^{(0)} = 1/4$, $P_3^{(0)} = 1/3$, $P_4^{(0)} = 1/12$. -/
theorem zeroRatePower_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    zeroRatePower ((example1Model Pbar hPbar).h 0) (example1Model Pbar hPbar).a = 1 ∧
      zeroRatePower ((example1Model Pbar hPbar).h 1) (example1Model Pbar hPbar).a = 1 / 4 ∧
      zeroRatePower ((example1Model Pbar hPbar).h 2) (example1Model Pbar hPbar).a = 1 / 3 ∧
      zeroRatePower ((example1Model Pbar hPbar).h 3) (example1Model Pbar hPbar).a = 1 / 12 := by
  have ha := norm_a_sq_example1Model Pbar hPbar; have hO := orderMetric1_example1Model Pbar hPbar
  exact ⟨by rw [zeroRatePower_def, ha, hO.1]; norm_num,
    by rw [zeroRatePower_def, ha, hO.2.1]; norm_num,
    by rw [zeroRatePower_def, ha, hO.2.2.1]; norm_num,
    by rw [zeroRatePower_def, ha, hO.2.2.2]; norm_num⟩

/-- In Example 1, all four channel states belong to the good set:
$\mathcal{G} = \{1, 2, 3, 4\}$ (`T_W_Com_v2.tex:620`). -/
@[simp]
theorem goodSet_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    goodSet (example1Model Pbar hPbar) = Finset.univ := by
  have hO1 := orderMetric1_example1Model Pbar hPbar
  ext m; simp only [mem_goodSet_iff_orderMetric1_pos, Finset.mem_univ, iff_true]
  fin_cases m
  · change 0 < orderMetric1 ((example1Model Pbar hPbar).h 0) _; rw [hO1.1]; norm_num
  · change 0 < orderMetric1 ((example1Model Pbar hPbar).h 1) _; rw [hO1.2.1]; norm_num
  · change 0 < orderMetric1 ((example1Model Pbar hPbar).h 2) _; rw [hO1.2.2.1]; norm_num
  · change 0 < orderMetric1 ((example1Model Pbar hPbar).h 3) _; rw [hO1.2.2.2]; norm_num

/-- In Example 1, the bad set is empty: $\mathcal{B} = \emptyset$. -/
@[simp]
theorem badSet_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    badSet (example1Model Pbar hPbar) = ∅ := by
  ext m; simp only [Finset.notMem_empty, iff_false]
  intro hm
  exact Finset.disjoint_left.mp (disjoint_goodSet_badSet _)
    ((goodSet_example1Model Pbar hPbar).symm ▸ Finset.mem_univ m) hm

/-- The good set of Example 1 is nonempty. -/
theorem goodSet_example1Model_nonempty (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    (goodSet (example1Model Pbar hPbar)).Nonempty :=
  (goodSet_example1Model Pbar hPbar).symm ▸ ⟨0, Finset.mem_univ 0⟩

private theorem two_mul_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  let g : ℝ → ℝ := fun u ↦ Real.log u - 2 * (u - 1) / (u + 1)
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ),
      HasDerivAt g ((u - 1) ^ 2 / (u * (u + 1) ^ 2)) u := fun u hu ↦ by
    have hu_pos : (0 : ℝ) < u := by change 1 ≤ u at hu; linarith
    have hu1_pos : (0 : ℝ) < u + 1 := by linarith
    have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (ne_of_gt hu_pos)
    have hnum : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1)) 2 u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun x : ℝ ↦ x + 1) 1 u := (hasDerivAt_id u).add_const 1
    refine (h1.sub (hnum.div hden (ne_of_gt hu1_pos))).congr_deriv ?_
    field_simp [ne_of_gt hu_pos, ne_of_gt hu1_pos]; ring
  have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu1 : (1 : ℝ) ≤ u := interior_subset hu
        have hu_pos : (0 : ℝ) < u := by linarith
        rw [(hderiv u hu1).deriv]
        positivity)
  have h0 : g 1 ≤ g t := hmono (le_refl (1 : ℝ)) ht ht
  dsimp only [g] at h0; rw [Real.log_one] at h0; linarith

private theorem le_tangentZeroLam_of_witness {L M : ℕ} {model : DiscreteFadingModel L M}
    {m : Fin M} (hm : m ∈ goodSet model) {x lam_lo : ℝ} (hx : 0 ≤ x)
    (ht : 1 ≤ (1 + x * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 + x * misalignment (model.h m) model.a))
    (hgap : ⟪model.h m, model.a⟫_ℝ ^ 2 * x /
        ((1 + x * ‖model.h m‖ ^ 2) * (‖model.a‖ ^ 2 + x * misalignment (model.h m) model.a)) ≤
      2 * ((1 + x * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 + x * misalignment (model.h m) model.a) - 1) /
        ((1 + x * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 + x * misalignment (model.h m) model.a) + 1))
    (hlam : lam_lo ≤ ⟪model.h m, model.a⟫_ℝ ^ 2 /
      ((1 + x * ‖model.h m‖ ^ 2) * (‖model.a‖ ^ 2 + x * misalignment (model.h m) model.a))) :
    lam_lo ≤ tangentZeroLam model m := by
  set lam_x := rawRateSymScaledDeriv (model.h m) model.a x
  have hpx : pKKT (model.h m) model.a lam_x = x :=
    pKKT_rawRateSymScaledDeriv model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm) hx
  have hlog_ge := two_mul_sub_div_add_le_log ht
  have hgap_nn : 0 ≤ tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam_x) := by
    rw [hpx, tangentGap_def, rawRateSymDeriv_def, ← symRate_denom_poly_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have heq : rawRateSym (model.h m) model.a x -
        (1 / (2 * Real.log 2)) * (⟪model.h m, model.a⟫_ℝ ^ 2 /
          ((1 + x * ‖model.h m‖ ^ 2) * (‖model.a‖ ^ 2 +
            x * misalignment (model.h m) model.a))) * x =
        (1 / (2 * Real.log 2)) *
          (Real.log ((1 + x * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 +
            x * misalignment (model.h m) model.a)) -
            ⟪model.h m, model.a⟫_ℝ ^ 2 * x /
              ((1 + x * ‖model.h m‖ ^ 2) * (‖model.a‖ ^ 2 +
                x * misalignment (model.h m) model.a))) := by
      change (1 / 2 : ℝ) * (Real.log _ / Real.log 2) - _ = _; ring
    rw [heq]; exact mul_nonneg (by positivity) (by linarith)
  have hlam_eq : lam_x = ⟪model.h m, model.a⟫_ℝ ^ 2 /
      ((1 + x * ‖model.h m‖ ^ 2) * (‖model.a‖ ^ 2 + x * misalignment (model.h m) model.a)) := by
    rw [show lam_x = rawRateSymScaledDeriv (model.h m) model.a x from rfl,
      rawRateSymScaledDeriv_def, ← symRate_denom_poly_eq]
  exact le_trans (hlam_eq ▸ hlam) (le_tangentZeroLam_of_tangentGap_nonneg hm (hpx ▸ hx) hgap_nn)

private theorem pKKT_le_of_sq_bound {L : ℕ} {h a : Vec L} (ha : a ≠ 0)
    (hmis : 0 < misalignment h a) {lam u : ℝ} (hu : 0 ≤ 2 * kktD h a * u + kktB h a)
    (hsq : (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam ≤ (2 * kktD h a * u + kktB h a) ^ 2) :
    pKKT h a lam ≤ u := by
  have hnc : ¬AreCollinear h a := (misalignment_pos_iff h ha).mp hmis
  have hd : 0 < kktD h a := (kktD_pos_iff h ha).mpr hnc
  rw [pKKT_not_collinear hnc, div_le_iff₀ (by linarith)]
  have hsqrt : √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam) ≤ 2 * kktD h a * u + kktB h a := by
    rw [← Real.sqrt_sq hu]; exact Real.sqrt_le_sqrt hsq
  linarith

private theorem inner_example1Model (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    ⟪(example1Model Pbar hPbar).h 0, (example1Model Pbar hPbar).a⟫_ℝ = 3 / 2 ∧
      ⟪(example1Model Pbar hPbar).h 1, (example1Model Pbar hPbar).a⟫_ℝ = 3 ∧
      ⟪(example1Model Pbar hPbar).h 2, (example1Model Pbar hPbar).a⟫_ℝ = 7 / 2 ∧
      ⟪(example1Model Pbar hPbar).h 3, (example1Model Pbar hPbar).a⟫_ℝ = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [inner_eq_sum, Fin.sum_univ_two]; norm_num [example1Model])

/-- Explicit upper bound on the Theorem 2 threshold $\bar{P}_o$ for Example 1
(`T_W_Com_v2.tex:648`, where $\bar{P}_o \approx 2.09$): $\bar{P}_o < 22 / 10 = 2.2$. -/
theorem PbarO_example1Model_lt (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    PbarO (example1Model Pbar hPbar) (goodSet_example1Model_nonempty Pbar hPbar) < 22 / 10 := by
  have ha := norm_a_sq_example1Model Pbar hPbar
  have hh := norm_h_sq_example1Model Pbar hPbar
  have hmis := misalignment_example1Model Pbar hPbar
  have hinn := inner_example1Model Pbar hPbar
  have hmem : ∀ m : Fin 4, m ∈ goodSet (example1Model Pbar hPbar) := fun m ↦ by
    rw [goodSet_example1Model]; exact Finset.mem_univ m
  have hlam0 : (7 / 40 : ℝ) ≤ tangentZeroLam (example1Model Pbar hPbar) 0 :=
    le_tangentZeroLam_of_witness (hmem 0) (x := 59 / 20) (by norm_num)
      (by rw [hh.1, ha, hmis.1]; norm_num) (by rw [hh.1, ha, hmis.1, hinn.1]; norm_num)
      (by rw [hh.1, ha, hmis.1, hinn.1]; norm_num)
  have hlam1 : (7 / 40 : ℝ) ≤ tangentZeroLam (example1Model Pbar hPbar) 1 :=
    le_tangentZeroLam_of_witness (hmem 1) (x := 1) (by norm_num)
      (by rw [hh.2.1, ha, hmis.2.1]; norm_num) (by rw [hh.2.1, ha, hmis.2.1, hinn.2.1]; norm_num)
      (by rw [hh.2.1, ha, hmis.2.1, hinn.2.1]; norm_num)
  have hlam2 : (7 / 40 : ℝ) ≤ tangentZeroLam (example1Model Pbar hPbar) 2 :=
    le_tangentZeroLam_of_witness (hmem 2) (x := 4 / 5) (by norm_num)
      (by rw [hh.2.2.1, ha, hmis.2.2.1]; norm_num)
      (by rw [hh.2.2.1, ha, hmis.2.2.1, hinn.2.2.1]; norm_num)
      (by rw [hh.2.2.1, ha, hmis.2.2.1, hinn.2.2.1]; norm_num)
  have hlam3 : (7 / 40 : ℝ) ≤ tangentZeroLam (example1Model Pbar hPbar) 3 :=
    le_tangentZeroLam_of_witness (hmem 3) (x := 1 / 2) (by norm_num)
      (by rw [hh.2.2.2, ha, hmis.2.2.2]; norm_num)
      (by rw [hh.2.2.2, ha, hmis.2.2.2, hinn.2.2.2]; norm_num)
      (by rw [hh.2.2.2, ha, hmis.2.2.2, hinn.2.2.2]; norm_num)
  have hlam_all : ∀ m ∈ goodSet (example1Model Pbar hPbar),
      (7 / 40 : ℝ) ≤ tangentZeroLam (example1Model Pbar hPbar) m := fun m _ ↦ by
    fin_cases m <;> [exact hlam0; exact hlam1; exact hlam2; exact hlam3]
  have hbound := (PbarO_le_of_forall_lam_le (example1Model Pbar hPbar)
    (goodSet_example1Model_nonempty Pbar hPbar) (by norm_num : (0 : ℝ) < 7 / 40) hlam_all).2
  rw [goodSet_example1Model, Fin.sum_univ_four] at hbound
  have hp0 : pKKT ((example1Model Pbar hPbar).h 0) (example1Model Pbar hPbar).a (7 / 40) ≤ 3 :=
    pKKT_le_of_sq_bound (example1Model Pbar hPbar).a_ne_zero (by rw [hmis.1]; norm_num)
      (by rw [kktD_def, kktB_def, hh.1, ha, hmis.1, hinn.1]; norm_num)
      (by rw [kktD_def, kktB_def, kktC_def, hh.1, ha, hmis.1, hinn.1]; norm_num)
  have hp1 : pKKT ((example1Model Pbar hPbar).h 1) (example1Model Pbar hPbar).a (7 / 40) ≤ 9 / 4 :=
    pKKT_le_of_sq_bound (example1Model Pbar hPbar).a_ne_zero (by rw [hmis.2.1]; norm_num)
      (by rw [kktD_def, kktB_def, hh.2.1, ha, hmis.2.1, hinn.2.1]; norm_num)
      (by rw [kktD_def, kktB_def, kktC_def, hh.2.1, ha, hmis.2.1, hinn.2.1]; norm_num)
  have hp2 : pKKT ((example1Model Pbar hPbar).h 2) (example1Model Pbar hPbar).a (7 / 40) ≤ 9 / 10 :=
    pKKT_le_of_sq_bound (example1Model Pbar hPbar).a_ne_zero (by rw [hmis.2.2.1]; norm_num)
      (by rw [kktD_def, kktB_def, hh.2.2.1, ha, hmis.2.2.1, hinn.2.2.1]; norm_num)
      (by rw [kktD_def, kktB_def, kktC_def, hh.2.2.1, ha, hmis.2.2.1, hinn.2.2.1]; norm_num)
  have hp3 : pKKT ((example1Model Pbar hPbar).h 3) (example1Model Pbar hPbar).a (7 / 40) ≤ 5 / 2 :=
    pKKT_le_of_sq_bound (example1Model Pbar hPbar).a_ne_zero (by rw [hmis.2.2.2]; norm_num)
      (by rw [kktD_def, kktB_def, hh.2.2.2, ha, hmis.2.2.2, hinn.2.2.2]; norm_num)
      (by rw [kktD_def, kktB_def, kktC_def, hh.2.2.2, ha, hmis.2.2.2, hinn.2.2.2]; norm_num)
  change PbarO (example1Model Pbar hPbar) (goodSet_example1Model_nonempty Pbar hPbar) ≤
    0.48 * pKKT ((example1Model Pbar hPbar).h 0) (example1Model Pbar hPbar).a (7 / 40) +
    0.12 * pKKT ((example1Model Pbar hPbar).h 1) (example1Model Pbar hPbar).a (7 / 40) +
    0.32 * pKKT ((example1Model Pbar hPbar).h 2) (example1Model Pbar hPbar).a (7 / 40) +
    0.08 * pKKT ((example1Model Pbar hPbar).h 3) (example1Model Pbar hPbar).a (7 / 40) at hbound
  linarith

/-- Instantiation of Theorem 2 (`\label{thm_opt_large_p}`, `T_W_Com_v2.tex:648-654`) on Example 1
with power budget $\bar{P} = 3 > 2.2 > \bar{P}_o$: the full good set $\mathcal{G} = \{1, 2, 3, 4\}$
is the unique optimal active set of $DP1^{(s)}$. -/
theorem example1Model_large_power_opt :
    IsOptimalActiveSetSym (example1Model 3 (by norm_num))
        (goodSet (example1Model 3 (by norm_num))) ∧
      ∀ Astar : Finset (Fin 4),
        IsOptimalActiveSetSym (example1Model 3 (by norm_num)) Astar →
          Astar = goodSet (example1Model 3 (by norm_num)) :=
  isOptimalActiveSetSym_goodSet_of_PbarO_lt (example1Model 3 (by norm_num))
    (goodSet_example1Model_nonempty 3 (by norm_num))
    (lt_trans (PbarO_example1Model_lt 3 (by norm_num)) (by norm_num [example1Model]))

/-- Instantiation of Algorithm A1 (`\label{algo_water_filling}`, `T_W_Com_v2.tex:650-654`) on
Example 1 with $\bar{P} = 3 > \bar{P}_o$: Algorithm A1 solves $DP1^{(s)}$ to global optimality in
a single water-filling pass on $\mathcal{G}$. -/
theorem example1Model_algoA1_opt :
    ∃! lam_g : ℝ, 0 < lam_g ∧
      kktTotalPower (example1Model 3 (by norm_num))
          (goodSet (example1Model 3 (by norm_num))) lam_g = 3 ∧
      wfPolicy1 (example1Model 3 (by norm_num)) lam_g =
        goodSetKKTPolicy (example1Model 3 (by norm_num)) lam_g ∧
      wfSupport2 (example1Model 3 (by norm_num))
          (wfPolicy1 (example1Model 3 (by norm_num)) lam_g) =
        goodSet (example1Model 3 (by norm_num)) ∧
      wfPolicy2 (example1Model 3 (by norm_num))
          (wfPolicy1 (example1Model 3 (by norm_num)) lam_g) lam_g =
        wfPolicy1 (example1Model 3 (by norm_num)) lam_g ∧
      IsOptimalDP1Sym (example1Model 3 (by norm_num))
        (wfPolicy1 (example1Model 3 (by norm_num)) lam_g) :=
  isOptimalDP1Sym_wfPolicy1_of_large_power (example1Model 3 (by norm_num))
    (goodSet_example1Model_nonempty 3 (by norm_num))
    (lt_trans (PbarO_example1Model_lt 3 (by norm_num)) (by norm_num [example1Model]))

/-- Non-vacuity witness on Example 1 with $\bar{P} = 3$: there exists a globally optimal symmetric
policy $P^*$ for $DP1^{(s)}$ with full good-set active set and strictly positive optimal average
computation rate. -/
theorem example1Model_nonvacuity :
    ∃ Pstar : SymmetricPolicy 4,
      IsOptimalDP1Sym (example1Model 3 (by norm_num)) Pstar ∧
        activeSetSym Pstar = goodSet (example1Model 3 (by norm_num)) ∧
        0 < dp1SymObj (example1Model 3 (by norm_num)) Pstar := by
  obtain ⟨lam_g, ⟨_, _, _, hOpt, hAct, _, _⟩, _⟩ :=
    thm_opt_large_p (example1Model 3 (by norm_num)) (goodSet_example1Model_nonempty 3 (by norm_num))
      (lt_trans (PbarO_example1Model_lt 3 (by norm_num)) (by norm_num [example1Model]))
  refine ⟨goodSetKKTPolicy (example1Model 3 (by norm_num)) lam_g, hOpt, hAct, ?_⟩
  refine dp1SymObj_pos_of_exists_gt_zeroRatePower hOpt ⟨0, ?_, ?_⟩
  · rw [(norm_h_sq_example1Model 3 (by norm_num)).1, (misalignment_example1Model 3 (by norm_num)).1]
    norm_num
  · rw [norm_a_sq_example1Model, (norm_h_sq_example1Model 3 (by norm_num)).1,
      (misalignment_example1Model 3 (by norm_num)).1]
    change (2 - 1 : ℝ) / (5 / 4 - 1 / 4) < 3 / 0.48
    norm_num

end Example1NumericalBenchmark

end Papers.arxiv_2411_09866
