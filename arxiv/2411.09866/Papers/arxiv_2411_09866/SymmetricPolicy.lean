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

public import Papers.arxiv_2411_09866.DiscreteActiveSet
public import Papers.arxiv_2411_09866.KKT
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric Power Allocation Policy: Active-Set Characterization and Large-Power Optimality

Formalizes the active-set theorems of Section III-A2 (Theorem 1 `\label{thm_noc1}` and Theorem 2
`\label{thm_opt_large_p}`, `T_W_Com_v2.tex:371-434`), together with the zero-rate counterexample
(`dp1SymObj = 0`) and unconditional symmetric Pareto-trimming repair (`trimPolicySym`), of Lanwei
Zhang, Jamie Evans, and Jingge Zhu, *Power Allocation for Compute-and-Forward over Fading Channels*
(`arXiv:2411.09866v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09866.rawRateSym_nonpos_of_mem_badSet`,
  `Papers.arxiv_2411_09866.compRateSym_eq_zero_of_mem_badSet`,
  `Papers.arxiv_2411_09866.mem_goodSet_of_rawRateSym_pos`,
  `Papers.arxiv_2411_09866.disjoint_activeSetSym_badSet_of_pos_rate`,
  `Papers.arxiv_2411_09866.activeSetSym_subset_goodSet_of_pos_rate`,
  `Papers.arxiv_2411_09866.thm_noc1`,
  `Papers.arxiv_2411_09866.thm_noc1_of_exists_gt_zeroRatePower`: Theorem 1 (`\label{thm_noc1}`,
  `T_W_Com_v2.tex:381-386`) showing $\mathcal{A}^* \cap \mathcal{B} = \emptyset$ and
  $\mathcal{A}^* \subseteq \mathcal{G}$ for any optimal symmetric policy with positive average rate.
- `Papers.arxiv_2411_09866.tangentGap`, `Papers.arxiv_2411_09866.hasDerivAt_tangentGap`,
  `Papers.arxiv_2411_09866.tangentGap_strictMonoOn`,
  `Papers.arxiv_2411_09866.exists_pos_tangentGap_eq_zero`,
  `Papers.arxiv_2411_09866.exists_nonneg_tangentGap_eq_zero`,
  `Papers.arxiv_2411_09866.tangentZeroLam`, `Papers.arxiv_2411_09866.lambdaO`,
  `Papers.arxiv_2411_09866.PbarO`: tangent-gap function $l_m(x) = R_m(x) - R_m'(x) x$, canonical
  per-state root multiplier $\lambda_m$, threshold multiplier
  $\lambda_o = \min_{m \in \mathcal{G}} \lambda_m$, and threshold average power
  $\bar{P}_o = \sum_{m \in \mathcal{G}} f_m P_m^{\mathrm{KKT}}(\lambda_o)$
  (`T_W_Com_v2.tex:391-394, 426`).
- `Papers.arxiv_2411_09866.goodSetKKTPolicy`,
  `Papers.arxiv_2411_09866.thm_opt_large_p_of_multiplier`,
  `Papers.arxiv_2411_09866.thm_opt_large_p`,
  `Papers.arxiv_2411_09866.isOptimalActiveSetSym_goodSet_of_PbarO_lt`: Theorem 2
  (`\label{thm_opt_large_p}`, `T_W_Com_v2.tex:390-431`) proving that whenever $\mathcal{G}$ is
  nonempty and $\bar{P} > \bar{P}_o$, there exists a unique water-filling multiplier
  $0 < \lambda_g < \lambda_o$ such that `goodSetKKTPolicy model lam_g` is the unique globally
  optimal policy for $DP1^{(s)}$ and every optimal active set equals $\mathcal{G}$.
- `Papers.arxiv_2411_09866.zeroRateCounterexampleModel`,
  `Papers.arxiv_2411_09866.zeroRateCounterexamplePolicy`,
  `Papers.arxiv_2411_09866.thm_noc1_zero_rate_counterexample`: 2-user, 2-state independent
  discrete fading model with $\bar{P} = 1 > 0$, nonempty $\mathcal{G}$, and strictly positive
  gains whose optimal $DP1^{(s)}$ policy has `dp1SymObj = 0`, activates state $1 \in \mathcal{B}$
  with negative unclipped rate, and fails $DP2^{(s)}$ optimality on $\mathcal{A}_{P^*}$.
- `Papers.arxiv_2411_09866.trimPolicySym`,
  `Papers.arxiv_2411_09866.isFeasibleDP1Sym_trimPolicySym`,
  `Papers.arxiv_2411_09866.dp1SymObj_trimPolicySym`,
  `Papers.arxiv_2411_09866.isOptimalDP1Sym_trimPolicySym`,
  `Papers.arxiv_2411_09866.rawRateSym_pos_of_mem_activeSetSym_trimPolicySym`,
  `Papers.arxiv_2411_09866.thm_noc1_trimPolicySym`,
  `Papers.arxiv_2411_09866.isOptimalDP2Sym_trimPolicySym`: symmetric Pareto trimming preserving
  $DP1^{(s)}$ optimality and yielding unconditional symmetric Lemma 1, Theorem 1, and symmetric
  Lemma 2 without requiring `0 < dp1SymObj model Pstar`.

## Source correspondence

- Definitions 4–5 `\label{def_good_set}`, `\label{def_bad_set}` and Theorem 1 `\label{thm_noc1}`
  (`T_W_Com_v2.tex:373-386`): `rawRateSym_nonpos_of_mem_badSet`, `mem_goodSet_of_rawRateSym_pos`,
  `disjoint_activeSetSym_badSet_of_pos_rate`, `activeSetSym_subset_goodSet_of_pos_rate`,
  `thm_noc1`, `thm_noc1_of_exists_gt_zeroRatePower`.
- Theorem 2 `\label{thm_opt_large_p}`, Equations (19)–(25) (`T_W_Com_v2.tex:390-431`):
  `tangentGap`, `hasDerivAt_tangentGap`, `tangentGap_strictMonoOn`,
  `exists_pos_tangentGap_eq_zero`, `exists_nonneg_tangentGap_eq_zero`, `tangentZeroLam`,
  `lambdaO`, `PbarO`, `goodSetKKTPolicy`, `thm_opt_large_p_of_multiplier`, `thm_opt_large_p`,
  `isOptimalActiveSetSym_goodSet_of_PbarO_lt`.
- Zero-rate boundary (`dp1SymObj = 0`) of Theorem 1 `\label{thm_noc1}`, symmetric Lemma 1
  `\label{lem_optimal_active_set}`, and symmetric Lemma 2 `\label{lem_simple_prob}`
  (`T_W_Com_v2.tex:235-291, 381-386`): `zeroRateCounterexampleModel`,
  `zeroRateCounterexamplePolicy`, `thm_noc1_zero_rate_counterexample`, `trimPolicySym`,
  `isOptimalDP1Sym_trimPolicySym`, `rawRateSym_pos_of_mem_activeSetSym_trimPolicySym`,
  `thm_noc1_trimPolicySym`, `isOptimalDP2Sym_trimPolicySym`.

## Formalization notes

In `arXiv:2411.09866v1`, when every feasible symmetric policy achieves zero clipped computation
rate (`dp1SymObj model Pstar = 0`), any feasible policy with unused power budget can place a
bad-set state $m \in \mathcal{B}$ with $R_m(P_m^*) < 0$ into $\mathcal{A}_{P^*}$ while remaining
globally optimal for $DP1^{(s)}$ (`thm_noc1_zero_rate_counterexample`), refuting unguarded
Theorem 1 and symmetric Lemmas 1–2. Either requiring `0 < dp1SymObj model Pstar` (`thm_noc1`) or
applying symmetric Pareto trimming (`trimPolicySym`) restores all three results unconditionally
(`rawRateSym_pos_of_mem_activeSetSym_trimPolicySym`, `thm_noc1_trimPolicySym`,
`isOptimalDP2Sym_trimPolicySym`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09866

open Real Set
open scoped InnerProductSpace BigOperators

section GoodBadSetsAndTheorem1

variable {L M : ℕ}

theorem mem_badSet_of_notMem_goodSet {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∉ goodSet model) :
    m ∈ badSet model := by
  rw [mem_badSet_iff, ← not_lt, ← mem_goodSet_iff]
  exact hm

/-- Every channel state $m$ in the good set $\mathcal{G}$ is nonzero ($\mathbf{h}_m \ne 0$). -/
theorem h_ne_zero_of_mem_goodSet {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) :
    model.h m ≠ 0 := by
  intro h0
  rw [mem_goodSet_iff, h0] at hm
  simp at hm

/-- Every channel state $m$ in the good set $\mathcal{G}$ has nonzero alignment with $\mathbf{a}$
($\mathbf{h}_m^T \mathbf{a} \ne 0$). -/
theorem inner_ne_zero_of_mem_goodSet {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) :
    ⟪model.h m, model.a⟫_ℝ ≠ 0 := by
  intro hinner
  rw [mem_goodSet_iff, misalignment_def, hinner] at hm
  have hh_sq : 0 ≤ ‖model.h m‖ ^ 2 := sq_nonneg _
  have ha_sq : 1 ≤ ‖model.a‖ ^ 2 := model.one_le_norm_a_sq
  nlinarith

/-- For any channel state $m$ in the bad set $\mathcal{B}$ and any non-negative power $P \ge 0$,
the symmetric unclipped computation rate is non-positive: $R_m(P) \le 0$
(`T_W_Com_v2.tex:385`). -/
theorem rawRateSym_nonpos_of_mem_badSet {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ badSet model) {P : ℝ} (hP : 0 ≤ P) :
    rawRateSym (model.h m) model.a P ≤ 0 := by
  rw [mem_badSet_iff] at hm
  have hnum_pos : 0 < 1 + P * ‖model.h m‖ ^ 2 := symRate_num_pos (model.h m) hP
  have hden_pos : 0 < ‖model.a‖ ^ 2 + P * misalignment (model.h m) model.a :=
    symRate_den_pos (model.h m) model.a_ne_zero hP
  have hnum_le_den :
      1 + P * ‖model.h m‖ ^ 2 ≤ ‖model.a‖ ^ 2 + P * misalignment (model.h m) model.a := by
    have ha := model.one_le_norm_a_sq
    nlinarith
  have hdiv_pos :
      0 < (1 + P * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 + P * misalignment (model.h m) model.a) :=
    div_pos hnum_pos hden_pos
  have hdiv_le_one :
      (1 + P * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 + P * misalignment (model.h m) model.a) ≤ 1 :=
    (div_le_one hden_pos).mpr hnum_le_den
  have hlog :
      Real.logb 2
        ((1 + P * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 + P * misalignment (model.h m) model.a)) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (le_of_lt hdiv_pos) hdiv_le_one
  change (1 / 2 : ℝ) * Real.logb 2
    ((1 + P * ‖model.h m‖ ^ 2) / (‖model.a‖ ^ 2 + P * misalignment (model.h m) model.a)) ≤ 0
  linarith

/-- For any channel state $m$ in the bad set $\mathcal{B}$ and any non-negative power $P \ge 0$,
the symmetric clipped computation rate vanishes: $R_m^+(P) = 0$ (`T_W_Com_v2.tex:385`). -/
theorem compRateSym_eq_zero_of_mem_badSet {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ badSet model) {P : ℝ} (hP : 0 ≤ P) :
    compRateSym (model.h m) model.a P = 0 := by
  rw [compRateSym_def, posPart_eq_zero_iff]
  exact rawRateSym_nonpos_of_mem_badSet hm hP

/-- If a channel state $m$ achieves a strictly positive symmetric rate $R_m(P) > 0$ at some
$P \ge 0$, then $m$ belongs to the good set $\mathcal{G}$ (`T_W_Com_v2.tex:385`). -/
theorem mem_goodSet_of_rawRateSym_pos {model : DiscreteFadingModel L M} {m : Fin M}
    {P : ℝ} (hP : 0 ≤ P) (hrate : 0 < rawRateSym (model.h m) model.a P) :
    m ∈ goodSet model := by
  by_contra hnot
  have hle := rawRateSym_nonpos_of_mem_badSet (mem_badSet_of_notMem_goodSet hnot) hP
  linarith

/-- Theorem 1 (`\label{thm_noc1}`, first claim, `T_W_Com_v2.tex:381-386`): if every active state
of a non-negative symmetric policy $P^*$ has positive unclipped rate $R_m(P_m^*) > 0$, then
$\mathcal{A}_{P^*} \cap \mathcal{B} = \emptyset$. -/
theorem disjoint_activeSetSym_badSet_of_pos_rate {model : DiscreteFadingModel L M}
    {Pstar : SymmetricPolicy M} (hnonneg : ∀ m, 0 ≤ Pstar m)
    (hpos : ∀ m ∈ activeSetSym Pstar, 0 < rawRateSym (model.h m) model.a (Pstar m)) :
    Disjoint (activeSetSym Pstar) (badSet model) := by
  rw [Finset.disjoint_left]
  intro m hm_act hm_bad
  have hrate_pos := hpos m hm_act
  have hrate_nonpos := rawRateSym_nonpos_of_mem_badSet hm_bad (hnonneg m)
  linarith

/-- Theorem 1 (`\label{thm_noc1}`, second claim, `T_W_Com_v2.tex:381-386`): if every active state
of a non-negative symmetric policy $P^*$ has positive unclipped rate $R_m(P_m^*) > 0$, then
$\mathcal{A}_{P^*} \subseteq \mathcal{G}$. -/
theorem activeSetSym_subset_goodSet_of_pos_rate {model : DiscreteFadingModel L M}
    {Pstar : SymmetricPolicy M} (hnonneg : ∀ m, 0 ≤ Pstar m)
    (hpos : ∀ m ∈ activeSetSym Pstar, 0 < rawRateSym (model.h m) model.a (Pstar m)) :
    activeSetSym Pstar ⊆ goodSet model := by
  intro m hm_act
  exact mem_goodSet_of_rawRateSym_pos (hnonneg m) (hpos m hm_act)

/-- Theorem 1 (`\label{thm_noc1}`, `T_W_Com_v2.tex:381-386`): for any optimal symmetric policy
$P^*$ of $DP1^{(s)}$ with positive optimal computation rate, its active set
$\mathcal{A}^* = \mathcal{A}_{P^*}$ satisfies $\mathcal{A}^* \cap \mathcal{B} = \emptyset$ and
$\mathcal{A}^* \subseteq \mathcal{G}$. -/
theorem thm_noc1 {model : DiscreteFadingModel L M} {Pstar : SymmetricPolicy M}
    (hOpt : IsOptimalDP1Sym model Pstar) (hPos : 0 < dp1SymObj model Pstar) :
    Disjoint (activeSetSym Pstar) (badSet model) ∧ activeSetSym Pstar ⊆ goodSet model := by
  have hrate : ∀ m ∈ activeSetSym Pstar, 0 < rawRateSym (model.h m) model.a (Pstar m) :=
    fun _ hm ↦ rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym hOpt hPos hm
  exact ⟨disjoint_activeSetSym_badSet_of_pos_rate hOpt.1.nonneg hrate,
    activeSetSym_subset_goodSet_of_pos_rate hOpt.1.nonneg hrate⟩

/-- Unconditional Theorem 1 (`\label{thm_noc1}`, `T_W_Com_v2.tex:381-386`): whenever at least one
good-set state $m \in \mathcal{G}$ has $\bar{P} / f_m > P_m^{(0)}$, any optimal symmetric policy
$P^*$ of $DP1^{(s)}$ automatically achieves strictly positive average rate and satisfies
$\mathcal{A}_{P^*} \cap \mathcal{B} = \emptyset$ and $\mathcal{A}_{P^*} \subseteq \mathcal{G}$. -/
theorem thm_noc1_of_exists_gt_zeroRatePower {model : DiscreteFadingModel L M}
    {Pstar : SymmetricPolicy M} (hOpt : IsOptimalDP1Sym model Pstar)
    (hex : ∃ m : Fin M, misalignment (model.h m) model.a < ‖model.h m‖ ^ 2 ∧
      (‖model.a‖ ^ 2 - 1) / (‖model.h m‖ ^ 2 - misalignment (model.h m) model.a) <
        model.Pbar / model.f m) :
    Disjoint (activeSetSym Pstar) (badSet model) ∧ activeSetSym Pstar ⊆ goodSet model :=
  thm_noc1 hOpt (dp1SymObj_pos_of_exists_gt_zeroRatePower hOpt hex)

end GoodBadSetsAndTheorem1

section LargePowerAndTheorem2

variable {L M : ℕ}

/-- Tangent-gap function $l_m(x) = R_m(x) - R_m'(x) x$ introduced in the proof of Theorem 2
(`T_W_Com_v2.tex:426`), measuring the intercept at $0$ of the tangent line to $R_m$ at $x$. -/
noncomputable def tangentGap (h a : Vec L) (x : ℝ) : ℝ :=
  rawRateSym h a x - rawRateSymDeriv h a x * x

theorem tangentGap_def (h a : Vec L) (x : ℝ) :
    tangentGap h a x = rawRateSym h a x - rawRateSymDeriv h a x * x := rfl

@[simp]
theorem tangentGap_zero (h a : Vec L) :
    tangentGap h a 0 = rawRateSym h a 0 := by
  simp [tangentGap]

/-- For $\mathbf{a} \ne 0$ and $x \ge 0$, the derivative of $l_m(x) = R_m(x) - R_m'(x) x$ is
$l_m'(x) = -R_m''(x) x$ (`T_W_Com_v2.tex:426`). -/
theorem hasDerivAt_tangentGap (h : Vec L) {a : Vec L} (ha : a ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (tangentGap h a) (-rawRateSymSecondDeriv h a x * x) x := by
  have h1 := hasDerivAt_rawRateSym h ha hx
  have h2 :
      HasDerivAt (fun t ↦ rawRateSymDeriv h a t * t)
        (rawRateSymSecondDeriv h a x * x + rawRateSymDeriv h a x * 1) x :=
    (hasDerivAt_rawRateSymDeriv h ha hx).mul (hasDerivAt_id x)
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- When $\mathbf{a} \ne 0$ and $\mathbf{h}^T \mathbf{a} \ne 0$, the tangent-gap function
$l_m(x) = R_m(x) - R_m'(x) x$ is strictly increasing on $[0, \infty)$ (`T_W_Com_v2.tex:426`). -/
theorem tangentGap_strictMonoOn {h a : Vec L} (ha : a ≠ 0) (hinner : ⟪h, a⟫_ℝ ≠ 0) :
    StrictMonoOn (tangentGap h a) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hcont : ContinuousOn (tangentGap h a) (Icc x y) := fun t ht ↦
    (hasDerivAt_tangentGap h ha (le_trans hx ht.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (tangentGap h a) (Ioo x y) := fun t ht ↦ by
    have ht_nonneg : 0 ≤ t := le_trans hx (le_of_lt ht.1)
    exact (hasDerivAt_tangentGap h ha ht_nonneg).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (tangentGap h a) hxy hcont hdiff
  have hc_nonneg : 0 ≤ c := le_trans hx (le_of_lt hc.1)
  have hc_pos : 0 < c := lt_of_le_of_lt hx hc.1
  rw [(hasDerivAt_tangentGap h ha hc_nonneg).deriv] at hslope
  have hsec_neg : rawRateSymSecondDeriv h a c < 0 :=
    rawRateSymSecondDeriv_neg ha hc_nonneg hinner
  have hderiv_pos : 0 < -rawRateSymSecondDeriv h a c * c :=
    mul_pos (neg_pos.mpr hsec_neg) hc_pos
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have hmul : tangentGap h a y - tangentGap h a x = (-rawRateSymSecondDeriv h a c * c) * (y - x) :=
    (eq_div_iff (ne_of_gt hyx_pos)).mp hslope |>.symm
  have hdiff_pos : 0 < tangentGap h a y - tangentGap h a x := by
    rw [hmul]
    exact mul_pos hderiv_pos hyx_pos
  linarith

/-- For any good-set state $m \in \mathcal{G}$ and multipliers $0 < \lambda_1 < \lambda_2$ with
$P_m^{\mathrm{KKT}}(\lambda_2) \ge 0$, the composition $\lambda \mapsto
l_m(P_m^{\mathrm{KKT}}(\lambda))$ is strictly decreasing (`T_W_Com_v2.tex:426-428`). -/
theorem tangentGap_pKKT_lt_of_lt {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlt : lam1 < lam2)
    (hP2 : 0 ≤ pKKT (model.h m) model.a lam2) :
    tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam2) <
      tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam1) := by
  have hinner := inner_ne_zero_of_mem_goodSet hm
  have hp_lt := pKKT_strictAnti model.a_ne_zero hinner hlam1 hlt
  have hP1 : 0 ≤ pKKT (model.h m) model.a lam1 := le_trans hP2 (le_of_lt hp_lt)
  exact tangentGap_strictMonoOn model.a_ne_zero hinner hP2 hP1 hp_lt

/-- Existence of the positive root $x_m > 0$ of $l_m(x_m) = 0$ and the corresponding KKT multiplier
$\lambda_m > 0$ satisfying $P_m^{\mathrm{KKT}}(\lambda_m) = x_m$ and
$l_m(P_m^{\mathrm{KKT}}(\lambda_m)) = 0$ for each $m \in \mathcal{G}$ when
$\|\mathbf{a}\|^2 > 1$ (`T_W_Com_v2.tex:392, 426`). -/
theorem exists_pos_tangentGap_eq_zero {model : DiscreteFadingModel L M}
    (ha_gt : 1 < ‖model.a‖ ^ 2) {m : Fin M} (hm : m ∈ goodSet model) :
    ∃ lam_m > 0,
      0 < pKKT (model.h m) model.a lam_m ∧
      tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam_m) = 0 ∧
      ∀ lam > 0, lam < lam_m →
        0 < tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam) := by
  set h := model.h m
  set a := model.a
  have ha_ne : a ≠ 0 := model.a_ne_zero
  have hh_ne : h ≠ 0 := h_ne_zero_of_mem_goodSet hm
  have hinner : ⟪h, a⟫_ℝ ≠ 0 := inner_ne_zero_of_mem_goodSet hm
  have hmis_lt : misalignment h a < ‖h‖ ^ 2 := (mem_goodSet_iff model m).mp hm
  have ha_pos : 0 < ‖a‖ ^ 2 := model.norm_a_sq_pos
  have hh_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh_ne)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap0_neg : tangentGap h a 0 < 0 := by
    rw [tangentGap_zero, rawRateSym_zero]
    have hinv_pos : 0 < (‖a‖ ^ 2)⁻¹ := inv_pos.mpr ha_pos
    have hinv_lt_one : (‖a‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha_gt
    have hlog_neg : Real.logb 2 ((‖a‖ ^ 2)⁻¹) < 0 :=
      Real.logb_neg (by norm_num) hinv_pos hinv_lt_one
    linarith
  have hgap_rew :
      ∀ x : ℝ,
        tangentGap h a x =
          (1 / (2 * Real.log 2)) *
            (Real.log ((1 + x * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x * misalignment h a)) -
              ⟪h, a⟫_ℝ ^ 2 * x /
                ((1 + x * ‖h‖ ^ 2) * (‖a‖ ^ 2 + x * misalignment h a))) := by
    intro x
    rw [tangentGap_def, rawRateSymDeriv_def, ← symRate_denom_poly_eq]
    change (1 / 2 : ℝ) *
        (Real.log ((1 + x * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x * misalignment h a)) / Real.log 2) -
      1 / (2 * Real.log 2) *
        (⟪h, a⟫_ℝ ^ 2 / ((1 + x * ‖h‖ ^ 2) * (‖a‖ ^ 2 + x * misalignment h a))) * x = _
    ring
  have hex_hi : ∃ x_hi > 0, 0 < tangentGap h a x_hi := by
    by_cases hcol : AreCollinear h a
    · have hmis0 : misalignment h a = 0 := (misalignment_eq_zero_iff h ha_ne).mpr hcol
      set x_hi := Real.exp 1 * ‖a‖ ^ 2 / ‖h‖ ^ 2
      have hx_hi_pos : 0 < x_hi := div_pos (mul_pos (Real.exp_pos 1) ha_pos) hh_pos
      refine ⟨x_hi, hx_hi_pos, ?_⟩
      rw [hgap_rew x_hi, hmis0]
      have hxH : x_hi * ‖h‖ ^ 2 = Real.exp 1 * ‖a‖ ^ 2 :=
        div_mul_cancel₀ _ (ne_of_gt hh_pos)
      have hratio_gt :
          Real.exp 1 < (1 + x_hi * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x_hi * 0) := by
        rw [mul_zero, add_zero, hxH, add_div]
        have h1 : 0 < 1 / ‖a‖ ^ 2 := div_pos one_pos ha_pos
        have h2 : Real.exp 1 * ‖a‖ ^ 2 / ‖a‖ ^ 2 = Real.exp 1 :=
          mul_div_cancel_right₀ _ (ne_of_gt ha_pos)
        linarith
      have hlog_gt :
          1 < Real.log ((1 + x_hi * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x_hi * 0)) := by
        have hlt := Real.log_lt_log (Real.exp_pos 1) hratio_gt
        rwa [Real.log_exp] at hlt
      have hsecond_le :
          ⟪h, a⟫_ℝ ^ 2 * x_hi / ((1 + x_hi * ‖h‖ ^ 2) * (‖a‖ ^ 2 + x_hi * 0)) ≤ 1 := by
        rw [mul_zero, add_zero]
        have hden_pos : 0 < (1 + x_hi * ‖h‖ ^ 2) * ‖a‖ ^ 2 := by positivity
        rw [div_le_one hden_pos]
        have hcs : ⟪h, a⟫_ℝ ^ 2 ≤ ‖h‖ ^ 2 * ‖a‖ ^ 2 := by
          have hmis := misalignment_nonneg h a
          rw [misalignment_def] at hmis
          linarith
        nlinarith
      have hFactor : 0 < 1 / (2 * Real.log 2) := by positivity
      exact mul_pos hFactor (by linarith)
    · have hmis_pos : 0 < misalignment h a := (misalignment_pos_iff h ha_ne).mpr hcol
      set H := ‖h‖ ^ 2
      set ε := misalignment h a
      set c := Real.log ((H + ε) / (2 * ε))
      have hratio_c : 1 < (H + ε) / (2 * ε) := by
        rw [one_lt_div (by linarith)]
        linarith
      have hc_pos : 0 < c := Real.log_pos hratio_c
      set x_hi := max ((H + ε) * ‖a‖ ^ 2 / (ε * (H - ε))) (⟪h, a⟫_ℝ ^ 2 / (H * ε * c) + 1)
      have hx1 : (H + ε) * ‖a‖ ^ 2 / (ε * (H - ε)) ≤ x_hi := le_max_left _ _
      have hx2 : ⟪h, a⟫_ℝ ^ 2 / (H * ε * c) + 1 ≤ x_hi := le_max_right _ _
      have hx_hi_pos : 0 < x_hi := by
        have : 0 ≤ ⟪h, a⟫_ℝ ^ 2 / (H * ε * c) := by positivity
        linarith
      refine ⟨x_hi, hx_hi_pos, ?_⟩
      rw [hgap_rew x_hi]
      have hden2_pos : 0 < ‖a‖ ^ 2 + x_hi * ε := by positivity
      have hden1_pos : 0 < 1 + x_hi * H := by positivity
      have hHε_pos : 0 < H - ε := sub_pos.mpr hmis_lt
      have hx_mul : (H + ε) * ‖a‖ ^ 2 ≤ x_hi * (ε * (H - ε)) :=
        (div_le_iff₀ (mul_pos hmis_pos hHε_pos)).mp hx1
      have hfrac_ge :
          (H + ε) / (2 * ε) ≤ (1 + x_hi * H) / (‖a‖ ^ 2 + x_hi * ε) := by
        rw [div_le_div_iff₀ (by linarith) hden2_pos]
        have hexp :
            (1 + x_hi * H) * (2 * ε) - (H + ε) * (‖a‖ ^ 2 + x_hi * ε) =
              x_hi * (ε * (H - ε)) - (H + ε) * ‖a‖ ^ 2 + 2 * ε := by
          ring
        linarith
      have hlog_ge :
          c ≤ Real.log ((1 + x_hi * H) / (‖a‖ ^ 2 + x_hi * ε)) :=
        Real.log_le_log (by positivity) hfrac_ge
      have hsecond_lt :
          ⟪h, a⟫_ℝ ^ 2 * x_hi / ((1 + x_hi * H) * (‖a‖ ^ 2 + x_hi * ε)) < c := by
        rw [div_lt_iff₀ (mul_pos hden1_pos hden2_pos)]
        have hx_gt : ⟪h, a⟫_ℝ ^ 2 / (H * ε * c) < x_hi := by linarith
        have hmul_gt : ⟪h, a⟫_ℝ ^ 2 < x_hi * (H * ε * c) :=
          (div_lt_iff₀ (by positivity)).mp hx_gt
        have hden_expand :
            x_hi ^ 2 * (H * ε) < (1 + x_hi * H) * (‖a‖ ^ 2 + x_hi * ε) := by
          nlinarith
        nlinarith
      have hFactor : 0 < 1 / (2 * Real.log 2) := by positivity
      exact mul_pos hFactor (by linarith)
  obtain ⟨x_hi, hx_hi_pos, hgap_hi_pos⟩ := hex_hi
  have hcont : ContinuousOn (tangentGap h a) (Icc 0 x_hi) := fun t ht ↦
    (hasDerivAt_tangentGap h ha_ne ht.1).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (tangentGap h a 0) (tangentGap h a x_hi) :=
    ⟨le_of_lt hgap0_neg, le_of_lt hgap_hi_pos⟩
  obtain ⟨x_m, hx_m_mem, hx_m_eq⟩ :=
    intermediate_value_Icc (le_of_lt hx_hi_pos) hcont h0_mem
  have hx_m_pos : 0 < x_m := by
    refine lt_of_le_of_ne hx_m_mem.1 ?_
    rintro rfl
    linarith
  set lam_m := rawRateSymScaledDeriv h a x_m
  have hden_pos : 0 < kktD h a * x_m ^ 2 + kktB h a * x_m + ‖a‖ ^ 2 :=
    symRate_denom_poly_pos h ha_ne (le_of_lt hx_m_pos)
  have hlam_m_pos : 0 < lam_m := div_pos (sq_pos_of_ne_zero hinner) hden_pos
  have hp_eq : pKKT h a lam_m = x_m :=
    pKKT_rawRateSymScaledDeriv ha_ne hinner (le_of_lt hx_m_pos)
  refine ⟨lam_m, hlam_m_pos, ?_, ?_, ?_⟩
  · rw [hp_eq]
    exact hx_m_pos
  · rw [hp_eq, hx_m_eq]
  · intro lam hlam_pos hlam_lt
    have hlt :=
      tangentGap_pKKT_lt_of_lt hm hlam_pos hlam_lt (by rw [hp_eq]; exact le_of_lt hx_m_pos)
    rwa [hp_eq, hx_m_eq] at hlt

/-- Existence of the non-negative tangent-gap root $x_m \ge 0$ and corresponding KKT multiplier
$\lambda_m > 0$ for any discrete fading model (covering both $\|\mathbf{a}\|^2 > 1$, where
$x_m > 0$, and $\|\mathbf{a}\|^2 = 1$, where $x_m = 0$ and
$\lambda_m = (\mathbf{h}_m^T \mathbf{a})^2 > 0$) (`T_W_Com_v2.tex:391-394, 426`). -/
theorem exists_nonneg_tangentGap_eq_zero {model : DiscreteFadingModel L M}
    {m : Fin M} (hm : m ∈ goodSet model) :
    ∃ lam_m > 0,
      0 ≤ pKKT (model.h m) model.a lam_m ∧
      tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam_m) = 0 ∧
      ∀ lam > 0, lam < lam_m →
        0 < tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam) := by
  rcases eq_or_lt_of_le model.one_le_norm_a_sq with ha_eq | ha_gt
  · set h := model.h m
    set a := model.a
    have hinner : ⟪h, a⟫_ℝ ≠ 0 := inner_ne_zero_of_mem_goodSet hm
    set lam_m := rawRateSymScaledDeriv h a 0
    have hden_pos : 0 < kktD h a * (0 : ℝ) ^ 2 + kktB h a * 0 + ‖a‖ ^ 2 :=
      symRate_denom_poly_pos h model.a_ne_zero le_rfl
    have hlam_m_pos : 0 < lam_m := div_pos (sq_pos_of_ne_zero hinner) hden_pos
    have hp_eq : pKKT h a lam_m = 0 :=
      pKKT_rawRateSymScaledDeriv model.a_ne_zero hinner le_rfl
    have hgap0 : tangentGap h a 0 = 0 := by
      rw [tangentGap_zero, rawRateSym_zero, ← ha_eq]
      simp
    refine ⟨lam_m, hlam_m_pos, by rw [hp_eq], by rw [hp_eq, hgap0], ?_⟩
    intro lam hlam_pos hlam_lt
    have hlt := tangentGap_pKKT_lt_of_lt hm hlam_pos hlam_lt (by rw [hp_eq])
    rwa [hp_eq, hgap0] at hlt
  · obtain ⟨lam_m, hlam_pos, hp_pos, hgap, hlt⟩ := exists_pos_tangentGap_eq_zero ha_gt hm
    exact ⟨lam_m, hlam_pos, le_of_lt hp_pos, hgap, hlt⟩

/-- Canonical per-state tangent-gap root multiplier $\lambda_m > 0$ satisfying
$P_m^{\mathrm{KKT}}(\lambda_m) \ge 0$ and $l_m(P_m^{\mathrm{KKT}}(\lambda_m)) = 0$ for
$m \in \mathcal{G}$, and $0$ for $m \notin \mathcal{G}$ (`T_W_Com_v2.tex:392, 426`). -/
noncomputable def tangentZeroLam (model : DiscreteFadingModel L M) (m : Fin M) : ℝ := by
  classical
  exact if hm : m ∈ goodSet model then (exists_nonneg_tangentGap_eq_zero hm).choose else 0

theorem tangentZeroLam_of_notMem {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∉ goodSet model) :
    tangentZeroLam model m = 0 := by
  classical
  simp [tangentZeroLam, hm]

theorem tangentZeroLam_pos {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) :
    0 < tangentZeroLam model m := by
  classical
  simp only [tangentZeroLam, hm, ↓reduceDIte]
  exact (exists_nonneg_tangentGap_eq_zero hm).choose_spec.1

theorem pKKT_tangentZeroLam_nonneg {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) :
    0 ≤ pKKT (model.h m) model.a (tangentZeroLam model m) := by
  classical
  simp only [tangentZeroLam, hm, ↓reduceDIte]
  exact (exists_nonneg_tangentGap_eq_zero hm).choose_spec.2.1

theorem tangentGap_pKKT_tangentZeroLam {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) :
    tangentGap (model.h m) model.a (pKKT (model.h m) model.a (tangentZeroLam model m)) = 0 := by
  classical
  simp only [tangentZeroLam, hm, ↓reduceDIte]
  exact (exists_nonneg_tangentGap_eq_zero hm).choose_spec.2.2.1

theorem tangentGap_pKKT_pos_of_lt_tangentZeroLam {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) {lam : ℝ} (hlam : 0 < lam) (hlt : lam < tangentZeroLam model m) :
    0 < tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam) := by
  classical
  simp only [tangentZeroLam, hm, ↓reduceDIte] at hlt
  exact (exists_nonneg_tangentGap_eq_zero hm).choose_spec.2.2.2 lam hlam hlt

/-- Uniqueness of the per-state tangent-gap root multiplier $\lambda_m$: for $m \in \mathcal{G}$,
any $\lambda > 0$ with $P_m^{\mathrm{KKT}}(\lambda) \ge 0$ and
$l_m(P_m^{\mathrm{KKT}}(\lambda)) = 0$ equals `tangentZeroLam model m`
(`T_W_Com_v2.tex:426`). -/
theorem tangentZeroLam_unique {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) {lam : ℝ} (hlam : 0 < lam)
    (hP : 0 ≤ pKKT (model.h m) model.a lam)
    (hgap : tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam) = 0) :
    lam = tangentZeroLam model m := by
  rcases lt_trichotomy lam (tangentZeroLam model m) with hlt | heq | hgt
  · have hpos := tangentGap_pKKT_pos_of_lt_tangentZeroLam hm hlam hlt
    linarith
  · exact heq
  · have hlt := tangentGap_pKKT_lt_of_lt hm (tangentZeroLam_pos hm) hgt hP
    rw [tangentGap_pKKT_tangentZeroLam hm, hgap] at hlt
    linarith

theorem le_tangentZeroLam_of_tangentGap_nonneg {model : DiscreteFadingModel L M} {m : Fin M}
    (hm : m ∈ goodSet model) {lam : ℝ} (hP : 0 ≤ pKKT (model.h m) model.a lam)
    (hgap : 0 ≤ tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam)) :
    lam ≤ tangentZeroLam model m := by
  by_contra hnot
  have hlt := tangentGap_pKKT_lt_of_lt hm (tangentZeroLam_pos hm) (lt_of_not_ge hnot) hP
  rw [tangentGap_pKKT_tangentZeroLam hm] at hlt
  linarith

theorem pKKT_tangentZeroLam_pos {model : DiscreteFadingModel L M} (ha_gt : 1 < ‖model.a‖ ^ 2)
    {m : Fin M} (hm : m ∈ goodSet model) :
    0 < pKKT (model.h m) model.a (tangentZeroLam model m) := by
  obtain ⟨lam_m, hlam_pos, hp_pos, hgap, _⟩ := exists_pos_tangentGap_eq_zero ha_gt hm
  have heq := tangentZeroLam_unique hm hlam_pos (le_of_lt hp_pos) hgap
  rwa [← heq]

/-- Threshold multiplier $\lambda_o = \min_{m \in \mathcal{G}} \lambda_m$ of Theorem 2
(`T_W_Com_v2.tex:391-392`). -/
noncomputable def lambdaO (model : DiscreteFadingModel L M)
    (hG : (goodSet model).Nonempty) : ℝ :=
  have := Classical.decEq ℝ
  ((goodSet model).image (tangentZeroLam model)).min' (hG.image _)

theorem lambdaO_pos (model : DiscreteFadingModel L M) (hG : (goodSet model).Nonempty) :
    0 < lambdaO model hG := by
  classical
  unfold lambdaO
  rcases Finset.mem_image.mp (Finset.min'_mem _ (hG.image (tangentZeroLam model))) with
    ⟨m, hm, h_eq⟩
  rw [← h_eq]
  exact tangentZeroLam_pos hm

theorem lambdaO_le_tangentZeroLam (model : DiscreteFadingModel L M)
    (hG : (goodSet model).Nonempty) {m : Fin M} (hm : m ∈ goodSet model) :
    lambdaO model hG ≤ tangentZeroLam model m := by
  classical
  unfold lambdaO
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)

theorem pKKT_lambdaO_nonneg (model : DiscreteFadingModel L M) (hG : (goodSet model).Nonempty)
    {m : Fin M} (hm : m ∈ goodSet model) :
    0 ≤ pKKT (model.h m) model.a (lambdaO model hG) :=
  le_trans (pKKT_tangentZeroLam_nonneg hm)
    (pKKT_antitone model.a_ne_zero (lambdaO_pos model hG)
      (lambdaO_le_tangentZeroLam model hG hm))

theorem tangentGap_pKKT_lambdaO_nonneg (model : DiscreteFadingModel L M)
    (hG : (goodSet model).Nonempty) {m : Fin M} (hm : m ∈ goodSet model) :
    0 ≤ tangentGap (model.h m) model.a (pKKT (model.h m) model.a (lambdaO model hG)) := by
  rcases eq_or_lt_of_le (lambdaO_le_tangentZeroLam model hG hm) with heq | hlt
  · rw [heq, tangentGap_pKKT_tangentZeroLam hm]
  · exact le_of_lt (tangentGap_pKKT_pos_of_lt_tangentZeroLam hm (lambdaO_pos model hG) hlt)

/-- Large-power threshold $\bar{P}_o = \sum_{m \in \mathcal{G}} f_m P_m^{\mathrm{KKT}}(\lambda_o)$
of Theorem 2 (`T_W_Com_v2.tex:391-394`). -/
noncomputable def PbarO (model : DiscreteFadingModel L M) (hG : (goodSet model).Nonempty) : ℝ :=
  ∑ m ∈ goodSet model, model.f m * pKKT (model.h m) model.a (lambdaO model hG)

theorem PbarO_def (model : DiscreteFadingModel L M) (hG : (goodSet model).Nonempty) :
    PbarO model hG =
      ∑ m ∈ goodSet model, model.f m * pKKT (model.h m) model.a (lambdaO model hG) := rfl

theorem PbarO_nonneg (model : DiscreteFadingModel L M) (hG : (goodSet model).Nonempty) :
    0 ≤ PbarO model hG :=
  Finset.sum_nonneg fun m hm ↦ mul_nonneg (model.f_nonneg m) (pKKT_lambdaO_nonneg model hG hm)

theorem PbarO_pos (model : DiscreteFadingModel L M) (hG : (goodSet model).Nonempty)
    (ha_gt : 1 < ‖model.a‖ ^ 2) :
    0 < PbarO model hG := by
  obtain ⟨m0, hm0⟩ := hG
  have hp_pos : 0 < pKKT (model.h m0) model.a (lambdaO model ⟨m0, hm0⟩) :=
    lt_of_lt_of_le (pKKT_tangentZeroLam_pos ha_gt hm0)
      (pKKT_antitone model.a_ne_zero (lambdaO_pos model ⟨m0, hm0⟩)
        (lambdaO_le_tangentZeroLam model ⟨m0, hm0⟩ hm0))
  have hterm : 0 < model.f m0 * pKKT (model.h m0) model.a (lambdaO model ⟨m0, hm0⟩) :=
    mul_pos (model.f_pos m0) hp_pos
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (fun m hm ↦ mul_nonneg (model.f_nonneg m) (pKKT_lambdaO_nonneg model ⟨m0, hm0⟩ hm)) hm0)

/-- Lower bound on $\lambda_o$ and corresponding explicit upper bound on $\bar{P}_o$: if
$0 < \lambda_{\mathrm{lo}} \le \lambda_m$ for all $m \in \mathcal{G}$, then
$\lambda_{\mathrm{lo}} \le \lambda_o$ and
$\bar{P}_o \le \sum_{m \in \mathcal{G}} f_m P_m^{\mathrm{KKT}}(\lambda_{\mathrm{lo}})$. -/
theorem PbarO_le_of_forall_lam_le (model : DiscreteFadingModel L M)
    (hG : (goodSet model).Nonempty) {lam_lo : ℝ} (hlam_lo : 0 < lam_lo)
    (hle : ∀ m ∈ goodSet model, lam_lo ≤ tangentZeroLam model m) :
    lam_lo ≤ lambdaO model hG ∧
      PbarO model hG ≤ ∑ m ∈ goodSet model, model.f m * pKKT (model.h m) model.a lam_lo := by
  classical
  have hle_lo : lam_lo ≤ lambdaO model hG := by
    unfold lambdaO
    rw [Finset.le_min'_iff]
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    exact hle m hm
  refine ⟨hle_lo, ?_⟩
  rw [PbarO_def]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (pKKT_antitone model.a_ne_zero hlam_lo hle_lo) (model.f_nonneg m)

/-- The good-set KKT policy $P_m = P_m^{\mathrm{KKT}}(\lambda_g)$ on $m \in \mathcal{G}$ and
$P_m = 0$ on $m \notin \mathcal{G}$ constructed in the proof of Theorem 2
(`T_W_Com_v2.tex:399`). -/
noncomputable def goodSetKKTPolicy (model : DiscreteFadingModel L M) (lam_g : ℝ) :
    SymmetricPolicy M := by
  classical
  exact fun m ↦ if m ∈ goodSet model then pKKT (model.h m) model.a lam_g else 0

theorem goodSetKKTPolicy_of_mem {model : DiscreteFadingModel L M} (lam_g : ℝ) {m : Fin M}
    (hm : m ∈ goodSet model) :
    goodSetKKTPolicy model lam_g m = pKKT (model.h m) model.a lam_g := by
  classical
  simp [goodSetKKTPolicy, hm]

theorem goodSetKKTPolicy_of_notMem {model : DiscreteFadingModel L M} (lam_g : ℝ) {m : Fin M}
    (hm : m ∉ goodSet model) :
    goodSetKKTPolicy model lam_g m = 0 := by
  classical
  simp [goodSetKKTPolicy, hm]

/-- Explicit-multiplier form of Theorem 2 (`\label{thm_opt_large_p}`, Equations (19)–(25),
`T_W_Com_v2.tex:390-431`): given multipliers $0 < \lambda_g < \lambda_o$ such that
$P_m^{\mathrm{KKT}}(\lambda_o) \ge 0$, $l_m(P_m^{\mathrm{KKT}}(\lambda_o)) \ge 0$ for all
$m \in \mathcal{G}$, and $\sum_{m \in \mathcal{G}} f_m P_m^{\mathrm{KKT}}(\lambda_g) = \bar{P}$,
`goodSetKKTPolicy model lam_g` is the unique globally optimal policy for $DP1^{(s)}$ and has
active set $\mathcal{G}$. -/
theorem thm_opt_large_p_of_multiplier (model : DiscreteFadingModel L M)
    {lam_o lam_g : ℝ} (hlam_g_pos : 0 < lam_g) (hlam_lt : lam_g < lam_o)
    (hP_lam_o : ∀ m ∈ goodSet model, 0 ≤ pKKT (model.h m) model.a lam_o)
    (hgap_lam_o :
      ∀ m ∈ goodSet model,
        0 ≤ tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam_o))
    (hsum_g :
      (∑ m ∈ goodSet model, model.f m * pKKT (model.h m) model.a lam_g) = model.Pbar) :
    IsOptimalDP1Sym model (goodSetKKTPolicy model lam_g) ∧
      activeSetSym (goodSetKKTPolicy model lam_g) = goodSet model ∧
      IsOptimalActiveSetSym model (goodSet model) ∧
      ∀ Pstar : SymmetricPolicy M,
        IsOptimalDP1Sym model Pstar →
          activeSetSym Pstar = goodSet model ∧ Pstar = goodSetKKTPolicy model lam_g := by
  set Pg := goodSetKKTPolicy model lam_g
  have hPg_pos : ∀ m ∈ goodSet model, 0 < pKKT (model.h m) model.a lam_g := by
    intro m hm
    have hlt :=
      pKKT_strictAnti model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm) hlam_g_pos hlam_lt
    exact lt_of_le_of_lt (hP_lam_o m hm) hlt
  have hgap_g_pos :
      ∀ m ∈ goodSet model,
        0 < tangentGap (model.h m) model.a (pKKT (model.h m) model.a lam_g) := by
    intro m hm
    have hlt := tangentGap_pKKT_lt_of_lt hm hlam_g_pos hlam_lt (hP_lam_o m hm)
    exact lt_of_le_of_lt (hgap_lam_o m hm) hlt
  have hderiv_g :
      ∀ m ∈ goodSet model,
        rawRateSymDeriv (model.h m) model.a (pKKT (model.h m) model.a lam_g) =
          lam_g / (2 * Real.log 2) := by
    intro m hm
    exact rawRateSymDeriv_pKKT model.a_ne_zero (h_ne_zero_of_mem_goodSet hm) hlam_g_pos
      (le_of_lt (hPg_pos m hm))
  have hlog_pos : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hslope_pos : 0 < lam_g / (2 * Real.log 2) := div_pos hlam_g_pos hlog_pos
  have hrate_g_pos :
      ∀ m ∈ goodSet model,
        0 < rawRateSym (model.h m) model.a (pKKT (model.h m) model.a lam_g) := by
    intro m hm
    have hgap := hgap_g_pos m hm
    rw [tangentGap_def, hderiv_g m hm] at hgap
    have hprod_pos : 0 < (lam_g / (2 * Real.log 2)) * pKKT (model.h m) model.a lam_g :=
      mul_pos hslope_pos (hPg_pos m hm)
    linarith
  have hPg_nonneg : ∀ m : Fin M, 0 ≤ Pg m := by
    intro m
    dsimp [Pg]
    by_cases hm : m ∈ goodSet model
    · rw [goodSetKKTPolicy_of_mem lam_g hm]
      exact le_of_lt (hPg_pos m hm)
    · rw [goodSetKKTPolicy_of_notMem lam_g hm]
  have hPg_sum : (∑ m : Fin M, model.f m * Pg m) = model.Pbar := by
    rw [← Finset.sum_subset (Finset.subset_univ (goodSet model))]
    · rw [← hsum_g]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      dsimp [Pg]
      rw [goodSetKKTPolicy_of_mem lam_g hm]
    · intro m _ hm
      dsimp [Pg]
      rw [goodSetKKTPolicy_of_notMem lam_g hm, mul_zero]
  have hPg_feas : IsFeasibleDP1Sym model Pg :=
    { nonneg := hPg_nonneg
      avg_power_le := le_of_eq hPg_sum }
  have hPg_act : activeSetSym Pg = goodSet model := by
    ext m
    rw [mem_activeSetSym_iff]
    dsimp [Pg]
    by_cases hm : m ∈ goodSet model
    · rw [goodSetKKTPolicy_of_mem lam_g hm]
      exact ⟨fun _ ↦ hm, fun _ ↦ hPg_pos m hm⟩
    · rw [goodSetKKTPolicy_of_notMem lam_g hm]
      simp [hm]
  have hpointwise_le :
      ∀ m : Fin M, ∀ y : ℝ, 0 ≤ y →
        compRateSym (model.h m) model.a y - compRateSym (model.h m) model.a (Pg m) ≤
          (lam_g / (2 * Real.log 2)) * (y - Pg m) := by
    intro m y hy
    by_cases hm : m ∈ goodSet model
    · have hPg_m : Pg m = pKKT (model.h m) model.a lam_g := goodSetKKTPolicy_of_mem lam_g hm
      rw [hPg_m]
      have hcomp_Pg :
          compRateSym (model.h m) model.a (pKKT (model.h m) model.a lam_g) =
            rawRateSym (model.h m) model.a (pKKT (model.h m) model.a lam_g) :=
        posPart_eq_self_iff.mpr (le_of_lt (hrate_g_pos m hm))
      rw [hcomp_Pg, compRateSym_def, posPart_def, sub_le_iff_le_add, max_le_iff]
      constructor
      · have hgap := hgap_g_pos m hm
        rw [tangentGap_def, hderiv_g m hm] at hgap
        have hy_prod : 0 ≤ (lam_g / (2 * Real.log 2)) * y :=
          mul_nonneg (le_of_lt hslope_pos) hy
        linarith
      · have hconc :=
          rawRateSym_sub_le_deriv_mul (model.h m) model.a_ne_zero
            (le_of_lt (hPg_pos m hm)) hy
        rw [hderiv_g m hm] at hconc
        linarith
    · have hPg_m : Pg m = 0 := goodSetKKTPolicy_of_notMem lam_g hm
      have hbad : m ∈ badSet model := mem_badSet_of_notMem_goodSet hm
      rw [hPg_m, compRateSym_eq_zero_of_mem_badSet hbad hy,
        compRateSym_eq_zero_of_mem_badSet hbad le_rfl, sub_zero, sub_zero]
      exact mul_nonneg (le_of_lt hslope_pos) hy
  have hpointwise_lt :
      ∀ m : Fin M, ∀ y : ℝ, 0 ≤ y → y ≠ Pg m →
        compRateSym (model.h m) model.a y - compRateSym (model.h m) model.a (Pg m) <
          (lam_g / (2 * Real.log 2)) * (y - Pg m) := by
    intro m y hy hne
    by_cases hm : m ∈ goodSet model
    · have hPg_m : Pg m = pKKT (model.h m) model.a lam_g := goodSetKKTPolicy_of_mem lam_g hm
      rw [hPg_m] at hne ⊢
      have hcomp_Pg :
          compRateSym (model.h m) model.a (pKKT (model.h m) model.a lam_g) =
            rawRateSym (model.h m) model.a (pKKT (model.h m) model.a lam_g) :=
        posPart_eq_self_iff.mpr (le_of_lt (hrate_g_pos m hm))
      rw [hcomp_Pg, compRateSym_def, posPart_def, sub_lt_iff_lt_add, max_lt_iff]
      constructor
      · have hgap := hgap_g_pos m hm
        rw [tangentGap_def, hderiv_g m hm] at hgap
        have hy_prod : 0 ≤ (lam_g / (2 * Real.log 2)) * y :=
          mul_nonneg (le_of_lt hslope_pos) hy
        linarith
      · have hconc :=
          rawRateSym_sub_lt_deriv_mul model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm)
            (le_of_lt (hPg_pos m hm)) hy (Ne.symm hne)
        rw [hderiv_g m hm] at hconc
        linarith
    · have hPg_m : Pg m = 0 := goodSetKKTPolicy_of_notMem lam_g hm
      rw [hPg_m] at hne ⊢
      have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
      have hbad : m ∈ badSet model := mem_badSet_of_notMem_goodSet hm
      rw [compRateSym_eq_zero_of_mem_badSet hbad hy,
        compRateSym_eq_zero_of_mem_badSet hbad le_rfl, sub_zero, sub_zero]
      exact mul_pos hslope_pos hy_pos
  have hPg_opt : IsOptimalDP1Sym model Pg := by
    refine ⟨hPg_feas, fun P hP ↦ ?_⟩
    have hterm :
        ∀ m ∈ (Finset.univ : Finset (Fin M)),
          model.f m * compRateSym (model.h m) model.a (P m) -
            model.f m * compRateSym (model.h m) model.a (Pg m) ≤
          (lam_g / (2 * Real.log 2)) * (model.f m * P m - model.f m * Pg m) := by
      intro m _
      have hle := hpointwise_le m (P m) (hP.nonneg m)
      have hmul := mul_le_mul_of_nonneg_left hle (model.f_nonneg m)
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hPg_sum] at hsum_le
    have hpow_le : (∑ m : Fin M, model.f m * P m) - model.Pbar ≤ 0 :=
      sub_nonpos.mpr hP.avg_power_le
    have hrhs_nonpos :
        (lam_g / (2 * Real.log 2)) * ((∑ m : Fin M, model.f m * P m) - model.Pbar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hslope_pos) hpow_le
    change (∑ m : Fin M, model.f m * compRateSym (model.h m) model.a (P m)) ≤
      ∑ m : Fin M, model.f m * compRateSym (model.h m) model.a (Pg m)
    linarith
  refine ⟨hPg_opt, hPg_act, ⟨Pg, hPg_opt, hPg_act⟩, fun Pstar hOpt ↦ ?_⟩
  have hPstar_eq : Pstar = Pg := by
    by_contra hne
    have hex_m : ∃ k : Fin M, Pstar k ≠ Pg k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨k, hk_ne⟩ := hex_m
    have hsum_lt :
        (∑ m : Fin M,
          (model.f m * compRateSym (model.h m) model.a (Pstar m) -
            model.f m * compRateSym (model.h m) model.a (Pg m))) <
        ∑ m : Fin M,
          (lam_g / (2 * Real.log 2)) * (model.f m * Pstar m - model.f m * Pg m) := by
      refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ k, ?_⟩
      · intro m _
        have hle := hpointwise_le m (Pstar m) (hOpt.1.nonneg m)
        have hmul := mul_le_mul_of_nonneg_left hle (model.f_nonneg m)
        linarith
      · have hlt := hpointwise_lt k (Pstar k) (hOpt.1.nonneg k) hk_ne
        have hmul := mul_lt_mul_of_pos_left hlt (model.f_pos k)
        linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hPg_sum] at hsum_lt
    have hpow_le : (∑ m : Fin M, model.f m * Pstar m) - model.Pbar ≤ 0 :=
      sub_nonpos.mpr hOpt.1.avg_power_le
    have hrhs_nonpos :
        (lam_g / (2 * Real.log 2)) * ((∑ m : Fin M, model.f m * Pstar m) - model.Pbar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hslope_pos) hpow_le
    have hobj_lt : dp1SymObj model Pstar < dp1SymObj model Pg := by
      change (∑ m : Fin M, model.f m * compRateSym (model.h m) model.a (Pstar m)) <
        ∑ m : Fin M, model.f m * compRateSym (model.h m) model.a (Pg m)
      linarith
    have hobj_ge := hOpt.2 Pg hPg_feas
    linarith
  exact ⟨hPstar_eq.symm ▸ hPg_act, hPstar_eq⟩

/-- Theorem 2 (`\label{thm_opt_large_p}`, Equations (19)–(25), `T_W_Com_v2.tex:390-431`):
whenever the good set $\mathcal{G}$ is nonempty and the power constraint satisfies
$\bar{P} > \bar{P}_o = \sum_{m \in \mathcal{G}} f_m P_m^{\mathrm{KKT}}(\lambda_o)$ with
$\lambda_o = \min_{m \in \mathcal{G}} \lambda_m$, there exists a unique water-filling multiplier
$0 < \lambda_g < \lambda_o$ such that
$\sum_{m \in \mathcal{G}} f_m P_m^{\mathrm{KKT}}(\lambda_g) = \bar{P}$, the policy
`goodSetKKTPolicy model lam_g` is globally optimal for $DP1^{(s)}$ with active set $\mathcal{G}$,
$\mathcal{G}$ is an optimal active set of $DP1^{(s)}$, and every optimal solution $P^*$ of
$DP1^{(s)}$ has active set $\mathcal{A}_{P^*} = \mathcal{G}$ and equals
`goodSetKKTPolicy model lam_g`. -/
theorem thm_opt_large_p (model : DiscreteFadingModel L M)
    (hG : (goodSet model).Nonempty) (hPbar : PbarO model hG < model.Pbar) :
    ∃! lam_g : ℝ, 0 < lam_g ∧ lam_g < lambdaO model hG ∧
      (∑ m ∈ goodSet model, model.f m * pKKT (model.h m) model.a lam_g) = model.Pbar ∧
      IsOptimalDP1Sym model (goodSetKKTPolicy model lam_g) ∧
      activeSetSym (goodSetKKTPolicy model lam_g) = goodSet model ∧
      IsOptimalActiveSetSym model (goodSet model) ∧
      ∀ Pstar : SymmetricPolicy M,
        IsOptimalDP1Sym model Pstar →
          activeSetSym Pstar = goodSet model ∧ Pstar = goodSetKKTPolicy model lam_g := by
  have hPbar_pos : 0 < model.Pbar := lt_of_le_of_lt (PbarO_nonneg model hG) hPbar
  have hS : ∀ m ∈ goodSet model, model.h m ≠ 0 := fun _ hm ↦ h_ne_zero_of_mem_goodSet hm
  have hAlign : ∃ m ∈ goodSet model, ⟪model.h m, model.a⟫_ℝ ≠ 0 := by
    obtain ⟨m0, hm0⟩ := hG
    exact ⟨m0, hm0, inner_ne_zero_of_mem_goodSet hm0⟩
  obtain ⟨lam_g, ⟨hlam_g_pos, hsum_posPart⟩, huniq⟩ :=
    existsUnique_kkt_multiplier model (goodSet model) hS hAlign hPbar_pos
  have hlam_lt : lam_g < lambdaO model hG := by
    by_contra hnot
    push Not at hnot
    have hsum_le :
        (∑ m ∈ goodSet model, model.f m * posPart (pKKT (model.h m) model.a lam_g)) ≤
          PbarO model hG := by
      rw [PbarO_def]
      refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (model.f_nonneg m)
      have hle_p := pKKT_antitone (h := model.h m) model.a_ne_zero (lambdaO_pos model hG) hnot
      have hle_pos := posPart_mono hle_p
      rwa [posPart_eq_self_iff.mpr (pKKT_lambdaO_nonneg model hG hm)] at hle_pos
    linarith
  have hPg_pos : ∀ m ∈ goodSet model, 0 < pKKT (model.h m) model.a lam_g := fun m hm ↦
    lt_of_le_of_lt (pKKT_lambdaO_nonneg model hG hm)
      (pKKT_strictAnti model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm) hlam_g_pos hlam_lt)
  have hsum_g :
      (∑ m ∈ goodSet model, model.f m * pKKT (model.h m) model.a lam_g) = model.Pbar := by
    rw [← hsum_posPart]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [posPart_eq_self_iff.mpr (le_of_lt (hPg_pos m hm))]
  obtain ⟨hOpt, hAct, hOptAct, hUniqOpt⟩ :=
    thm_opt_large_p_of_multiplier model hlam_g_pos hlam_lt
      (fun _ hm ↦ pKKT_lambdaO_nonneg model hG hm)
      (fun _ hm ↦ tangentGap_pKKT_lambdaO_nonneg model hG hm) hsum_g
  refine ⟨lam_g, ⟨hlam_g_pos, hlam_lt, hsum_g, hOpt, hAct, hOptAct, hUniqOpt⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_lt, hsum', -⟩
  have hsum'_posPart :
      (∑ m ∈ goodSet model, model.f m * posPart (pKKT (model.h m) model.a lam')) = model.Pbar := by
    rw [← hsum']
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hp'_pos : 0 < pKKT (model.h m) model.a lam' :=
      lt_of_le_of_lt (pKKT_lambdaO_nonneg model hG hm)
        (pKKT_strictAnti model.a_ne_zero (inner_ne_zero_of_mem_goodSet hm) hlam'_pos hlam'_lt)
    rw [posPart_eq_self_iff.mpr (le_of_lt hp'_pos)]
  exact huniq lam' ⟨hlam'_pos, hsum'_posPart⟩

/-- Direct active-set statement of Theorem 2 (`\label{thm_opt_large_p}`, `T_W_Com_v2.tex:390-394`):
when $\mathcal{G}$ is nonempty and $\bar{P} > \bar{P}_o$, $\mathcal{G}$ is the unique optimal
active set of $DP1^{(s)}$. -/
theorem isOptimalActiveSetSym_goodSet_of_PbarO_lt (model : DiscreteFadingModel L M)
    (hG : (goodSet model).Nonempty) (hPbar : PbarO model hG < model.Pbar) :
    IsOptimalActiveSetSym model (goodSet model) ∧
      ∀ Astar : Finset (Fin M), IsOptimalActiveSetSym model Astar → Astar = goodSet model := by
  obtain ⟨_, ⟨_, _, _, _, _, hOptAct, hUniqOpt⟩, _⟩ := thm_opt_large_p model hG hPbar
  refine ⟨hOptAct, fun Astar ⟨Pstar, hOpt, hAct⟩ ↦ ?_⟩
  rw [← hAct]
  exact (hUniqOpt Pstar hOpt).1

end LargePowerAndTheorem2

section ZeroRateCounterexampleAndTrimming

/-- Concrete 2-user, 2-state independent discrete fading channel model refuting unguarded
Theorem 1 and symmetric Lemmas 1–2 in the zero-rate regime (`dp1SymObj = 0`): user 1 has
deterministic gain $\{1\}$ with probability $1$, user 2 has gains $\{1, 1/4\}$ with uniform
probabilities $\{1/2, 1/2\}$, $\mathbf{a} = (1, 2)^T$ ($\|\mathbf{a}\|^2 = 5 \ge 1$), and
$\bar{P} = 1$. State $0$ belongs to the good set $\mathcal{G}$ (with $P_0^{(0)} = 4 > 2 =
\bar{P} / f_0$), while state $1$ belongs to the bad set $\mathcal{B}$. -/
noncomputable def zeroRateCounterexampleModel : DiscreteFadingModel 2 2 where
  h
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1]
    | ⟨1, _⟩ => WithLp.toLp 2 ![1, 1 / 4]
  f := ![(1 / 2 : ℝ), 1 / 2]
  a := WithLp.toLp 2 ![1, 2]
  Pbar := 1
  f_pos m := by fin_cases m <;> norm_num
  sum_f := by rw [Fin.sum_univ_two]; norm_num
  one_le_norm_a_sq := by rw [norm_sq_eq_sum, Fin.sum_univ_two]; norm_num
  Pbar_nonneg := by norm_num

/-- Positive-power symmetric policy $P^* = (1/2, 1/2)$ on `zeroRateCounterexampleModel` that is
globally optimal for $DP1^{(s)}$ (with objective value $0$) while placing state $1 \in \mathcal{B}$
in its active set $\mathcal{A}_{P^*} = \{0, 1\}$. -/
noncomputable def zeroRateCounterexamplePolicy : SymmetricPolicy 2 := ![(1 / 2 : ℝ), 1 / 2]

private theorem zeroRate_norm_a_sq : ‖zeroRateCounterexampleModel.a‖ ^ 2 = 5 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two]
  change (1 : ℝ) ^ 2 + 2 ^ 2 = 5
  norm_num

private theorem zeroRate_h0_sq : ‖zeroRateCounterexampleModel.h 0‖ ^ 2 = 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two]
  change (1 : ℝ) ^ 2 + 1 ^ 2 = 2
  norm_num

private theorem zeroRate_h1_sq : ‖zeroRateCounterexampleModel.h 1‖ ^ 2 = 17 / 16 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two]
  change (1 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 = 17 / 16
  norm_num

private theorem zeroRate_inner0 :
    ⟪zeroRateCounterexampleModel.h 0, zeroRateCounterexampleModel.a⟫_ℝ = 3 := by
  rw [inner_eq_sum, Fin.sum_univ_two]
  change (1 : ℝ) * 1 + 1 * 2 = 3
  norm_num

private theorem zeroRate_inner1 :
    ⟪zeroRateCounterexampleModel.h 1, zeroRateCounterexampleModel.a⟫_ℝ = 3 / 2 := by
  rw [inner_eq_sum, Fin.sum_univ_two]
  change (1 : ℝ) * 1 + (1 / 4 : ℝ) * 2 = 3 / 2
  norm_num

private theorem zeroRate_mis0 :
    misalignment (zeroRateCounterexampleModel.h 0) zeroRateCounterexampleModel.a = 1 := by
  rw [misalignment_def, zeroRate_h0_sq, zeroRate_norm_a_sq, zeroRate_inner0]
  norm_num

private theorem zeroRate_mis1 :
    misalignment (zeroRateCounterexampleModel.h 1) zeroRateCounterexampleModel.a = 49 / 16 := by
  rw [misalignment_def, zeroRate_h1_sq, zeroRate_norm_a_sq, zeroRate_inner1]
  norm_num

private theorem zeroRate_mem_good0 :
    (0 : Fin 2) ∈ goodSet zeroRateCounterexampleModel := by
  rw [mem_goodSet_iff, zeroRate_mis0, zeroRate_h0_sq]
  norm_num

private theorem zeroRate_mem_bad1 :
    (1 : Fin 2) ∈ badSet zeroRateCounterexampleModel := by
  rw [mem_badSet_iff, zeroRate_mis1, zeroRate_h1_sq]
  norm_num

private theorem rawRateSym_eq {L : ℕ} (h a : Vec L) (P : ℝ) :
    rawRateSym h a P =
      (1 / 2 : ℝ) * Real.logb 2 ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)) := rfl

private theorem zeroRate_rawRateSym0_neg {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    rawRateSym (zeroRateCounterexampleModel.h 0) zeroRateCounterexampleModel.a x < 0 := by
  rw [rawRateSym_eq, zeroRate_h0_sq, zeroRate_norm_a_sq, zeroRate_mis0]
  have hnum : 0 < 1 + x * 2 := by linarith
  have hden : 0 < 5 + x * 1 := by linarith
  have hdiv_pos : 0 < (1 + x * 2) / (5 + x * 1) := div_pos hnum hden
  have hdiv_lt : (1 + x * 2) / (5 + x * 1) < 1 := (div_lt_one hden).mpr (by linarith)
  have hlog : Real.logb 2 ((1 + x * 2) / (5 + x * 1)) < 0 :=
    Real.logb_neg (by norm_num) hdiv_pos hdiv_lt
  linarith

private theorem zeroRate_dp1SymObj_eq_zero {P : SymmetricPolicy 2}
    (hP : IsFeasibleDP1Sym zeroRateCounterexampleModel P) :
    dp1SymObj zeroRateCounterexampleModel P = 0 := by
  have hP0_nn : 0 ≤ P 0 := hP.nonneg 0
  have hP1_nn : 0 ≤ P 1 := hP.nonneg 1
  have havg := hP.avg_power_le
  rw [Fin.sum_univ_two] at havg
  have hf0 : zeroRateCounterexampleModel.f 0 = 1 / 2 := rfl
  have hf1 : zeroRateCounterexampleModel.f 1 = 1 / 2 := rfl
  have hPbar : zeroRateCounterexampleModel.Pbar = 1 := rfl
  rw [hf0, hf1, hPbar] at havg
  have hP0_le : P 0 ≤ 2 := by linarith
  have hcomp0 :
      compRateSym (zeroRateCounterexampleModel.h 0) zeroRateCounterexampleModel.a (P 0) = 0 := by
    rw [compRateSym_def, posPart_eq_zero_iff]
    exact le_of_lt (zeroRate_rawRateSym0_neg hP0_nn hP0_le)
  have hcomp1 :
      compRateSym (zeroRateCounterexampleModel.h 1) zeroRateCounterexampleModel.a (P 1) = 0 :=
    compRateSym_eq_zero_of_mem_badSet zeroRate_mem_bad1 hP1_nn
  rw [dp1SymObj_def, Fin.sum_univ_two, hcomp0, hcomp1, mul_zero, mul_zero, add_zero]

private theorem isFeasibleDP1Sym_zeroRateCounterexamplePolicy :
    IsFeasibleDP1Sym zeroRateCounterexampleModel zeroRateCounterexamplePolicy where
  nonneg m := by fin_cases m <;> norm_num [zeroRateCounterexamplePolicy]
  avg_power_le := by
    rw [Fin.sum_univ_two]
    change (1 / 2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * (1 / 2) ≤ 1
    norm_num

/-- Concrete counterexample refuting unguarded Theorem 1, unguarded
symmetric Lemma 1, and unguarded symmetric Lemma 2 in the zero-rate regime (`dp1SymObj = 0`): on
`zeroRateCounterexampleModel` (with $\bar{P} = 1 > 0$, nonempty $\mathcal{G}$, and strictly
positive channel gains), `zeroRateCounterexamplePolicy` is globally optimal for $DP1^{(s)}$ with
`dp1SymObj = 0`, activates bad-set state $1 \in \mathcal{B}$ with negative unclipped rate
$R_1(P_1^*) < 0$, violates $\mathcal{A}_{P^*} \cap \mathcal{B} = \emptyset$ and
$\mathcal{A}_{P^*} \subseteq \mathcal{G}$, and fails $DP2^{(s)}$ optimality on
$\mathcal{S} = \mathcal{A}_{P^*}$. -/
theorem thm_noc1_zero_rate_counterexample :
    0 < zeroRateCounterexampleModel.Pbar ∧
    (goodSet zeroRateCounterexampleModel).Nonempty ∧
    IsOptimalDP1Sym zeroRateCounterexampleModel zeroRateCounterexamplePolicy ∧
    dp1SymObj zeroRateCounterexampleModel zeroRateCounterexamplePolicy = 0 ∧
    ((1 : Fin 2) ∈ activeSetSym zeroRateCounterexamplePolicy ∧
      (1 : Fin 2) ∈ badSet zeroRateCounterexampleModel ∧
      rawRateSym (zeroRateCounterexampleModel.h 1) zeroRateCounterexampleModel.a
        (zeroRateCounterexamplePolicy 1) < 0) ∧
    ¬ Disjoint (activeSetSym zeroRateCounterexamplePolicy)
        (badSet zeroRateCounterexampleModel) ∧
    ¬ activeSetSym zeroRateCounterexamplePolicy ⊆ goodSet zeroRateCounterexampleModel ∧
    ¬ IsOptimalDP2Sym zeroRateCounterexampleModel
        (activeSetSym zeroRateCounterexamplePolicy) zeroRateCounterexamplePolicy := by
  have hPbar_pos : 0 < zeroRateCounterexampleModel.Pbar := by
    change (0 : ℝ) < 1
    norm_num
  have hG_ne : (goodSet zeroRateCounterexampleModel).Nonempty := ⟨0, zeroRate_mem_good0⟩
  have hObj_zero :
      dp1SymObj zeroRateCounterexampleModel zeroRateCounterexamplePolicy = 0 :=
    zeroRate_dp1SymObj_eq_zero isFeasibleDP1Sym_zeroRateCounterexamplePolicy
  have hOpt : IsOptimalDP1Sym zeroRateCounterexampleModel zeroRateCounterexamplePolicy := by
    refine ⟨isFeasibleDP1Sym_zeroRateCounterexamplePolicy, fun P hP ↦ ?_⟩
    rw [hObj_zero, zeroRate_dp1SymObj_eq_zero hP]
  have h1_act : (1 : Fin 2) ∈ activeSetSym zeroRateCounterexamplePolicy := by
    rw [mem_activeSetSym_iff]
    change (0 : ℝ) < 1 / 2
    norm_num
  have hrate1_neg :
      rawRateSym (zeroRateCounterexampleModel.h 1) zeroRateCounterexampleModel.a
        (zeroRateCounterexamplePolicy 1) < 0 := by
    rw [rawRateSym_eq, zeroRate_h1_sq, zeroRate_norm_a_sq, zeroRate_mis1]
    have hP1 : zeroRateCounterexamplePolicy 1 = 1 / 2 := rfl
    rw [hP1]
    have hdiv :
        (1 + (1 / 2 : ℝ) * (17 / 16)) / (5 + (1 / 2 : ℝ) * (49 / 16)) = 49 / 209 := by
      norm_num
    rw [hdiv]
    have hlog : Real.logb 2 (49 / 209 : ℝ) < 0 :=
      Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hnot_disj :
      ¬ Disjoint (activeSetSym zeroRateCounterexamplePolicy)
        (badSet zeroRateCounterexampleModel) := by
    rw [Finset.not_disjoint_iff]
    exact ⟨1, h1_act, zeroRate_mem_bad1⟩
  have hnot_sub :
      ¬ activeSetSym zeroRateCounterexamplePolicy ⊆ goodSet zeroRateCounterexampleModel := by
    intro hsub
    exact Finset.disjoint_left.mp (disjoint_goodSet_badSet zeroRateCounterexampleModel)
      (hsub h1_act) zeroRate_mem_bad1
  have hnot_dp2 :
      ¬ IsOptimalDP2Sym zeroRateCounterexampleModel
        (activeSetSym zeroRateCounterexamplePolicy) zeroRateCounterexamplePolicy := by
    intro hOpt2
    have hAct_eq : activeSetSym zeroRateCounterexamplePolicy = Finset.univ := by
      ext m
      simp only [Finset.mem_univ, iff_true, mem_activeSetSym_iff]
      fin_cases m <;> norm_num [zeroRateCounterexamplePolicy]
    let P' : SymmetricPolicy 2 := ![(2 : ℝ), 0]
    have hFeas' :
        IsFeasibleDP2Sym zeroRateCounterexampleModel
          (activeSetSym zeroRateCounterexamplePolicy) P' := by
      refine ⟨fun m _ ↦ by fin_cases m <;> norm_num [P'], ?_⟩
      rw [hAct_eq, Fin.sum_univ_two]
      change (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * 0 ≤ 1
      norm_num
    have hobj_star :
        dp2SymObj zeroRateCounterexampleModel (activeSetSym zeroRateCounterexamplePolicy)
          zeroRateCounterexamplePolicy = (1 / 4 : ℝ) * Real.logb 2 (196 / 2299) := by
      rw [hAct_eq, dp2SymObj_def, Fin.sum_univ_two]
      have hf0 : zeroRateCounterexampleModel.f 0 = 1 / 2 := rfl
      have hf1 : zeroRateCounterexampleModel.f 1 = 1 / 2 := rfl
      have hP0 : zeroRateCounterexamplePolicy 0 = 1 / 2 := rfl
      have hP1 : zeroRateCounterexamplePolicy 1 = 1 / 2 := rfl
      have hr0 :
          rawRateSym (zeroRateCounterexampleModel.h 0) zeroRateCounterexampleModel.a (1 / 2) =
            (1 / 2 : ℝ) * Real.logb 2 (4 / 11) := by
        rw [rawRateSym_eq, zeroRate_h0_sq, zeroRate_norm_a_sq, zeroRate_mis0]
        norm_num
      have hr1 :
          rawRateSym (zeroRateCounterexampleModel.h 1) zeroRateCounterexampleModel.a (1 / 2) =
            (1 / 2 : ℝ) * Real.logb 2 (49 / 209) := by
        rw [rawRateSym_eq, zeroRate_h1_sq, zeroRate_norm_a_sq, zeroRate_mis1]
        norm_num
      rw [hf0, hf1, hP0, hP1, hr0, hr1]
      have hmul := Real.logb_mul (b := 2) (x := (4 / 11 : ℝ)) (y := (49 / 209 : ℝ))
        (by norm_num) (by norm_num)
      have hprod : (4 / 11 : ℝ) * (49 / 209) = 196 / 2299 := by norm_num
      rw [hprod] at hmul
      linarith
    have hobj' :
        dp2SymObj zeroRateCounterexampleModel (activeSetSym zeroRateCounterexamplePolicy) P' =
          (1 / 4 : ℝ) * Real.logb 2 (1 / 7) := by
      rw [hAct_eq, dp2SymObj_def, Fin.sum_univ_two]
      have hf0 : zeroRateCounterexampleModel.f 0 = 1 / 2 := rfl
      have hf1 : zeroRateCounterexampleModel.f 1 = 1 / 2 := rfl
      have hP0' : P' 0 = 2 := rfl
      have hP1' : P' 1 = 0 := rfl
      have hr0 :
          rawRateSym (zeroRateCounterexampleModel.h 0) zeroRateCounterexampleModel.a 2 =
            (1 / 2 : ℝ) * Real.logb 2 (5 / 7) := by
        rw [rawRateSym_eq, zeroRate_h0_sq, zeroRate_norm_a_sq, zeroRate_mis0]
        norm_num
      have hr1 :
          rawRateSym (zeroRateCounterexampleModel.h 1) zeroRateCounterexampleModel.a 0 =
            (1 / 2 : ℝ) * Real.logb 2 (1 / 5) := by
        rw [rawRateSym_eq, zeroRate_h1_sq, zeroRate_norm_a_sq, zeroRate_mis1]
        norm_num
      rw [hf0, hf1, hP0', hP1', hr0, hr1]
      have hmul := Real.logb_mul (b := 2) (x := (5 / 7 : ℝ)) (y := (1 / 5 : ℝ))
        (by norm_num) (by norm_num)
      have hprod : (5 / 7 : ℝ) * (1 / 5) = 1 / 7 := by norm_num
      rw [hprod] at hmul
      linarith
    have hlog_lt : Real.logb 2 (196 / 2299 : ℝ) < Real.logb 2 (1 / 7 : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    have hle := hOpt2.2 P' hFeas'
    rw [hobj_star, hobj'] at hle
    linarith
  exact ⟨hPbar_pos, hG_ne, hOpt, hObj_zero, ⟨h1_act, zeroRate_mem_bad1, hrate1_neg⟩,
    hnot_disj, hnot_sub, hnot_dp2⟩

variable {L M : ℕ}

/-- Symmetric Pareto-trimmed policy (`T_W_Com_v2.tex:233-239, 274-281`): retains $P_m$ on
states with strictly positive unclipped rate $R_m(P_m) > 0$ and sets power to $0$ on states with
$R_m(P_m) \le 0$. -/
noncomputable def trimPolicySym (model : DiscreteFadingModel L M) (P : SymmetricPolicy M) :
    SymmetricPolicy M := by
  classical
  exact fun m ↦ if 0 < rawRateSym (model.h m) model.a (P m) then P m else 0

theorem trimPolicySym_of_pos (model : DiscreteFadingModel L M) (P : SymmetricPolicy M)
    {m : Fin M} (h : 0 < rawRateSym (model.h m) model.a (P m)) :
    trimPolicySym model P m = P m := by
  classical
  simp [trimPolicySym, h]

theorem trimPolicySym_of_not_pos (model : DiscreteFadingModel L M) (P : SymmetricPolicy M)
    {m : Fin M} (h : ¬ 0 < rawRateSym (model.h m) model.a (P m)) :
    trimPolicySym model P m = 0 := by
  classical
  simp [trimPolicySym, h]

/-- Symmetric Pareto trimming preserves feasibility for problem $DP1^{(s)}$. -/
theorem isFeasibleDP1Sym_trimPolicySym {model : DiscreteFadingModel L M}
    {P : SymmetricPolicy M} (hP : IsFeasibleDP1Sym model P) :
    IsFeasibleDP1Sym model (trimPolicySym model P) := by
  refine ⟨fun m ↦ ?_, le_trans (Finset.sum_le_sum fun m _ ↦ ?_) hP.avg_power_le⟩
  · by_cases h : 0 < rawRateSym (model.h m) model.a (P m)
    · rw [trimPolicySym_of_pos model P h]
      exact hP.nonneg m
    · rw [trimPolicySym_of_not_pos model P h]
  · by_cases h : 0 < rawRateSym (model.h m) model.a (P m)
    · rw [trimPolicySym_of_pos model P h]
    · rw [trimPolicySym_of_not_pos model P h, mul_zero]
      exact mul_nonneg (model.f_nonneg m) (hP.nonneg m)

/-- Symmetric Pareto trimming preserves the $DP1^{(s)}$ objective value
(`T_W_Com_v2.tex:233-237, 277`). -/
@[simp]
theorem dp1SymObj_trimPolicySym (model : DiscreteFadingModel L M) (P : SymmetricPolicy M) :
    dp1SymObj model (trimPolicySym model P) = dp1SymObj model P := by
  rw [dp1SymObj_def, dp1SymObj_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : 0 < rawRateSym (model.h m) model.a (P m)
  · rw [trimPolicySym_of_pos model P h]
  · rw [trimPolicySym_of_not_pos model P h,
      compRateSym_zero_eq_zero (model.h m) model.one_le_norm_a_sq,
      compRateSym_def, posPart_eq_zero_iff.mpr (not_lt.mp h)]

/-- Symmetric Pareto trimming preserves global optimality and objective value for $DP1^{(s)}$
unconditionally (including when `dp1SymObj model Pstar = 0`). -/
theorem isOptimalDP1Sym_trimPolicySym {model : DiscreteFadingModel L M}
    {Pstar : SymmetricPolicy M} (hOpt : IsOptimalDP1Sym model Pstar) :
    IsOptimalDP1Sym model (trimPolicySym model Pstar) ∧
      dp1SymObj model (trimPolicySym model Pstar) = dp1SymObj model Pstar := by
  refine ⟨⟨isFeasibleDP1Sym_trimPolicySym hOpt.1, fun P hP ↦ ?_⟩,
    dp1SymObj_trimPolicySym model Pstar⟩
  rw [dp1SymObj_trimPolicySym]
  exact hOpt.2 P hP

/-- Unconditional symmetric Lemma 1 (`\label{lem_optimal_active_set}`, `T_W_Com_v2.tex:235-250`)
for `trimPolicySym`: every active channel state of `trimPolicySym model P` has strictly positive
unclipped computation rate $R_m(\tilde{P}_m) > 0$. -/
theorem rawRateSym_pos_of_mem_activeSetSym_trimPolicySym (model : DiscreteFadingModel L M)
    (P : SymmetricPolicy M) :
    ∀ m ∈ activeSetSym (trimPolicySym model P),
      0 < rawRateSym (model.h m) model.a (trimPolicySym model P m) := by
  intro m hm
  by_cases h : 0 < rawRateSym (model.h m) model.a (P m)
  · rwa [trimPolicySym_of_pos model P h]
  · have hzero : trimPolicySym model P m = 0 := trimPolicySym_of_not_pos model P h
    have hpos : 0 < trimPolicySym model P m := (mem_activeSetSym_iff _ m).mp hm
    linarith

/-- Unconditional Theorem 1 (`\label{thm_noc1}`, `T_W_Com_v2.tex:381-386`) under symmetric Pareto
trimming: for any optimal solution $P^*$ of $DP1^{(s)}$ (even with `dp1SymObj model Pstar = 0`),
the trimmed optimal policy `trimPolicySym model Pstar` satisfies
$\mathcal{A}_{\tilde{P}^*} \cap \mathcal{B} = \emptyset$ and
$\mathcal{A}_{\tilde{P}^*} \subseteq \mathcal{G}$. -/
theorem thm_noc1_trimPolicySym {model : DiscreteFadingModel L M} {Pstar : SymmetricPolicy M}
    (hOpt : IsOptimalDP1Sym model Pstar) :
    Disjoint (activeSetSym (trimPolicySym model Pstar)) (badSet model) ∧
      activeSetSym (trimPolicySym model Pstar) ⊆ goodSet model := by
  have hFeas := (isOptimalDP1Sym_trimPolicySym hOpt).1.1
  have hrate := rawRateSym_pos_of_mem_activeSetSym_trimPolicySym model Pstar
  exact ⟨disjoint_activeSetSym_badSet_of_pos_rate hFeas.nonneg hrate,
    activeSetSym_subset_goodSet_of_pos_rate hFeas.nonneg hrate⟩

/-- Unconditional symmetric Lemma 2 (`\label{lem_simple_prob}`, Equation (8)
`\label{convex_problem_discrete}`, `T_W_Com_v2.tex:254-270, 282-291`) under symmetric Pareto
trimming: for any optimal solution $P^*$ of $DP1^{(s)}$ (without requiring
`0 < dp1SymObj model Pstar`), `trimPolicySym model Pstar` is an optimal solution of $DP2^{(s)}$
on its active set $\mathcal{S} = \mathcal{A}_{\tilde{P}^*}$. -/
theorem isOptimalDP2Sym_trimPolicySym {model : DiscreteFadingModel L M}
    {Pstar : SymmetricPolicy M} (hOpt : IsOptimalDP1Sym model Pstar) :
    IsOptimalDP2Sym model (activeSetSym (trimPolicySym model Pstar))
      (trimPolicySym model Pstar) := by
  classical
  set Ptrim := trimPolicySym model Pstar
  set S := activeSetSym Ptrim
  have hOptTrim : IsOptimalDP1Sym model Ptrim := (isOptimalDP1Sym_trimPolicySym hOpt).1
  have hzero : ∀ m ∉ S, Ptrim m = 0 :=
    fun _ hm ↦ eq_zero_of_notMem_activeSetSym hOptTrim.1.nonneg hm
  have hrate : ∀ m ∈ S, 0 < rawRateSym (model.h m) model.a (Ptrim m) :=
    rawRateSym_pos_of_mem_activeSetSym_trimPolicySym model Pstar
  have hObj_eq : dp1SymObj model Ptrim = dp2SymObj model S Ptrim := by
    rw [dp1SymObj_def, dp2SymObj_def, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        rw [compRateSym_def, posPart_eq_self_iff.mpr (le_of_lt (hrate m hm))]
    · intro m _ hm
      rw [hzero m hm, compRateSym_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]
  have hFeas2 : IsFeasibleDP2Sym model S Ptrim :=
    ⟨fun m _ ↦ hOptTrim.1.nonneg m,
      le_trans
        (Finset.sum_le_univ_sum_of_nonneg fun m ↦
          mul_nonneg (model.f_nonneg m) (hOptTrim.1.nonneg m))
        hOptTrim.1.avg_power_le⟩
  refine ⟨hFeas2, fun P hP ↦ ?_⟩
  let Pext : SymmetricPolicy M := fun m ↦ if m ∈ S then P m else 0
  have hPext_pos : ∀ m ∈ S, Pext m = P m :=
    fun m hm ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm))
  have hPext_neg : ∀ m ∉ S, Pext m = 0 :=
    fun m hm ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))
  have hFeasExt : IsFeasibleDP1Sym model Pext :=
    ⟨fun m ↦ by
        by_cases hm : m ∈ S
        · exact hPext_pos m hm ▸ hP.nonneg m hm
        · exact hPext_neg m hm ▸ le_rfl,
      by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact (Finset.sum_congr rfl fun m hm ↦ by rw [hPext_pos m hm]).trans_le hP.avg_power_le
        · intro m _ hm
          rw [hPext_neg m hm, mul_zero]⟩
  have hdp2_le : dp2SymObj model S P ≤ dp1SymObj model Pext := by
    rw [dp2SymObj_def, dp1SymObj_def, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_le_sum fun m hm ↦ by
        rw [hPext_pos m hm, compRateSym_def]
        exact mul_le_mul_of_nonneg_left (self_le_posPart _) (model.f_nonneg m)
    · intro m _ hm
      rw [hPext_neg m hm, compRateSym_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]
  linarith [hOptTrim.2 Pext hFeasExt]

end ZeroRateCounterexampleAndTrimming

end Papers.arxiv_2411_09866
