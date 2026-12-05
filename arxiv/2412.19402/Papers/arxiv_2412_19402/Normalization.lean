module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiong Hu, Xuebing Hao, Baode Li, "Endpoint
   estimates of discrete fractional operators on discrete weighted Lebesgue spaces",
   arXiv:2412.19402, https://arxiv.org/abs/2412.19402. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHarmonic.FractionalBoundedness
public import PaperLib.Analysis.DiscreteHarmonic.FractionalOperators
public import PaperLib.Analysis.DiscreteHarmonic.Muckenhoupt
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt
public import Papers.arxiv_2412_19402.ApplicationsContinuous
public import Papers.arxiv_2412_19402.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential Integrability, Normalization, and Non-Vacuity (`arXiv:2412.19402`, Section 4)

This module completes the formalization of Section 4 (`main.tex:770-816`) of Xiong Hu, Xuebing Hao,
and Baode Li, *Endpoint estimates of discrete fractional operators on discrete weighted Lebesgue
spaces* (`arXiv:2412.19402`), under standard Lean axioms:

- **Theorem 4.5** (`theorem_4_5_counterexample_zero`, `theorem_4_5_literal_false`,
  `theorem_4_5_repair`): explicit counterexample at $x = 0$ and literal negation of
  the unshifted exponential display, together with the sharp repaired exponential-integrability
  estimate on symmetric intervals $S_{m, N}$ for $\omega \in \mathcal{A}(p, \infty)(\mathbb{Z})$
  ($p = 1/\alpha$, $q > \max(p, p')$).
- **Remark 4.6** (`remark_4_6_normalization`): norm normalization
  $\tilde{x}(k) = (\min_{j \in S_{m, N}} \omega(j)) x(k) \|x\|_{\ell^p_{\omega^p}}^{-1}$
  verifying the small-norm hypothesis of Theorem 4.5.
- **Non-vacuity witnesses** (`nonvacuity_discrete_endpoint_weights`,
  `nonvacuity_continuous_endpoint_weight`): unconditional standing-hypothesis witnesses for
  $\mathcal{A}(1, q)(\mathbb{Z})$, $\mathcal{A}(p, \infty)(\mathbb{Z})$, and
  $\mathcal{A}(1, q_0)(\mathbb{R}^n)$.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2412_19402

public section

private lemma log_max_one_eq_max_zero' {x : ℝ} (hx : 0 ≤ x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  by_cases h1 : x ≤ 1
  · rw [max_eq_left h1, Real.log_one, max_eq_left (Real.log_nonpos hx h1)]
  · push Not at h1; rw [max_eq_right h1.le, max_eq_right (Real.log_nonneg h1.le)]

private lemma mem_symm_iff_natAbs' {m k : ℤ} {N : ℕ} :
    k ∈ discreteSymmInterval m N ↔ (m - k).natAbs ≤ N := by
  rw [mem_discreteSymmInterval]; omega

private lemma sum_biUnion_le_of_nonneg' {ι : Type*} (s : Finset ι)
    (t : ι → Finset ℤ) {f : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ i ∈ s.biUnion t, f i ≤ ∑ j ∈ s, ∑ i ∈ t j, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, ← Finset.union_sdiff_self_eq_union,
      Finset.sum_union Finset.disjoint_sdiff]
    exact (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun _ _ _ ↦ hf _)).trans (add_le_add le_rfl ih)

private lemma inner_riesz_sum_le_fractionalMaximal
    {α ε R : ℝ} (hα1 : α < 1) (hε0 : 0 < ε) (hε_lt : ε < α) (hR : 0 < R)
    {x : ℤ → ℝ} (hx : Summable (fun i ↦ |x i|)) (k : ℤ) :
    ∑ i ∈ (discreteSymmInterval k (Nat.floor R)).erase k,
        |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) ≤
      (4 ^ (1 - α) * 3 ^ (1 - (α - ε)) / (1 - (2 : ℝ) ^ (-ε))) * R ^ ε *
        discreteIntFractionalMaximal (α - ε) x k := by
  have hαε0 : 0 < α - ε := sub_pos.mpr hε_lt; have hαε1 : α - ε < 1 := by linarith
  have hfin := discreteIntFractionalMaximalENorm_lt_top_of_summable hαε1.le hx k
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε0))
  have hM_nn := discreteIntFractionalMaximal_nonneg (α - ε) x k
  set K : ℕ := Nat.floor R
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [show (discreteSymmInterval k K).erase k = ∅ by rw [hK0]; ext i; simp, Finset.sum_empty]
    positivity
  · set J : ℕ := Nat.log 2 K
    have h2J_le : 2 ^ J ≤ K := Nat.pow_log_le_self 2 hKpos.ne'
    have hK_lt_2J : K < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self one_lt_two K
    have hK_gt_halfR : R / 2 < (K : ℝ) := by
      have := Nat.lt_floor_add_one R
      have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hKpos
      linarith
    let slice : ℕ → Finset ℤ := fun j ↦ ((discreteSymmInterval k K).erase k).filter
      (fun i ↦ K / 2 ^ (j + 1) < (k - i).natAbs ∧ (k - i).natAbs ≤ K / 2 ^ j)
    have hcover : ((discreteSymmInterval k K).erase k) ⊆ (Finset.range (J + 1)).biUnion slice :=
        fun i hi ↦ by
      have hi_mem := Finset.mem_erase.mp hi
      have hi_pos : 0 < (k - i).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hi_mem.1))
      have hi_le : (k - i).natAbs ≤ K := mem_symm_iff_natAbs'.mp hi_mem.2
      have hcov_N : ∀ (N : ℕ), K / 2 ^ N < (k - i).natAbs →
          i ∈ (Finset.range N).biUnion slice := by
        intro N; induction N with
        | zero => intro hgt; simp at hgt; omega
        | succ N ih =>
          intro hgt; by_cases hgtN : K / 2 ^ N < (k - i).natAbs
          · rcases Finset.mem_biUnion.mp (ih hgtN) with ⟨j, hjN, hij⟩
            exact Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hjN)), hij⟩
          · push Not at hgtN
            exact Finset.mem_biUnion.mpr
              ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), Finset.mem_filter.mpr ⟨hi, hgt, hgtN⟩⟩
      exact hcov_N (J + 1) (by rw [Nat.div_eq_of_lt hK_lt_2J]; omega)
    have hslice_le : ∀ j ∈ Finset.range (J + 1),
        ∑ i ∈ slice j, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) ≤
          (4 ^ (1 - α) * 3 ^ (1 - (α - ε))) * ((2 : ℝ) ^ (-ε)) ^ j * R ^ ε *
            discreteIntFractionalMaximal (α - ε) x k := by
      intro j hjJ
      have h2j_le_K : 2 ^ j ≤ K :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hjJ))).trans
          h2J_le
      set rj : ℕ := K / 2 ^ j
      have hrj_pos : 1 ≤ rj :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h2j_le_K)
      have hsub_rj : slice j ⊆ discreteSymmInterval k rj :=
        fun i hi ↦ mem_symm_iff_natAbs'.mpr (Finset.mem_filter.mp hi).2.2
      have hdist_lo : ∀ i ∈ slice j, R / (2 : ℝ) ^ (j + 2) ≤ ((k - i).natAbs : ℝ) := fun i hi ↦ by
        have h1 : (K : ℝ) < ((K / 2 ^ (j + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast (by linarith [Nat.lt_mul_div_succ K (by positivity : 0 < 2 ^ (j + 1))] :
            K < (K / 2 ^ (j + 1) + 1) * 2 ^ (j + 1))
        have h2 : ((K / 2 ^ (j + 1) + 1 : ℕ) : ℝ) ≤ ((k - i).natAbs : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2.1
        have h3 : R / (2 : ℝ) ^ (j + 2) ≤ (K : ℝ) / (2 : ℝ) ^ (j + 1) := by
          rw [show R / (2 : ℝ) ^ (j + 2) = (R / 2) / (2 : ℝ) ^ (j + 1) by rw [pow_succ]; ring]
          exact div_le_div_of_nonneg_right hK_gt_halfR.le (by positivity)
        exact h3.trans ((div_le_iff₀ (by positivity)).mpr
          (h1.le.trans (mul_le_mul_of_nonneg_right h2 (by positivity))))
      have hcard_le : ((discreteSymmInterval k rj).card : ℝ) ≤ 3 * (R / (2 : ℝ) ^ j) := by
        rw [card_discreteSymmInterval]
        have hrj_le : (rj : ℝ) ≤ R / (2 : ℝ) ^ j := (le_div_iff₀ (by positivity)).mpr
          ((by exact_mod_cast Nat.div_mul_le_self K (2 ^ j) :
            (rj : ℝ) * (2 : ℝ) ^ j ≤ (K : ℝ)).trans (Nat.floor_le hR.le))
        have : (1 : ℝ) ≤ (rj : ℝ) := Nat.one_le_cast.mpr hrj_pos; push_cast; linarith
      have hsum_rj : ∑ i ∈ discreteSymmInterval k rj, |x i| ≤
          (3 * (R / (2 : ℝ) ^ j)) ^ (1 - (α - ε)) * discreteIntFractionalMaximal (α - ε) x k := by
        have hcard_pos : (0 : ℝ) < ((discreteSymmInterval k rj).card : ℝ) :=
          Nat.cast_pos.mpr (discreteSymmInterval_nonempty k rj).card_pos
        refine ((div_le_iff₀ (Real.rpow_pos_of_pos hcard_pos _)).mp
          (sum_abs_div_rpow_le_discreteIntFractionalMaximal hfin rj)).trans ?_
        rw [mul_comm (discreteIntFractionalMaximal (α - ε) x k) _]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (sub_nonneg.mpr hαε1.le)) hM_nn
      calc ∑ i ∈ slice j, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
          ≤ (∑ i ∈ discreteSymmInterval k rj, |x i|) / (R / (2 : ℝ) ^ (j + 2)) ^ (1 - α) := by
            rw [Finset.sum_div]; exact (Finset.sum_le_sum fun i hi ↦ div_le_div_of_nonneg_left
              (abs_nonneg _) (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) (hdist_lo i hi) (sub_nonneg.mpr hα1.le))).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_rj fun _ _ _ ↦ by positivity)
        _ ≤ ((3 * (R / (2 : ℝ) ^ j)) ^ (1 - (α - ε)) *
              discreteIntFractionalMaximal (α - ε) x k) / (R / (2 : ℝ) ^ (j + 2)) ^ (1 - α) :=
            div_le_div_of_nonneg_right hsum_rj
              (Real.rpow_nonneg (div_nonneg hR.le (pow_nonneg zero_le_two _)) _)
        _ = (4 ^ (1 - α) * 3 ^ (1 - (α - ε))) * ((2 : ℝ) ^ (-ε)) ^ j * R ^ ε *
              discreteIntFractionalMaximal (α - ε) x k := by
            rw [Real.mul_rpow zero_le_three (by positivity), Real.div_rpow hR.le (by positivity),
              Real.div_rpow hR.le (by positivity),
              show ((2 : ℝ) ^ j) ^ (1 - (α - ε)) = (2 : ℝ) ^ ((j : ℝ) * (1 - (α - ε))) by
                rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two],
              show ((2 : ℝ) ^ (j + 2)) ^ (1 - α) =
                  4 ^ (1 - α) * (2 : ℝ) ^ ((j : ℝ) * (1 - α)) by
                rw [show (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j by rw [pow_add]; norm_num; ring,
                  Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
                  ← Real.rpow_mul zero_le_two],
              show R ^ (1 - (α - ε)) = R ^ (1 - α) * R ^ ε by
                rw [← Real.rpow_add hR]; congr 1; ring,
              show (2 : ℝ) ^ ((j : ℝ) * (1 - α)) =
                  ((2 : ℝ) ^ (-ε)) ^ j * (2 : ℝ) ^ ((j : ℝ) * (1 - (α - ε))) by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) j, ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_add zero_lt_two]; congr 1; ring]
            field_simp [(Real.rpow_pos_of_pos hR _).ne', (Real.rpow_pos_of_pos zero_lt_two _).ne',
              (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne']
    have hgeom : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-ε)) ^ j ≤ 1 / (1 - (2 : ℝ) ^ (-ε)) := by
      have hlt1 : (2 : ℝ) ^ (-ε) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε0)
      rw [geom_sum_eq hlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right
        (by linarith [show 0 ≤ ((2 : ℝ) ^ (-ε)) ^ (J + 1) by positivity]) (sub_pos.mpr hlt1).le
    calc ∑ i ∈ (discreteSymmInterval k K).erase k, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
        ≤ ∑ j ∈ Finset.range (J + 1), ∑ i ∈ slice j, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans
            (sum_biUnion_le_of_nonneg' (Finset.range (J + 1)) slice fun _ ↦ by positivity)
      _ ≤ ((4 ^ (1 - α) * 3 ^ (1 - (α - ε))) * R ^ ε *
            discreteIntFractionalMaximal (α - ε) x k) * (1 / (1 - (2 : ℝ) ^ (-ε))) := by
          refine ((Finset.sum_le_sum hslice_le).trans_eq ?_).trans
            (mul_le_mul_of_nonneg_left hgeom (by positivity))
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (4 ^ (1 - α) * 3 ^ (1 - (α - ε)) / (1 - (2 : ℝ) ^ (-ε))) * R ^ ε *
            discreteIntFractionalMaximal (α - ε) x k := by ring

/-! ### Theorem 4.5: Exponential Integrability for $\mathcal{A}(p, \infty)$ -/

/-- **Counterexample to Unsubtracted Display in Theorem 4.5** (`main.tex:777`):
at $x = 0$, $x$ is supported in $S_{m, N}$ and satisfies $\|0\|_{\ell^p_{\omega^p}} = 0 \le
\min_{k \in S_{m, N}} \omega(k)$, yet the unsubtracted sum
$\sum_{k \in S_{m, N}} \exp(\frac{1}{2} \delta^{p'}) \omega(k)^q$ is strictly positive while
$C N \|0\|_{\ell^p_{\omega^p}}^q = 0$. -/
theorem theorem_4_5_counterexample_zero
    {α p δ q C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : p = 1 / α) (hq : 0 < q)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (m : ℤ) (N : ℕ) :
    (∀ k, k ∉ discreteSymmInterval m N → (0 : ℤ → ℝ) k = 0) ∧
    (∀ j ∈ discreteSymmInterval m N,
      (∑ i ∈ discreteSymmInterval m N, |(0 : ℤ → ℝ) i| ^ p * (ω i) ^ p) ^ (1 / p) ≤ ω j) ∧
    C * (N : ℝ) * (∑ i ∈ discreteSymmInterval m N, |(0 : ℤ → ℝ) i| ^ p * (ω i) ^ p) ^ (q / p) <
      ∑ k ∈ discreteSymmInterval m N,
        Real.exp ((1 / 2) * |(|discreteIntRieszPotential α (0 : ℤ → ℝ) k| - δ)| ^ (p / (p - 1))) *
          (ω k) ^ q := by
  have hp_gt1 : 1 < p := by rw [hp]; exact one_lt_one_div hα0 hα1
  have hp0 : 0 < p := zero_lt_one.trans hp_gt1
  have hsum0 : ∑ i ∈ discreteSymmInterval m N, |(0 : ℤ → ℝ) i| ^ p * (ω i) ^ p = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Real.zero_rpow hp0.ne']
  refine ⟨fun _ _ ↦ rfl, fun j _ ↦ ?_, ?_⟩
  · rw [hsum0, Real.zero_rpow (one_div_ne_zero hp0.ne')]; exact hω.nonneg j
  · rw [hsum0, Real.zero_rpow (div_ne_zero hq.ne' hp0.ne'), mul_zero]
    exact Finset.sum_pos (fun k _ ↦ mul_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos (hω.pos k) q)) (discreteSymmInterval_nonempty m N)

/-- **Negation of Literal Unsubtracted Display in Theorem 4.5** (`main.tex:770-779`): for every
$0 < \alpha < 1$, $p = 1/\alpha$, $\delta > 0$, $q > \max(p, p')$, and
every discrete weight $\omega \in \mathcal{A}(p, \infty)(\mathbb{Z})$, there is no $C > 0$ such
that the unsubtracted exponential bound holds for all $m \in \mathbb{Z}$, $N \ge 1$, and
supported small-norm sequences $x$ (violated at $x = 0$). -/
theorem theorem_4_5_literal_false
    {α p δ q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : p = 1 / α)
    (_hδ : 0 < δ) (hq_gt : max p (p / (p - 1)) < q)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (_hA : IsDiscreteApInfty p ω) :
    ¬ ∃ C > 0, ∀ (m : ℤ) (N : ℕ), 1 ≤ N → ∀ (x : ℤ → ℝ),
      (∀ k, k ∉ discreteSymmInterval m N → x k = 0) →
      (∀ j ∈ discreteSymmInterval m N,
        (∑ i ∈ discreteSymmInterval m N, |x i| ^ p * (ω i) ^ p) ^ (1 / p) ≤ ω j) →
      ∑ k ∈ discreteSymmInterval m N,
        Real.exp ((1 / 2) * |(|discreteIntRieszPotential α x k| - δ)| ^ (p / (p - 1))) *
          (ω k) ^ q ≤
        C * (N : ℝ) * (∑ i ∈ discreteSymmInterval m N, |x i| ^ p * (ω i) ^ p) ^ (q / p) := by
  have hp0 : 0 < p := hp ▸ one_div_pos.mpr hα0
  have hq : 0 < q := lt_trans hp0 (lt_of_le_of_lt (le_max_left _ _) hq_gt)
  rintro ⟨C, _, hC⟩
  obtain ⟨hsupp, hsmall, hlt⟩ :=
    theorem_4_5_counterexample_zero (C := C) (δ := δ) hα0 hα1 hp hq hω 0 1
  exact not_le_of_gt hlt (hC 0 1 le_rfl (0 : ℤ → ℝ) hsupp hsmall)

/-- **Theorem 4.5 (Local Exponential Integrability for $\omega \in \mathcal{A}(p, \infty)$,
Repaired Form)** (`main.tex:770-811`): for $0 < \alpha < 1$, $p = 1/\alpha$,
$p' = p / (p - 1)$, $\delta > 0$, $q > \max(p, p')$,
$\omega \in \mathcal{A}(p, \infty)(\mathbb{Z})$, and $\delta_0 := \delta + 4^{1/p'}$, there exists
$C > 0$ (depending on $\alpha, \delta, q, \omega$, independent of $m, N \ge 1$, and $x$) such that
for every symmetric interval $S_{m, N}$ ($N \ge 1$) and every sequence $x$ supported in $S_{m, N}$
satisfying $\|x\|_{\ell^p_{\omega^p}} \le \min_{k \in S_{m, N}} \omega(k)$, both the
baseline-subtracted exponential sum over $S_{m, N}$ and the unsubtracted superlevel sum over
$\{k \in S_{m, N} : \delta_0 < |I_\alpha x(k)|\}$ are bounded by
$C N \|x\|_{\ell^p_{\omega^p}}^q$. -/
theorem theorem_4_5_repair
    {α p δ q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : p = 1 / α)
    (hδ : 0 < δ) (hq_gt : max p (p / (p - 1)) < q)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteApInfty p ω) :
    ∃ C > 0, ∀ (m : ℤ) {N : ℕ}, 1 ≤ N → ∀ (x : ℤ → ℝ),
      (∀ k, k ∉ discreteSymmInterval m N → x k = 0) →
      (∀ j ∈ discreteSymmInterval m N,
        (∑ i ∈ discreteSymmInterval m N, |x i| ^ p * (ω i) ^ p) ^ (1 / p) ≤ ω j) →
      (∑ k ∈ discreteSymmInterval m N,
        (Real.exp ((1 / 2) * (max (|discreteIntRieszPotential α x k| -
          (δ + (4 : ℝ) ^ (1 / (p / (p - 1))))) 0) ^ (p / (p - 1))) - 1) * (ω k) ^ q) ≤
        C * (N : ℝ) * (∑ i ∈ discreteSymmInterval m N, |x i| ^ p * (ω i) ^ p) ^ (q / p) ∧
      (∑ k ∈ (discreteSymmInterval m N).filter (fun k ↦
          δ + (4 : ℝ) ^ (1 / (p / (p - 1))) < |discreteIntRieszPotential α x k|),
        Real.exp ((1 / 2) * |(|discreteIntRieszPotential α x k| -
          (δ + (4 : ℝ) ^ (1 / (p / (p - 1)))))| ^ (p / (p - 1))) * (ω k) ^ q) ≤
        C * (N : ℝ) * (∑ i ∈ discreteSymmInterval m N, |x i| ^ p * (ω i) ^ p) ^ (q / p) := by
  have hp_gt1 : 1 < p := by rw [hp]; exact one_lt_one_div hα0 hα1
  have hp0 : 0 < p := zero_lt_one.trans hp_gt1
  set p' : ℝ := p / (p - 1)
  have hp'_pos : 0 < p' := div_pos hp0 (sub_pos.mpr hp_gt1)
  have hp_conj : 1 / p + 1 / p' = 1 := by
    dsimp [p']; field_simp [hp0.ne', (sub_pos.mpr hp_gt1).ne']; ring
  have h1p : 1 / p = α := by rw [hp, one_div_one_div]
  have h1p'_eq : 1 / p' = 1 - α := by linarith
  have hq_gt_p : p < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hq0 : 0 < q := hp0.trans hq_gt_p; have hq1 : 1 < q := hp_gt1.trans hq_gt_p
  set ε : ℝ := 1 / q; have hε0 : 0 < ε := one_div_pos.mpr hq0
  have hε_lt_α : ε < α := by
    rw [← h1p]; dsimp [ε]; exact one_div_lt_one_div_of_lt hp0 hq_gt_p
  have hαε0 : 0 < α - ε := sub_pos.mpr hε_lt_α
  have hq_sub : 1 / q = 1 / p - (α - ε) := by dsimp [ε]; linarith
  have hp_lt_inv : p < 1 / (α - ε) := by
    rw [lt_div_iff₀ hαε0, mul_comm, ← lt_div_iff₀ hp0]; linarith
  obtain ⟨CM, hCM0, hM_bound⟩ := discreteIntFractionalMaximal_real_strong_pq
    hαε0 hp_gt1 hp_lt_inv hq_sub hω (hA.isDiscreteApq hq1)
  let C_α : ℝ := 4 ^ (1 - α) * 3 ^ (1 - (α - ε)) / (1 - (2 : ℝ) ^ (-ε))
  have hC_α_pos : 0 < C_α := by
    have : 0 < 1 - (2 : ℝ) ^ (-ε) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε0))
    dsimp [C_α]; positivity
  let δ₀ : ℝ := δ + (4 : ℝ) ^ (1 / p')
  let C_tot : ℝ := 2 * δ ^ (-q) * C_α ^ q * CM ^ q + 1
  refine ⟨C_tot, by positivity, fun m {N} hN x hx_supp hx_small ↦ ?_⟩
  let S : Finset ℤ := discreteSymmInterval m N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx_summ : Summable (fun i ↦ |x i|) :=
    summable_of_ne_finset_zero (s := S) fun i hi ↦ by simp [hx_supp i hi]
  have hx_lp_summ : Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) :=
    summable_of_ne_finset_zero (s := S) fun i hi ↦ by
      rw [hx_supp i hi, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
  obtain ⟨_, hsumm_M, hM_norm⟩ := hM_bound x hx_lp_summ
  have hM_sum_le : ∑ k ∈ S, (discreteIntFractionalMaximal (α - ε) x k) ^ q * (ω k) ^ q ≤
      CM ^ q * (∑ i ∈ S, |x i| ^ p * (ω i) ^ p) ^ (q / p) := by
    have hp_nn : 0 ≤ ∑' m : ℤ, discreteIntFractionalMaximal (α - ε) x m ^ q * ω m ^ q :=
      tsum_nonneg fun k ↦ mul_nonneg
        (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg (α - ε) x k) _)
        (Real.rpow_nonneg (hω.nonneg k) _)
    have hsum_nn : 0 ≤ ∑' i : ℤ, |x i| ^ p * ω i ^ p :=
      tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (hω.nonneg i) _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hp_nn (1 / q)) hM_norm hq0.le
    have htsum_eq : ∑' i : ℤ, |x i| ^ p * ω i ^ p = ∑ i ∈ S, |x i| ^ p * ω i ^ p :=
      tsum_eq_sum (s := S) fun i hi ↦ by
        rw [hx_supp i hi, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
    rw [← Real.rpow_mul hp_nn, one_div_mul_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow hCM0.le (Real.rpow_nonneg hsum_nn _), ← Real.rpow_mul hsum_nn,
      htsum_eq, one_div_mul_eq_div] at hpow
    exact (hsumm_M.sum_le_tsum S fun k _ ↦ mul_nonneg
      (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg (α - ε) x k) _)
      (Real.rpow_nonneg (hω.nonneg k) _)).trans hpow
  have hpt_exp : ∀ k ∈ S,
      Real.exp ((1 / 2) * (max (|discreteIntRieszPotential α x k| - δ₀) 0) ^ p') ≤
        max 1 (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q *
          (discreteIntFractionalMaximal (α - ε) x k) ^ q) := fun k hkS ↦ by
    set Mk : ℝ := discreteIntFractionalMaximal (α - ε) x k
    have hMk_nn : 0 ≤ Mk := discreteIntFractionalMaximal_nonneg (α - ε) x k
    let R : ℝ := if 0 < Mk then min ((δ / (C_α * Mk)) ^ q) (2 * (N : ℝ)) else 2 * (N : ℝ)
    have hR_pos : 0 < R := by
      dsimp [R]; split_ifs with hMk0
      · exact lt_min (Real.rpow_pos_of_pos (div_pos hδ (mul_pos hC_α_pos hMk0)) q) (by positivity)
      · positivity
    let S_in : Finset ℤ := (S.erase k).filter (fun i ↦ (k - i).natAbs ≤ Nat.floor R)
    let S_out : Finset ℤ := (S.erase k).filter (fun i ↦ ¬((k - i).natAbs ≤ Nat.floor R))
    have hI_split : |discreteIntRieszPotential α x k| ≤
        (∑ i ∈ S_in, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) +
        (∑ i ∈ S_out, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
      rw [discreteIntRieszPotential_eq_sum_of_support hx_supp k]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]]
      exact le_of_eq (Finset.sum_filter_add_sum_filter_not (S.erase k)
        (fun i ↦ (k - i).natAbs ≤ Nat.floor R) _).symm
    have hI_in_le : ∑ i ∈ S_in, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) ≤ δ := by
      have hsub_in : S_in ⊆ (discreteSymmInterval k (Nat.floor R)).erase k := fun i hi ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1,
          mem_symm_iff_natAbs'.mpr (Finset.mem_filter.mp hi).2⟩
      refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun _ _ _ ↦ by positivity).trans
        (inner_riesz_sum_le_fractionalMaximal hα1 hε0 hε_lt_α hR_pos hx_summ k)).trans ?_
      change C_α * R ^ ε * Mk ≤ δ
      dsimp [R]; split_ifs with hMk0
      · have hrpow := Real.rpow_le_rpow
          (le_min (Real.rpow_nonneg (div_nonneg hδ.le (by positivity)) _) (by positivity))
          (min_le_left ((δ / (C_α * Mk)) ^ q) (2 * (N : ℝ))) hε0.le
        have hpow_eq : ((δ / (C_α * Mk)) ^ q) ^ ε = δ / (C_α * Mk) := by
          dsimp [ε]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
        rw [hpow_eq] at hrpow
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC_α_pos.le)
          hMk_nn).trans_eq (by field_simp [hC_α_pos.ne', hMk0.ne'])
      · push Not at hMk0
        rw [le_antisymm hMk0 hMk_nn, mul_zero]
        exact hδ.le
    have hI_out_le : ∑ i ∈ S_out, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) ≤
        (4 + 2 * max 0 (Real.log (2 * (N : ℝ) / R))) ^ (1 / p') := by
      have hhol := Real.inner_le_Lp_mul_Lq S_out
        (f := fun i ↦ |x i|) (g := fun i ↦ ((k - i).natAbs : ℝ) ^ (-(1 - α)))
        (Real.holderConjugate_iff.mpr ⟨hp_gt1, by simpa only [one_div] using hp_conj⟩)
      simp only [abs_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hhol
      have hsum_out_eq : ∑ i ∈ S_out, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) =
          ∑ i ∈ S_out, |x i| * ((k - i).natAbs : ℝ) ^ (-(1 - α)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
      have h1_le : (∑ i ∈ S_out, |x i| ^ p) ^ (1 / p) ≤ 1 := by
        obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.exists_mem_eq_inf' (discreteSymmInterval_nonempty m N) ω
        have hS_le : ∑ i ∈ S, |x i| ^ p ≤ (ω j₀) ^ (-p) * ∑ i ∈ S, |x i| ^ p * (ω i) ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hiS ↦ ?_
          have hrp : (ω j₀) ^ p ≤ (ω i) ^ p :=
            Real.rpow_le_rpow (hω.nonneg j₀) (hj₀_eq.symm.trans_le (Finset.inf'_le ω hiS)) hp0.le
          have hne : ((ω j₀) ^ p) ≠ 0 := (Real.rpow_pos_of_pos (hω.pos j₀) p).ne'
          calc |x i| ^ p = (ω j₀) ^ (-p) * (|x i| ^ p * (ω j₀) ^ p) := by
                rw [Real.rpow_neg (hω.nonneg j₀)]; field_simp [hne]
            _ ≤ (ω j₀) ^ (-p) * (|x i| ^ p * (ω i) ^ p) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (abs_nonneg _) _))
                  (Real.rpow_nonneg (hω.nonneg j₀) _)
        have hsum_nn1 : 0 ≤ ∑ i ∈ S_out, |x i| ^ p :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset (fun i ↦ ¬((k - i).natAbs ≤ Nat.floor R))
            (S.erase k)).trans (Finset.erase_subset _ _))
          fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans hS_le
        have hsum_S_nn : 0 ≤ ∑ i ∈ S, |x i| ^ p * (ω i) ^ p :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg
            (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _)
        have hrpow := Real.rpow_le_rpow hsum_nn1 hsum_le (one_div_nonneg.mpr hp0.le)
        rw [Real.mul_rpow (Real.rpow_nonneg (hω.nonneg j₀) _) hsum_S_nn,
          ← Real.rpow_mul (hω.nonneg j₀), neg_mul, mul_one_div_cancel hp0.ne',
          Real.rpow_neg_one] at hrpow
        exact (hrpow.trans (mul_le_mul_of_nonneg_left (hx_small j₀ hj₀S)
          (inv_nonneg.mpr (hω.nonneg j₀)))).trans_eq (inv_mul_cancel₀ (hω.pos j₀).ne')
      have h2_le : ∑ i ∈ S_out, (((k - i).natAbs : ℝ) ^ (-(1 - α))) ^ p' ≤
          4 + 2 * max 0 (Real.log (2 * (N : ℝ) / R)) := by
        have hterm_eq : ∀ i ∈ S_out,
            (((k - i).natAbs : ℝ) ^ (-(1 - α))) ^ p' = ((k - i).natAbs : ℝ)⁻¹ := fun i hi ↦ by
          have hpos : 0 < ((k - i).natAbs : ℝ) := Nat.cast_pos.mpr
            (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp
              (Finset.mem_filter.mp hi).1).1)))
          have hexp : -(1 - α) * p' = -1 := by
            rw [show 1 - α = 1 / p' from h1p'_eq.symm]
            field_simp [hp'_pos.ne']
          rw [← Real.rpow_mul hpos.le, hexp, Real.rpow_neg_one]
        rw [Finset.sum_congr rfl hterm_eq]
        let D : Finset ℕ := Finset.Ioc (Nat.floor R) (2 * N)
        let box : Finset ℤ := D.biUnion (fun d ↦ ({k - (d : ℤ), k + (d : ℤ)} : Finset ℤ))
        have hsub_box : S_out ⊆ box := fun i hi ↦ by
          have hmem := Finset.mem_filter.mp hi
          have hgt := Nat.lt_of_not_ge hmem.2
          have := mem_symm_iff_natAbs'.mp hkS
          have := mem_symm_iff_natAbs'.mp (Finset.mem_erase.mp hmem.1).2
          refine Finset.mem_biUnion.mpr ⟨(k - i).natAbs, Finset.mem_Ioc.mpr ⟨hgt, by omega⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq (k - i) with h | h <;> [left; right] <;> linarith
        have hbox_le : ∑ i ∈ box, ((k - i).natAbs : ℝ)⁻¹ ≤ 2 * ∑ d ∈ D, (d : ℝ)⁻¹ :=
          ((sum_biUnion_le_of_nonneg' D _ fun _ ↦ by positivity).trans
            (Finset.sum_le_sum fun d _ ↦ by
              have ha1 : (k - (k - (d : ℤ))).natAbs = d := by
                rw [show k - (k - (d : ℤ)) = (d : ℤ) by ring, Int.natAbs_natCast]
              have ha2 : (k - (k + (d : ℤ))).natAbs = d := by
                rw [show k - (k + (d : ℤ)) = -(d : ℤ) by ring, Int.natAbs_neg, Int.natAbs_natCast]
              by_cases hpair : k - (d : ℤ) = k + (d : ℤ)
              · simp only [hpair, Finset.pair_eq_singleton, Finset.sum_singleton, ha2]
                linarith [show (0 : ℝ) ≤ (d : ℝ)⁻¹ by positivity]
              · rw [Finset.sum_pair hpair, ha1, ha2]; linarith)).trans_eq
            (Finset.mul_sum _ _ _).symm
        have hlog_ioc := sum_Ioc_inv_le_log hR_pos (2 * N)
        push_cast at hlog_ioc
        have hbox_log : 2 * ∑ d ∈ D, (d : ℝ)⁻¹ ≤ 4 + 2 * max 0 (Real.log (2 * (N : ℝ) / R)) := by
          linarith
        exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ ↦ by positivity).trans
          hbox_le).trans hbox_log
      rw [hsum_out_eq]
      have hsum_nn2 : 0 ≤ ∑ i ∈ S_out, (((k - i).natAbs : ℝ) ^ (-(1 - α))) ^ p' :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
      exact (hhol.trans (mul_le_mul h1_le
        (Real.rpow_le_rpow hsum_nn2 h2_le (one_div_nonneg.mpr hp'_pos.le))
        (Real.rpow_nonneg hsum_nn2 _) zero_le_one)).trans_eq (one_mul _)
    have hlog_R_le : 2 * max 0 (Real.log (2 * (N : ℝ) / R)) ≤
        2 * max 0 (Real.log (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q)) := by
      have hdiv_le : 2 * (N : ℝ) / R ≤ max 1 (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q) := by
        dsimp [R]; split_ifs with hMk0
        · rcases le_total ((δ / (C_α * Mk)) ^ q) (2 * (N : ℝ)) with hmin | hmin
          · have heq : 2 * (N : ℝ) / (δ / (C_α * Mk)) ^ q =
                2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q := by
              rw [Real.div_rpow hδ.le (by positivity), Real.mul_rpow hC_α_pos.le hMk_nn,
                Real.rpow_neg hδ.le]
              field_simp [(Real.rpow_pos_of_pos hδ q).ne',
                (Real.rpow_pos_of_pos hC_α_pos q).ne', (Real.rpow_pos_of_pos hMk0 q).ne']
            rw [min_eq_left hmin, heq]
            exact le_max_right _ _
          · rw [min_eq_right hmin, div_self (by positivity)]; exact le_max_left _ _
        · rw [div_self (by positivity)]; exact le_max_left _ _
      have hlog1 := (Real.log_le_log_iff (div_pos (by positivity) hR_pos)
        (zero_lt_one.trans_le (le_max_left 1 _))).mpr hdiv_le
      rw [log_max_one_eq_max_zero' (by positivity)] at hlog1
      have hmax0 : 0 ≤ max 0 (Real.log (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q)) :=
        le_max_left _ _
      linarith [max_le hmax0 hlog1]
    have hrpow_subadd : (4 + 2 * max 0 (Real.log (2 * (N : ℝ) / R))) ^ (1 / p') ≤
        (4 : ℝ) ^ (1 / p') +
          (2 * max 0 (Real.log (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q))) ^ (1 / p') :=
      (Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr hp'_pos.le)).trans
        (Real.rpow_add_le_add_rpow zero_le_four (by positivity)
          (one_div_nonneg.mpr hp'_pos.le) (by linarith))
    have hdiff_le : max (|discreteIntRieszPotential α x k| - δ₀) 0 ≤
        (2 * max 0 (Real.log (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q))) ^ (1 / p') :=
      max_le (by dsimp [δ₀]; linarith [hI_split, hI_in_le, hI_out_le, hrpow_subadd]) (by positivity)
    have hp_bound := Real.rpow_le_rpow (le_max_right _ _) hdiff_le hp'_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp'_pos.ne',
      Real.rpow_one] at hp_bound
    refine (Real.exp_le_exp.mpr (by
      linarith : (1 / 2) * (max (|discreteIntRieszPotential α x k| - δ₀) 0) ^ p' ≤
        max 0 (Real.log (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q)))).trans ?_
    set arg : ℝ := 2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * Mk ^ q
    rcases eq_or_lt_of_le (by positivity : 0 ≤ arg) with harg0 | harg_pos
    · rw [← harg0, Real.log_zero, max_self, Real.exp_zero]; exact le_max_left _ _
    · by_cases hlog_pos : 0 ≤ Real.log arg
      · rw [max_eq_right hlog_pos, Real.exp_log harg_pos]; exact le_max_right _ _
      · push Not at hlog_pos; rw [max_eq_left hlog_pos.le, Real.exp_zero]; exact le_max_left _ _
  have hRHS_nn : 0 ≤ (∑ i ∈ S, |x i| ^ p * (ω i) ^ p) ^ (q / p) := Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _)) _
  have hsum_base : ∑ k ∈ S,
      (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q *
        (discreteIntFractionalMaximal (α - ε) x k) ^ q) * (ω k) ^ q ≤
      C_tot * (N : ℝ) * (∑ i ∈ S, |x i| ^ p * (ω i) ^ p) ^ (q / p) := calc
    ∑ k ∈ S, (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q *
        (discreteIntFractionalMaximal (α - ε) x k) ^ q) * (ω k) ^ q
        = (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q) *
            ∑ k ∈ S, (discreteIntFractionalMaximal (α - ε) x k) ^ q * (ω k) ^ q := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (2 * δ ^ (-q) * C_α ^ q * CM ^ q) * (N : ℝ) *
            (∑ i ∈ S, |x i| ^ p * (ω i) ^ p) ^ (q / p) :=
          (mul_le_mul_of_nonneg_left hM_sum_le (by positivity)).trans_eq (by ring)
      _ ≤ C_tot * (N : ℝ) * (∑ i ∈ S, |x i| ^ p * (ω i) ^ p) ^ (q / p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hN_pos.le) hRHS_nn
  have harg_nn_fn : ∀ k : ℤ, 0 ≤
      2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * (discreteIntFractionalMaximal (α - ε) x k) ^ q :=
    fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _))
      (Real.rpow_nonneg hC_α_pos.le _))
      (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg (α - ε) x k) _)
  refine ⟨(Finset.sum_le_sum fun k hkS ↦
    mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hω.nonneg k) _)).trans hsum_base, ?_⟩
  · have h1 := hpt_exp k hkS
    have harg_nn := harg_nn_fn k
    linarith [sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith) :
      max 1 (2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * (discreteIntFractionalMaximal (α - ε) x k) ^ q) ≤
        2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * (discreteIntFractionalMaximal (α - ε) x k) ^ q + 1)]
  · refine ((Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ (Finset.mem_filter.mp hk).1)
      fun k _ _ ↦ mul_nonneg (harg_nn_fn k) (Real.rpow_nonneg (hω.nonneg k) _))).trans hsum_base
    have hmem := Finset.mem_filter.mp hk
    have hdiff_pos : 0 < |discreteIntRieszPotential α x k| - δ₀ := sub_pos.mpr hmem.2
    rw [abs_of_pos hdiff_pos, ← max_eq_left hdiff_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hω.nonneg k) _)
    have h1 := hpt_exp k hmem.1
    have hexp_gt1 :
        1 < Real.exp ((1 / 2) * (max (|discreteIntRieszPotential α x k| - δ₀) 0) ^ p') := by
      rw [Real.one_lt_exp_iff, max_eq_left hdiff_pos.le]; positivity
    by_cases hle1 :
        2 * (N : ℝ) * δ ^ (-q) * C_α ^ q * (discreteIntFractionalMaximal (α - ε) x k) ^ q ≤ 1
    · rw [max_eq_left hle1] at h1; linarith
    · push Not at hle1; rw [max_eq_right hle1.le] at h1; exact h1

/-! ### Remark 4.6: Norm Normalization -/

/-- **Remark 4.6 (Normalization for Hypothesis (4.9))** (`main.tex:813-815`):
for any $p > 0$, discrete weight $\omega$, symmetric interval $S_{m, N}$, and sequence $x$
supported in $S_{m, N}$, the normalized sequence
$\tilde{x}(k) := (\min_{j \in S_{m, N}} \omega(j)) x(k) \|x\|_{\ell^p_{\omega^p}}^{-1}$
is supported in $S_{m, N}$ and satisfies
$\|\tilde{x}\|_{\ell^p_{\omega^p}} \le \min_{j \in S_{m, N}} \omega(j)$. -/
theorem remark_4_6_normalization
    {p : ℝ} (hp : 0 < p) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (m : ℤ) (N : ℕ) (x : ℤ → ℝ) (hx_supp : ∀ k, k ∉ discreteSymmInterval m N → x k = 0) :
    let S := discreteSymmInterval m N
    let wmin := S.inf' (discreteSymmInterval_nonempty m N) ω
    let xnorm := (∑ i ∈ S, |x i| ^ p * (ω i) ^ p) ^ (1 / p)
    let xtilde : ℤ → ℝ := fun k ↦ wmin * x k * xnorm⁻¹
    (∀ k, k ∉ S → xtilde k = 0) ∧
    (∀ j ∈ S, (∑ i ∈ S, |xtilde i| ^ p * (ω i) ^ p) ^ (1 / p) ≤ ω j) := by
  intro S wmin xnorm xtilde
  refine ⟨fun k hk ↦ by simp [xtilde, hx_supp k hk], fun j hj ↦ ?_⟩
  have hwmin_nn : 0 ≤ wmin := Finset.le_inf' _ _ fun i _ ↦ hω.nonneg i
  have hsum_nn : 0 ≤ ∑ i ∈ S, |x i| ^ p * (ω i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (hω.nonneg i) _)
  have hxnorm_nn : 0 ≤ xnorm := Real.rpow_nonneg hsum_nn _
  have hc_nn : 0 ≤ wmin * xnorm⁻¹ := mul_nonneg hwmin_nn (inv_nonneg.mpr hxnorm_nn)
  have hsum_tilde : ∑ i ∈ S, |xtilde i| ^ p * (ω i) ^ p =
      (wmin * xnorm⁻¹) ^ p * ∑ i ∈ S, |x i| ^ p * (ω i) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [xtilde]
    rw [mul_right_comm, abs_mul, abs_of_nonneg hc_nn, Real.mul_rpow hc_nn (abs_nonneg _)]; ring
  rw [hsum_tilde, Real.mul_rpow (Real.rpow_nonneg hc_nn _) hsum_nn,
    ← Real.rpow_mul hc_nn, mul_one_div_cancel hp.ne', Real.rpow_one]
  change wmin * xnorm⁻¹ * xnorm ≤ ω j
  rcases eq_or_lt_of_le hxnorm_nn with hx0 | hxpos
  · rw [← hx0, mul_zero]; exact hω.nonneg j
  · rw [mul_assoc, inv_mul_cancel₀ hxpos.ne', mul_one]; exact Finset.inf'_le ω hj

/-! ### Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Standing-hypothesis non-vacuity witness for discrete endpoint weights: for every
$0 < \alpha < 1$, $1/q = 1 - \alpha$, and $p = 1/\alpha$, the weight $\omega \equiv 2$ satisfies
`IsDiscreteWeight ω`, `IsDiscreteA1q q ω`, and `IsDiscreteApInfty p ω`. -/
theorem nonvacuity_discrete_endpoint_weights {α p q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / q = 1 - α) (hp : p = 1 / α) :
    let ω : ℤ → ℝ := fun _ ↦ 2
    IsDiscreteWeight ω ∧ IsDiscreteA1q q ω ∧ IsDiscreteApInfty p ω := by
  intro ω
  have hω : IsDiscreteWeight ω := fun _ ↦ zero_lt_two
  have hp1 : 1 < p := hp ▸ one_lt_one_div hα0 hα1
  have hq_pos : 0 < q := one_div_pos.mp (hq ▸ sub_pos.mpr hα1)
  have hq1 : 1 < q := by
    have hdiff : 1 / q < 1 := by linarith
    simpa only [one_div_one_div] using one_lt_one_div (one_div_pos.mpr hq_pos) hdiff
  refine ⟨hω, ?_, ?_⟩
  · rw [isDiscreteA1q_iff_symmInterval hq1 hω]
    refine ⟨1, zero_lt_one, fun m N _ _ ↦ ?_⟩
    have hcard_ne : ((discreteSymmInterval m N).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos).ne'
    dsimp [ω]
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_ne,
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      mul_inv_cancel₀ two_ne_zero]
  · rw [isDiscreteApInfty_iff_symmInterval hp1 hω]
    have hp'0 : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1)
    refine ⟨1, zero_lt_one, fun m N _ _ ↦ ?_⟩
    have hcard_ne : ((discreteSymmInterval m N).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos).ne'
    dsimp [ω]
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_ne,
      ← Real.rpow_mul zero_le_two, neg_mul, mul_one_div_cancel hp'0.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ two_ne_zero]

/-- Standing-hypothesis non-vacuity witness for Corollary 4.2 (`IsContinuousA1q`): for $n = 1$,
$\alpha = 1/2$, $q_0 = 2$, the constant weight $\omega \equiv 2$ satisfies
`IsContinuousA1q 1 2 ω`. -/
theorem nonvacuity_continuous_endpoint_weight :
    IsContinuousA1q 1 2 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ≥0∞)) := by
  refine ⟨aemeasurable_const, Filter.Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩,
    by norm_num, ⟨1, fun c r hr ↦ Filter.Eventually.of_forall fun _ ↦ ?_⟩⟩
  have hpos : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball c r) ≠ 0 :=
    (measure_ball_pos volume c hr).ne'
  have htop : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball c r) ≠ ∞ :=
    measure_ball_lt_top.ne
  rw [setLAverage_const hpos htop, ← ENNReal.rpow_mul]
  norm_num

end

end Papers.arxiv_2412_19402
