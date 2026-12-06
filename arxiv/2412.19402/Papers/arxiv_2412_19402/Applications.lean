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
public import PaperLib.Analysis.DiscreteHarmonic.ReverseHolder
public import PaperLib.Analysis.DiscreteHarmonic.RieszBoundedness
public import PaperLib.Analysis.DiscreteHarmonic.RieszGoodLambda
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2412_19402.ApplicationsContinuous
import Papers.arxiv_2412_19402.Preliminaries

/-!
# Applications of Endpoint Estimates (`arXiv:2412.19402v1`, Section 4)

This module formalizes Theorems 4.1, 4.3, and Remark 4.4 of Section 4 (`\section{Applications}`,
`main.tex:584-766`) of Xiong Hu, Xuebing Hao, and Baode Li, *Endpoint estimates of discrete
fractional operators on discrete weighted Lebesgue spaces* (`arXiv:2412.19402v1`), under standard
Lean axioms (with continuous Corollary 4.2 in `Papers.arxiv_2412_19402.ApplicationsContinuous`
and Theorem 4.5 + Remark 4.6 in `Papers.arxiv_2412_19402.Normalization`):

- **Theorem 4.1** (`theorem_4_1_discreteFractionalMaximal_interp`): endpoint
  interpolation boundedness $M_\alpha : \ell^p_{\omega^p}(\mathbb{Z}) \to
  \ell^q_{\omega^q}(\mathbb{Z})$ for $\omega \in \mathcal{A}(1, q_0)(\mathbb{Z})$ ($1/q_0 = 1 -
  \alpha$), $t \in [0, 1)$, $1/p = t + (1 - t)/p_1$, $1/q = t/q_0 + (1 - t)/q_1$.
- **Corollary 4.2** (see `Papers.arxiv_2412_19402.ApplicationsContinuous`): continuous
  counterpart on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)` with `volume`).
- **Theorem 4.3** (`theorem_4_3_discrete_llogplusl_local`): local
  $\ell \log^+ \ell$ bounds for $M_\alpha x$ and $I_\alpha x$ on symmetric intervals $S_{m, N}$
  when $\omega \in \mathcal{A}(1, q)(\mathbb{Z})$ ($1/q = 1 - \alpha$) and $v = \omega^q$.
- **Remark 4.4** (`remark_4_4_two_parameter_interp`): two-parameter pointwise
  domination $|I_\alpha x(k)| \le C (M_{\alpha_1} x(k))^{\frac{\alpha_2 - \alpha}{\alpha_2 -
  \alpha_1}} (M_{\alpha_2} x(k))^{\frac{\alpha - \alpha_1}{\alpha_2 - \alpha_1}}$ for
  $0 \le \alpha_1 < \alpha < \alpha_2 < 1$.
- **Theorem 4.5 & Remark 4.6** (see `Papers.arxiv_2412_19402.Normalization`): exponential
  integrability counterexample/repair and norm normalization.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2412_19402

public section

private lemma rpow_one_div_rpow {a p : ℝ} (ha : 0 ≤ a) (hp : p ≠ 0) :
    (a ^ (1 / p)) ^ p = a := by
  rw [← Real.rpow_mul ha, one_div_mul_cancel hp, Real.rpow_one]

private lemma rpow_rpow_one_div {a p : ℝ} (ha : 0 ≤ a) (hp : p ≠ 0) :
    (a ^ p) ^ (1 / p) = a := by
  rw [← Real.rpow_mul ha, mul_one_div_cancel hp, Real.rpow_one]

private lemma log_max_one_eq_max_zero {x : ℝ} (hx : 0 ≤ x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  by_cases h1 : x ≤ 1
  · rw [max_eq_left h1, Real.log_one, max_eq_left (Real.log_nonpos hx h1)]
  · push Not at h1; rw [max_eq_right h1.le, max_eq_right (Real.log_nonneg h1.le)]

/-! ### Theorem 4.1: Endpoint Interpolation for $M_\alpha$ on $\mathbb{Z}$ -/

/-- **Theorem 4.1** (`main.tex:589-598`): let $0 < \alpha < 1$, $q_0 > 1$ with
$1/q_0 = 1 - \alpha$, and $\omega \in \mathcal{A}(1, q_0)(\mathbb{Z})$. Then there exist
$q_1 > q_0$ and $1 < p_1 < 1/\alpha$ with $1/q_1 = 1/p_1 - \alpha$ and
$\omega \in \mathcal{A}(p_1, q_1)(\mathbb{Z})$ such that for every $t \in [0, 1)$, setting
$1/p = t + (1 - t)/p_1$ and $1/q = t/q_0 + (1 - t)/q_1$, there exists $C > 0$ such that
$M_\alpha x$ is finite everywhere and
$\|M_\alpha x\|_{\ell^q_{\omega^q}(\mathbb{Z})} \le C \|x\|_{\ell^p_{\omega^p}(\mathbb{Z})}$
for all $x \in \ell^p_{\omega^p}(\mathbb{Z})$. -/
theorem theorem_4_1_discreteFractionalMaximal_interp
    {α q₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq₀ : 1 / q₀ = 1 - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteA1q q₀ ω) :
    ∃ (p₁ q₁ : ℝ),
      1 < p₁ ∧ p₁ < 1 / α ∧ q₀ < q₁ ∧ 1 / q₁ = 1 / p₁ - α ∧
      IsDiscreteApq p₁ q₁ ω ∧
      ∀ {t p q : ℝ}, 0 ≤ t → t < 1 →
        1 / p = t + (1 - t) / p₁ → 1 / q = t / q₀ + (1 - t) / q₁ →
        ∃ C > 0, ∀ x : ℤ → ℝ,
          Summable (fun k ↦ |x k| ^ p * (ω k) ^ p) →
          (∀ m : ℤ, discreteIntFractionalMaximalENorm α x m < ⊤) ∧
          Summable (fun k ↦ |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q) ∧
            (∑' k : ℤ, |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q) ^ (1 / q) ≤
              C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p) := by
  obtain ⟨p₁, q₁, hp₁_gt, hp₁_lt, hq₁_gt, h1q₁, hApq⟩ := hA.exists_interp_apq hα0 hα1 hq₀
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁_gt
  have hp₁_inv_lt : 1 / p₁ < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp₁_gt
  have hp₁_inv_gt : α < 1 / p₁ :=
    (lt_div_iff₀ hp₁0).mpr (by rwa [lt_div_iff₀ hα0, mul_comm] at hp₁_lt)
  refine ⟨p₁, q₁, hp₁_gt, hp₁_lt, hq₁_gt, h1q₁,
    hApq (le_refl 0) zero_lt_one (by simp) (by simp), fun {t p q} ht0 ht1 h1p h1q ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1p_lt : 1 / p < 1 := by
    have := mul_lt_mul_of_pos_left hp₁_inv_lt h1t
    linarith [show 1 / p = t + (1 - t) * (1 / p₁) by rw [h1p]; ring]
  have h1p_gt : α < 1 / p := by
    have := mul_le_mul_of_nonneg_left hα1.le ht0
    have := mul_lt_mul_of_pos_left hp₁_inv_gt h1t
    linarith [show α = t * α + (1 - t) * α by ring,
      show 1 / p = t * 1 + (1 - t) * (1 / p₁) by rw [h1p]; ring]
  have hp_pos : 0 < p := one_div_pos.mp (hα0.trans h1p_gt)
  have hp1 : 1 < p := by
    rw [← one_div_one_div p]; exact one_lt_one_div (hα0.trans h1p_gt) h1p_lt
  have hpα : p < 1 / α := by
    rw [lt_div_iff₀ hα0, mul_comm, ← lt_div_iff₀ hp_pos]; exact h1p_gt
  have hq : 1 / q = 1 / p - α := by
    rw [h1q, div_eq_mul_inv, ← one_div, hq₀, div_eq_mul_inv, ← one_div, h1q₁, h1p]; ring
  obtain ⟨C, hC0, hC⟩ :=
    (theorem_1_3_discreteFractionalMaximal_strong_iff hα0 hα1 hp1 hpα hq hω).mp
      (hApq ht0 ht1 h1p h1q)
  exact ⟨C, hC0, fun x hx ↦ hC x hx⟩

/-! ### Theorem 4.3: Local $L \log^+ L$ Bound for $M_\alpha$ and $I_\alpha$ -/

private lemma pairwiseDisjoint_dyadic_slices
    (I : Finset ℕ) (S : Finset ℤ) (g : ℤ → ℝ) (lam0 : ℝ) (hlam0 : 0 ≤ lam0) :
    (↑I : Set ℕ).PairwiseDisjoint
      (fun j ↦ S.filter (fun k ↦ (2 : ℝ) ^ j * lam0 < g k ∧ g k ≤ (2 : ℝ) ^ (j + 1) * lam0)) :=
  fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro k hki hkj
    have h1 := (Finset.mem_filter.mp hki).2; have h2 := (Finset.mem_filter.mp hkj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
      have := mul_le_mul_of_nonneg_right this hlam0
      linarith
    · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
      have := mul_le_mul_of_nonneg_right this hlam0
      linarith

private lemma dyadic_level_cover {S : Finset ℤ} {h : ℤ → ℝ} {lam0 : ℝ} :
    ∀ (N : ℕ) {k : ℤ}, k ∈ S → h k ≤ (2 : ℝ) ^ N * lam0 →
      k ∈ S.filter (fun k ↦ h k ≤ lam0) ∪
        (Finset.range N).biUnion (fun j ↦
          S.filter (fun k ↦ (2 : ℝ) ^ j * lam0 < h k ∧ h k ≤ (2 : ℝ) ^ (j + 1) * lam0)) := by
  intro N; induction N with
  | zero =>
    intro k hk hle; simp only [pow_zero, one_mul] at hle
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hle⟩)
  | succ N ih =>
    intro k hk hle
    by_cases hleN : h k ≤ (2 : ℝ) ^ N * lam0
    · rcases Finset.mem_union.mp (ih hk hleN) with h0 | hU
      · exact Finset.mem_union_left _ h0
      · rcases Finset.mem_biUnion.mp hU with ⟨j, hjN, hkj⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hjN)), hkj⟩)
    · push Not at hleN
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), Finset.mem_filter.mpr ⟨hk, hleN, hle⟩⟩)

private lemma sum_rpow_weight_le_of_weak_and_linfty
    {q A B L : ℝ} (hq1 : 1 < q) (hA0 : 0 ≤ A) (hB : 0 < B) (hL : 0 < L)
    {S : Finset ℤ} {v h : ℤ → ℝ}
    (hv_nonneg : ∀ k ∈ S, 0 ≤ v k) (hv_sum : ∑ k ∈ S, v k = B)
    (hh_nonneg : ∀ k ∈ S, 0 ≤ h k) (hh_le : ∀ k ∈ S, h k ≤ L)
    (hweak : ∀ t : ℝ, 0 < t → ∑ k ∈ S.filter (fun k ↦ t < h k), v k ≤ A / t ^ q) :
    ∑ k ∈ S, (h k) ^ q * v k ≤
      A + (2 : ℝ) ^ q * A *
        (1 + max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q)))) / Real.log 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  rcases eq_or_lt_of_le hA0 with rfl | hA_pos
  · have hsum0 : ∑ k ∈ S, (h k) ^ q * v k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rcases eq_or_lt_of_le (hh_nonneg k hk) with hk0 | hkpos
      · simp [← hk0, Real.zero_rpow hq0.ne']
      · have hhalf : h k / 2 < h k := half_lt_self hkpos
        have hk_mem : k ∈ S.filter (fun j ↦ h k / 2 < h j) :=
          Finset.mem_filter.mpr ⟨hk, hhalf⟩
        have hvk_le := Finset.single_le_sum
          (fun j hj ↦ hv_nonneg j (Finset.mem_filter.mp hj).1) hk_mem
        have hvk0 : v k = 0 :=
          le_antisymm (hvk_le.trans (by simpa using hweak _ (half_pos hkpos))) (hv_nonneg k hk)
        simp [hvk0]
    simp [hsum0]
  · set lam0 : ℝ := (A / B) ^ (1 / q)
    have hlam0_pos : 0 < lam0 := Real.rpow_pos_of_pos (div_pos hA_pos hB) _
    have hlam0_pow : lam0 ^ q = A / B := rpow_one_div_rpow (div_nonneg hA_pos.le hB.le) hq0.ne'
    set ratio : ℝ := max 1 (L / lam0)
    have hratio_ge1 : 1 ≤ ratio := le_max_left 1 _
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    set M : ℕ := Nat.floor (Real.log ratio / Real.log 2)
    have hpow2_gt : ratio < (2 : ℝ) ^ (M + 1) := by
      have h1 : Real.log ratio < ((M + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_add, Nat.cast_one]; exact (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
      rw [← Real.log_pow] at h1
      exact (Real.log_lt_log_iff (zero_lt_one.trans_le hratio_ge1) (by positivity)).mp h1
    have hM_bound : (M : ℝ) + 1 ≤
        (1 + max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q)))) / Real.log 2 := by
      have hfl : (M : ℝ) ≤ Real.log ratio / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le)
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have hlog_ratio : Real.log ratio = max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q))) := by
        have harg_eq : L / lam0 = L * B ^ (1 / q) / A ^ (1 / q) := by
          dsimp [lam0]; rw [Real.div_rpow hA_pos.le hB.le]
          field_simp [(Real.rpow_pos_of_pos hA_pos _).ne', (Real.rpow_pos_of_pos hB _).ne']
        dsimp [ratio]; rw [harg_eq]; exact log_max_one_eq_max_zero (by positivity)
      calc (M : ℝ) + 1 ≤ Real.log ratio / Real.log 2 + 1 := by linarith
        _ = (Real.log 2 + Real.log ratio) / Real.log 2 := by field_simp [hlog2_pos.ne']; ring
        _ ≤ (1 + max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q)))) / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    let S0 : Finset ℤ := S.filter (fun k ↦ h k ≤ lam0)
    let Sj : ℕ → Finset ℤ :=
      fun j ↦ S.filter (fun k ↦ (2 : ℝ) ^ j * lam0 < h k ∧ h k ≤ (2 : ℝ) ^ (j + 1) * lam0)
    have hS_sub : S ⊆ S0 ∪ (Finset.range (M + 1)).biUnion Sj := fun k hk ↦
      dyadic_level_cover (M + 1) hk ((hh_le k hk).trans
        (((div_le_iff₀ hlam0_pos).mp (le_max_right 1 _)).trans
          (mul_le_mul_of_nonneg_right hpow2_gt.le hlam0_pos.le)))
    have hdisj_S0 : Disjoint S0 ((Finset.range (M + 1)).biUnion Sj) :=
      Finset.disjoint_left.mpr fun k hk0 hkU ↦ by
        rcases Finset.mem_biUnion.mp hkU with ⟨j, _, hkj⟩
        have h1 := (Finset.mem_filter.mp hk0).2; have h2 := (Finset.mem_filter.mp hkj).2.1
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two; nlinarith
    have hS_decomp : ∑ k ∈ S, (h k) ^ q * v k ≤
        (∑ k ∈ S0, (h k) ^ q * v k) + ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Sj j, (h k) ^ q * v k := by
      rw [← Finset.sum_biUnion (pairwiseDisjoint_dyadic_slices _ S h lam0 hlam0_pos.le),
        ← Finset.sum_union hdisj_S0]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k hk _ ↦ by
        rcases Finset.mem_union.mp hk with hk0 | hkU
        · have hkS := (Finset.mem_filter.mp hk0).1
          exact mul_nonneg (Real.rpow_nonneg (hh_nonneg k hkS) _) (hv_nonneg k hkS)
        · rcases Finset.mem_biUnion.mp hkU with ⟨j, _, hkj⟩
          have hkS := (Finset.mem_filter.mp hkj).1
          exact mul_nonneg (Real.rpow_nonneg (hh_nonneg k hkS) _) (hv_nonneg k hkS)
    have hS0_le : ∑ k ∈ S0, (h k) ^ q * v k ≤ A := calc
      ∑ k ∈ S0, (h k) ^ q * v k ≤ ∑ k ∈ S0, (A / B) * v k := Finset.sum_le_sum fun k hk ↦ by
          have hm := Finset.mem_filter.mp hk
          exact mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow (hh_nonneg k hm.1) hm.2 hq0.le).trans_eq hlam0_pow)
            (hv_nonneg k hm.1)
      _ = (A / B) * ∑ k ∈ S0, v k := (Finset.mul_sum _ _ _).symm
      _ ≤ (A / B) * ∑ k ∈ S, v k := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (Finset.mem_filter.mp hk).1)
            fun k hk _ ↦ hv_nonneg k hk) (div_nonneg hA_pos.le hB.le)
      _ = A := by rw [hv_sum, div_mul_cancel₀ _ hB.ne']
    have hSj_le : ∀ j ∈ Finset.range (M + 1),
        ∑ k ∈ Sj j, (h k) ^ q * v k ≤ (2 : ℝ) ^ q * A := by
      intro j _
      set tj : ℝ := (2 : ℝ) ^ j * lam0
      have htj_pos : 0 < tj := by dsimp [tj]; positivity
      calc ∑ k ∈ Sj j, (h k) ^ q * v k ≤ ∑ k ∈ Sj j, ((2 : ℝ) ^ q * tj ^ q) * v k :=
            Finset.sum_le_sum fun k hk ↦ by
              have hm := Finset.mem_filter.mp hk
              have hup : h k ≤ 2 * tj := by
                dsimp [tj]
                linarith [hm.2.2,
                  show (2 : ℝ) ^ (j + 1) * lam0 = 2 * ((2 : ℝ) ^ j * lam0) by ring]
              exact mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow (hh_nonneg k hm.1) hup hq0.le).trans_eq
                  (Real.mul_rpow zero_le_two htj_pos.le))
                (hv_nonneg k hm.1)
        _ = ((2 : ℝ) ^ q * tj ^ q) * ∑ k ∈ Sj j, v k := (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 : ℝ) ^ q * tj ^ q) * ∑ k ∈ S.filter (fun k ↦ tj < h k), v k :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.1⟩)
              fun k hk _ ↦ hv_nonneg k (Finset.mem_filter.mp hk).1) (by positivity)
        _ ≤ ((2 : ℝ) ^ q * tj ^ q) * (A / tj ^ q) :=
            mul_le_mul_of_nonneg_left (hweak tj htj_pos) (by positivity)
        _ = (2 : ℝ) ^ q * A := by
            rw [mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos htj_pos q).ne']
    have hsum_Sj : ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Sj j, (h k) ^ q * v k ≤
        (2 : ℝ) ^ q * A *
          (1 + max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q)))) / Real.log 2 := calc
      ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Sj j, (h k) ^ q * v k ≤
          ∑ _j ∈ Finset.range (M + 1), ((2 : ℝ) ^ q * A) := Finset.sum_le_sum hSj_le
      _ = ((M : ℝ) + 1) * ((2 : ℝ) ^ q * A) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ((1 + max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q)))) / Real.log 2) *
            ((2 : ℝ) ^ q * A) := mul_le_mul_of_nonneg_right hM_bound (by positivity)
      _ = (2 : ℝ) ^ q * A *
            (1 + max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q)))) / Real.log 2 := by
          ring
    linarith

private lemma discreteIntFractionalMaximal_indicator_weight_le
    {α q C₁q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / q = 1 - α) (hC₁q : 0 < C₁q)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (hA1q : ∀ (m : ℤ) (N : ℕ) (k : ℤ), k ∈ discreteSymmInterval m N →
      ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ q) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / q) * (ω k)⁻¹ ≤ C₁q)
    (F : Finset ℤ) (k : ℤ) :
    discreteIntFractionalMaximal α (fun j ↦ if j ∈ F then (ω j) ^ (q * α) else 0) k ≤
      C₁q * (∑ j ∈ F, (ω j) ^ q) ^ α := by
  have hq0 : 0 < q := one_div_pos.mp (hq ▸ sub_pos.mpr hα1)
  have hq_mul : q * (1 - α) = 1 := by rw [← hq, mul_one_div_cancel hq0.ne']
  rw [discreteIntFractionalMaximal_def, discreteIntFractionalMaximalENorm_def]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁q.le (Real.rpow_nonneg
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _) _))
    (iSup_le fun N' ↦ ENNReal.ofReal_le_ofReal ?_)
  let I : Finset ℤ := discreteSymmInterval k N'
  let vI : ℝ := ∑ i ∈ I, (ω i) ^ q; let vF : ℝ := ∑ j ∈ F, (ω j) ^ q
  have hvI_pos : 0 < vI :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hω.pos i) _)
      (discreteSymmInterval_nonempty k N')
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty k N').card_pos
  have hpt_j : ∀ j ∈ I, |(if j ∈ F then (ω j) ^ (q * α) else 0)| ≤
      C₁q * ((I.card : ℝ) / vI) ^ (1 - α) * (if j ∈ F then (ω j) ^ q else 0) := fun j hj ↦ by
    split_ifs with hjF
    · rw [abs_of_nonneg (Real.rpow_nonneg (hω.nonneg j) _)]
      have hinv_le : (ω j)⁻¹ ≤ C₁q * ((I.card : ℝ) / vI) ^ (1 - α) := by
        have h1 := (le_div_iff₀' (Real.rpow_pos_of_pos (div_pos hvI_pos hcard_pos) _)).mpr
          (hA1q k N' j hj)
        rwa [div_eq_mul_inv, hq, ← Real.inv_rpow (div_nonneg hvI_pos.le hcard_pos.le),
          inv_div] at h1
      rw [show (ω j) ^ (q * α) = (ω j)⁻¹ * (ω j) ^ q by
        rw [show q * α = -1 + q by linarith, Real.rpow_add (hω.pos j), Real.rpow_neg_one]]
      exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (hω.nonneg j) _)
    · simp
  let A : ℝ := ∑ j ∈ I, (if j ∈ F then (ω j) ^ q else 0)
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [Real.rpow_nonneg (hω.nonneg j) _, le_rfl]
  have hA_le_vI : A ≤ vI :=
    Finset.sum_le_sum fun j _ ↦ by split_ifs; exacts [le_rfl, Real.rpow_nonneg (hω.nonneg j) _]
  have hA_le_vF : A ≤ vF := by
    rw [show A = ∑ j ∈ I.filter (fun j ↦ j ∈ F), (ω j) ^ q by dsimp [A]; rw [Finset.sum_filter]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      fun j _ _ ↦ Real.rpow_nonneg (hω.nonneg j) _
  have hA_interp : A ≤ vI ^ (1 - α) * vF ^ α := by
    rcases eq_or_lt_of_le hA_nonneg with hA0 | hApos
    · rw [← hA0]; exact mul_nonneg (Real.rpow_nonneg hvI_pos.le _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _) _)
    · calc A = A ^ (1 - α) * A ^ α := by rw [← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
        _ ≤ vI ^ (1 - α) * vF ^ α := mul_le_mul
            (Real.rpow_le_rpow hA_nonneg hA_le_vI (sub_nonneg.mpr hα1.le))
            (Real.rpow_le_rpow hA_nonneg hA_le_vF hα0.le)
            (Real.rpow_nonneg hA_nonneg _) (Real.rpow_nonneg hvI_pos.le _)
  calc (∑ j ∈ I, |if j ∈ F then (ω j) ^ (q * α) else 0|) / (I.card : ℝ) ^ (1 - α)
      ≤ (C₁q * ((I.card : ℝ) / vI) ^ (1 - α) * A) / (I.card : ℝ) ^ (1 - α) := by
        rw [Finset.mul_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_j) (Real.rpow_nonneg hcard_pos.le _)
    _ = C₁q * (A / vI ^ (1 - α)) := by
        rw [Real.div_rpow hcard_pos.le hvI_pos.le]
        field_simp [(Real.rpow_pos_of_pos hcard_pos _).ne', (Real.rpow_pos_of_pos hvI_pos _).ne']
    _ ≤ C₁q * vF ^ α :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀' (Real.rpow_pos_of_pos hvI_pos _)).mpr hA_interp)
          hC₁q.le

private lemma discreteIntFractionalMaximal_indicator_Lp_le
    {α q C₁q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / q = 1 - α) (hC₁q0 : 0 < C₁q)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteA1q q ω)
    (hA1q : ∀ (m : ℤ) (N : ℕ) (k : ℤ), k ∈ discreteSymmInterval m N →
      ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ q) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / q) * (ω k)⁻¹ ≤ C₁q) :
    ∃ C_shell > 0, ∀ (S F : Finset ℤ), F ⊆ S → (∑ k ∈ S, (ω k) ^ q) > 0 →
      (∑ k ∈ S, (discreteIntFractionalMaximal α
          (fun j ↦ if j ∈ F then (ω j) ^ (q * α) else 0) k) ^ q * (ω k) ^ q) ^ (1 / q) ≤
        C_shell * (∑ j ∈ F, (ω j) ^ q) *
          (1 + max 0 (Real.log ((∑ k ∈ S, (ω k) ^ q) / ∑ j ∈ F, (ω j) ^ q))) ^ (1 / q) := by
  have hq0 : 0 < q := one_div_pos.mp (hq ▸ sub_pos.mpr hα1)
  have hq1 : 1 < q := by
    have hdiff : 1 / q < 1 := by linarith
    simpa only [one_div_one_div] using one_lt_one_div (one_div_pos.mpr hq0) hdiff
  have hq_mul : q * (1 - α) = 1 := by rw [← hq, mul_one_div_cancel hq0.ne']
  let Cw : ℝ := 2 * discreteA1qNorm q ω + 1
  have hCw0 : 0 < Cw := by
    have : 0 ≤ discreteA1qNorm q ω := by rw [discreteA1qNorm_def]; exact ENNReal.toReal_nonneg
    dsimp [Cw]; linarith
  let v : ℤ → ℝ := fun k ↦ (ω k) ^ q
  have hv_pos : ∀ k, 0 < v k := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) q
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦ (hv_pos k).le
  let C_ratio : ℝ := max 1 (C₁q / Cw)
  have hC_ratio_ge1 : 1 ≤ C_ratio := le_max_left 1 _
  have hC_ratio_pos : 0 < C_ratio := zero_lt_one.trans_le hC_ratio_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K_shell : ℝ := Cw ^ q + (2 : ℝ) ^ q * Cw ^ q * (1 + Real.log C_ratio) / Real.log 2 + 1
  have hK_shell_pos : 0 < K_shell := by
    have : 0 ≤ Real.log C_ratio := Real.log_nonneg hC_ratio_ge1; dsimp [K_shell]; positivity
  refine ⟨K_shell ^ (1 / q), Real.rpow_pos_of_pos hK_shell_pos _, fun S F _ hvS_pos ↦ ?_⟩
  let h : ℤ → ℝ := fun k ↦
    discreteIntFractionalMaximal α (fun j ↦ if j ∈ F then (ω j) ^ (q * α) else 0) k
  have hh_nonneg : ∀ k, 0 ≤ h k := fun k ↦ discreteIntFractionalMaximal_nonneg α _ k
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hv_nonneg j : 0 ≤ ∑ j ∈ F, v j) with
    hvF0 | hvF_pos
  · have hF_empty : F = ∅ := by
      by_contra hne; obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      linarith [lt_of_lt_of_le (hv_pos j₀) (Finset.single_le_sum (fun j _ ↦ hv_nonneg j) hj₀)]
    have hsum0 : ∑ k ∈ S, (h k) ^ q * v k = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hh0 : h k = 0 := by
        change discreteIntFractionalMaximal α (fun j ↦ if j ∈ F then (ω j) ^ (q * α) else 0) k = 0
        simp only [hF_empty, Finset.notMem_empty, ↓reduceIte]
        exact discreteIntFractionalMaximal_zero α k
      simp [hh0, Real.zero_rpow hq0.ne']
    rw [hsum0, Real.zero_rpow (one_div_ne_zero hq0.ne'), ← hvF0]; simp
  · set A : ℝ := (Cw * ∑ j ∈ F, v j) ^ q; set B : ℝ := ∑ k ∈ S, v k
    set L : ℝ := C₁q * (∑ j ∈ F, v j) ^ α
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hweak_F : ∀ t : ℝ, 0 < t → ∑ k ∈ S.filter (fun k ↦ t < h k), v k ≤ A / t ^ q := by
      intro t ht; let y : ℤ → ℝ := fun j ↦ if j ∈ F then (ω j) ^ (q * α) else 0
      have hy_summ : Summable (fun j ↦ |y j| * ω j) :=
        summable_of_ne_finset_zero (s := F) fun j hj ↦ by simp [y, hj]
      have hy_tsum : ∑' j : ℤ, |y j| * ω j = ∑ j ∈ F, v j := by
        rw [tsum_eq_sum (s := F) fun j hj ↦ by simp [y, hj]]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; dsimp [y, v]
        rw [ite_eq_left hj, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg j) _),
          ← Real.rpow_add_one (hω.pos j).ne']
        congr 1; linarith [hq_mul]
      have hw : ENNReal.ofReal t *
          (discreteWeightMeasure fun k ↦ (ω k) ^ q)
            {k : ℤ | ENNReal.ofReal t < discreteIntFractionalMaximalENorm α y k} ^ (1 / q) ≤
          ENNReal.ofReal (Cw * ∑ j ∈ F, v j) :=
        (discreteIntFractionalMaximal_weak_one_q hα0 hα1 hq hω hA hy_summ ht).trans
          (ENNReal.ofReal_le_ofReal (by
            rw [hy_tsum]; exact mul_le_mul_of_nonneg_right (by dsimp [Cw]; linarith) hvF_pos.le))
      have hm_mono : discreteWeightMeasure (fun k ↦ (ω k) ^ q) ↑(S.filter (fun k ↦ t < h k)) ≤
          discreteWeightMeasure (fun k ↦ (ω k) ^ q)
            {k : ℤ | ENNReal.ofReal t < discreteIntFractionalMaximalENorm α y k} :=
        measure_mono fun k hk ↦ by
          have hmem : t < (discreteIntFractionalMaximalENorm α y k).toReal := by
            simpa [h, y, discreteIntFractionalMaximal_def] using
              (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
          have hne_top : discreteIntFractionalMaximalENorm α y k ≠ ⊤ := fun htop ↦ by
            rw [htop, ENNReal.toReal_top] at hmem; linarith
          exact (ENNReal.ofReal_lt_iff_lt_toReal ht.le hne_top).mpr hmem
      rw [discreteWeightMeasure_coe_finset (fun k _ ↦ hv_nonneg k)] at hm_mono
      have h1 :=
        (mul_le_mul_right (ENNReal.rpow_le_rpow hm_mono (one_div_nonneg.mpr hq0.le)) _).trans hw
      rw [discreteWeightSum_def] at h1
      dsimp only [v] at h1
      have hsum_nonneg : 0 ≤ ∑ k ∈ S.filter (fun k ↦ t < h k), (ω k) ^ q :=
        Finset.sum_nonneg fun k _ ↦ hv_nonneg k
      rw [ENNReal.ofReal_rpow_of_nonneg hsum_nonneg (one_div_nonneg.mpr hq0.le),
        ← ENNReal.ofReal_mul ht.le] at h1
      have hprod_nn : 0 ≤ t * (∑ k ∈ S.filter (fun k ↦ t < h k), (ω k) ^ q) ^ (1 / q) :=
        mul_nonneg ht.le (Real.rpow_nonneg hsum_nonneg _)
      have hp := Real.rpow_le_rpow hprod_nn
        ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCw0.le hvF_pos.le)).mp h1) hq0.le
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hsum_nonneg _),
        rpow_one_div_rpow hsum_nonneg hq0.ne'] at hp
      exact (le_div_iff₀' (Real.rpow_pos_of_pos ht q)).mpr hp
    have hquad := sum_rpow_weight_le_of_weak_and_linfty hq1 hA_pos.le hvS_pos hL_pos
      (fun k _ ↦ hv_nonneg k) rfl (fun k _ ↦ hh_nonneg k)
      (fun k _ ↦ discreteIntFractionalMaximal_indicator_weight_le hα0 hα1 hq hC₁q0 hω hA1q F k)
      hweak_F
    have hlog_bound : max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q))) ≤
        Real.log C_ratio + max 0 (Real.log (B / ∑ j ∈ F, v j)) := by
      have hA_rpow : A ^ (1 / q) = Cw * ∑ j ∈ F, v j :=
        rpow_rpow_one_div (mul_nonneg hCw0.le hvF_pos.le) hq0.ne'
      have harg_eq : L * B ^ (1 / q) / A ^ (1 / q) =
          (C₁q / Cw) * (B / ∑ j ∈ F, v j) ^ (1 - α) := by
        dsimp [L]; rw [hA_rpow, hq, Real.div_rpow hvS_pos.le hvF_pos.le]
        have h1 : (∑ j ∈ F, v j) ^ α / ∑ j ∈ F, v j = ((∑ j ∈ F, v j) ^ (1 - α))⁻¹ := by
          have hs_eq : ∑ j ∈ F, v j = (∑ j ∈ F, v j) ^ (1 - α) * (∑ j ∈ F, v j) ^ α := by
            rw [← Real.rpow_add hvF_pos, sub_add_cancel, Real.rpow_one]
          conv_lhs => rhs; rw [hs_eq]
          have ha_ne : (∑ j ∈ F, v j) ^ α ≠ 0 := (Real.rpow_pos_of_pos hvF_pos α).ne'
          have hb_ne : (∑ j ∈ F, v j) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hvF_pos (1 - α)).ne'
          field_simp [ha_ne, hb_ne]
        calc C₁q * (∑ j ∈ F, v j) ^ α * B ^ (1 - α) / (Cw * ∑ j ∈ F, v j)
            = (C₁q / Cw) * ((∑ j ∈ F, v j) ^ α / ∑ j ∈ F, v j) * B ^ (1 - α) := by ring
          _ = (C₁q / Cw) * ((∑ j ∈ F, v j) ^ (1 - α))⁻¹ * B ^ (1 - α) := by rw [h1]
          _ = (C₁q / Cw) * (B ^ (1 - α) / (∑ i ∈ F, v i) ^ (1 - α)) := by ring
      have hle_ratio : L * B ^ (1 / q) / A ^ (1 / q) ≤ C_ratio * max 1 (B / ∑ j ∈ F, v j) := by
        rw [harg_eq]
        have hr2 : (B / ∑ j ∈ F, v j) ^ (1 - α) ≤ max 1 (B / ∑ j ∈ F, v j) :=
          (Real.rpow_le_rpow (div_nonneg hvS_pos.le hvF_pos.le) (le_max_right 1 _)
            (sub_nonneg.mpr hα1.le)).trans
            ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) (by linarith)).trans_eq
              (Real.rpow_one _))
        exact mul_le_mul (le_max_right 1 _) hr2
          (Real.rpow_nonneg (div_nonneg hvS_pos.le hvF_pos.le) _) hC_ratio_pos.le
      have hmax_pos : 0 < max 1 (B / ∑ j ∈ F, v j) := zero_lt_one.trans_le (le_max_left 1 _)
      have hlog_le := (Real.log_le_log_iff (by rw [harg_eq]; positivity)
        (mul_pos hC_ratio_pos hmax_pos)).mpr hle_ratio
      rw [Real.log_mul hC_ratio_pos.ne' hmax_pos.ne',
        log_max_one_eq_max_zero (div_nonneg hvS_pos.le hvF_pos.le)] at hlog_le
      exact max_le (add_nonneg (Real.log_nonneg hC_ratio_ge1) (le_max_left _ _)) hlog_le
    have hquad2 : ∑ k ∈ S, (h k) ^ q * v k ≤
        K_shell * (∑ j ∈ F, v j) ^ q * (1 + max 0 (Real.log (B / ∑ j ∈ F, v j))) := by
      have hA_eq : A = Cw ^ q * (∑ j ∈ F, v j) ^ q := Real.mul_rpow hCw0.le hvF_pos.le
      have hlog_ge1 : 1 ≤ 1 + max 0 (Real.log (B / ∑ j ∈ F, v j)) :=
        le_add_of_nonneg_right (le_max_left _ _)
      have hnum : 1 + max 0 (Real.log (L * B ^ (1 / q) / A ^ (1 / q))) ≤
          (1 + Real.log C_ratio) * (1 + max 0 (Real.log (B / ∑ j ∈ F, v j))) := by
        have hcr : 0 ≤ Real.log C_ratio := Real.log_nonneg hC_ratio_ge1
        nlinarith [le_max_left (0 : ℝ) (Real.log (B / ∑ j ∈ F, v j))]
      calc ∑ k ∈ S, (h k) ^ q * v k ≤ A * (1 + max 0 (Real.log (B / ∑ j ∈ F, v j))) +
              (2 : ℝ) ^ q * A *
                ((1 + Real.log C_ratio) * (1 + max 0 (Real.log (B / ∑ j ∈ F, v j)))) /
                Real.log 2 :=
            hquad.trans (add_le_add (le_mul_of_one_le_right hA_pos.le hlog_ge1)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
                hlog2_pos.le))
        _ = (Cw ^ q + (2 : ℝ) ^ q * Cw ^ q * (1 + Real.log C_ratio) / Real.log 2) *
              (∑ j ∈ F, v j) ^ q * (1 + max 0 (Real.log (B / ∑ j ∈ F, v j))) := by
            rw [hA_eq]; ring
        _ ≤ K_shell * (∑ j ∈ F, v j) ^ q * (1 + max 0 (Real.log (B / ∑ j ∈ F, v j))) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            dsimp [K_shell]; linarith
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hh_nonneg k) _) (hv_nonneg k))
      hquad2 (one_div_nonneg.mpr hq0.le)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hK_shell_pos.le (by positivity), rpow_rpow_one_div hvF_pos.le hq0.ne'] at hrpow

private lemma discreteIntFractionalMaximal_finset_minkowski
    {α q : ℝ} (hα1 : α < 1) (hq1 : 1 < q) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (S : Finset ℤ) (x y0 : ℤ → ℝ) (yn : ℕ → ℤ → ℝ) (Nmax : ℕ)
    (hy0_summ : Summable (fun j ↦ |y0 j|)) (hyn_summ : ∀ n, Summable (fun j ↦ |yn n j|))
    (hx_pt : ∀ k : ℤ, |x k| ≤ |y0 k| + ∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) * |yn n k|) :
    (∑ k ∈ S, |discreteIntFractionalMaximal α x k * ω k| ^ q) ^ (1 / q) ≤
      (∑ k ∈ S, (discreteIntFractionalMaximal α y0 k) ^ q * (ω k) ^ q) ^ (1 / q) +
        ∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) *
          (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * (ω k) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hM_pt : ∀ k : ℤ,
      discreteIntFractionalMaximal α x k ≤
        discreteIntFractionalMaximal α y0 k +
          ∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) * discreteIntFractionalMaximal α (yn n) k :=
      fun k ↦ by
    have habs_enorm : ∀ f : ℤ → ℝ, discreteIntFractionalMaximalENorm α (fun j ↦ |f j|) k =
        discreteIntFractionalMaximalENorm α f k := fun f ↦
      le_antisymm (discreteIntFractionalMaximalENorm_mono_abs (fun _ ↦ by simp) k)
        (discreteIntFractionalMaximalENorm_mono_abs (fun _ ↦ by simp) k)
    have hsum_enorm : ∀ F : Finset ℕ,
        discreteIntFractionalMaximalENorm α (fun j ↦ ∑ n ∈ F, (2 : ℝ) ^ (n + 1) * |yn n j|) k ≤
          ∑ n ∈ F,
            ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * discreteIntFractionalMaximalENorm α (yn n) k := by
      intro F; induction F using Finset.induction_on with
      | empty => exact (discreteIntFractionalMaximalENorm_zero α k).le
      | insert a F ha ih =>
        simp only [Finset.sum_insert ha]
        have hsmul : discreteIntFractionalMaximalENorm α (fun j ↦ (2 : ℝ) ^ (a + 1) * |yn a j|) k =
            ENNReal.ofReal ((2 : ℝ) ^ (a + 1)) * discreteIntFractionalMaximalENorm α (yn a) k := by
          rw [show (fun j ↦ (2 : ℝ) ^ (a + 1) * |yn a j|) = ((2 : ℝ) ^ (a + 1)) • (fun j ↦ |yn a j|)
              by ext j; simp,
            discreteIntFractionalMaximalENorm_smul, abs_of_nonneg (by positivity), habs_enorm]
        exact (discreteIntFractionalMaximalENorm_add_le α _ _ k).trans (add_le_add hsmul.le ih)
    have hsubadd :
        discreteIntFractionalMaximalENorm α x k ≤
          discreteIntFractionalMaximalENorm α y0 k +
            ∑ n ∈ Finset.range Nmax,
              ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * discreteIntFractionalMaximalENorm α (yn n) k :=
      (discreteIntFractionalMaximalENorm_mono_abs (fun j ↦ (hx_pt j).trans (le_abs_self _)) k).trans
        ((discreteIntFractionalMaximalENorm_add_le α _ _ k).trans
          (add_le_add (habs_enorm y0).le (hsum_enorm _)))
    have hfin_y0 := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le hy0_summ k
    have hfin_yn : ∀ n, discreteIntFractionalMaximalENorm α (yn n) k < ⊤ := fun n ↦
      discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le (hyn_summ n) k
    have hfin_sum : ∑ n ∈ Finset.range Nmax,
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * discreteIntFractionalMaximalENorm α (yn n) k < ⊤ :=
      ENNReal.sum_lt_top.mpr fun n _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin_yn n)
    rw [discreteIntFractionalMaximal_def]
    have htr := (ENNReal.toReal_le_toReal
      (lt_of_le_of_lt hsubadd (ENNReal.add_lt_top.mpr ⟨hfin_y0, hfin_sum⟩)).ne
      (ENNReal.add_lt_top.mpr ⟨hfin_y0, hfin_sum⟩).ne).mpr hsubadd
    rw [ENNReal.toReal_add hfin_y0.ne hfin_sum.ne,
      ENNReal.toReal_sum (fun n _ ↦ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin_yn n)).ne)]
      at htr
    refine htr.trans_eq ?_; simp [discreteIntFractionalMaximal_def, ENNReal.toReal_mul]
  let μS : Measure ℤ := Measure.count.restrict (↑S : Set ℤ)
  have hLp_eq : ∀ f : ℤ → ℝ, (∀ k, 0 ≤ f k) →
      eLpNorm (fun k ↦ f k * ω k) (ENNReal.ofReal q) μS =
        ENNReal.ofReal ((∑ k ∈ S, (f k) ^ q * (ω k) ^ q) ^ (1 / q)) := fun f hf ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_eq_zero.not.mpr (not_le_of_gt hq0))
      ENNReal.ofReal_ne_top (Measurable.of_discrete.aestronglyMeasurable),
      ENNReal.toReal_ofReal hq0.le]
    have hlint : ∫⁻ k, ‖f k * ω k‖ₑ ^ q ∂μS = ENNReal.ofReal (∑ k ∈ S, (f k) ^ q * (ω k) ^ q) := by
      dsimp [μS]; rw [← lintegral_indicator S.measurableSet, lintegral_count,
        tsum_eq_sum (s := S) fun k hk ↦ by simp [hk], ENNReal.ofReal_sum_of_nonneg
          (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hf k) _) (Real.rpow_nonneg (hω.nonneg k) _))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnn := mul_nonneg (hf k) (hω.nonneg k)
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hk), Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
        ENNReal.ofReal_rpow_of_nonneg hnn hq0.le, Real.mul_rpow (hf k) (hω.nonneg k)]
    rw [hlint, ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (hf k) _) (Real.rpow_nonneg (hω.nonneg k) _))
      (one_div_nonneg.mpr hq0.le)]
  have hmono_Lp : eLpNorm (fun k ↦ discreteIntFractionalMaximal α x k * ω k) (ENNReal.ofReal q) μS ≤
      eLpNorm (fun k ↦ discreteIntFractionalMaximal α y0 k * ω k +
        ∑ n ∈ Finset.range Nmax,
          (2 : ℝ) ^ (n + 1) * (discreteIntFractionalMaximal α (yn n) k * ω k))
        (ENNReal.ofReal q) μS := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_eq_zero.not.mpr (not_le_of_gt hq0))
        ENNReal.ofReal_ne_top (Measurable.of_discrete.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_eq_zero.not.mpr (not_le_of_gt hq0))
        ENNReal.ofReal_ne_top (Measurable.of_discrete.aestronglyMeasurable),
      ENNReal.toReal_ofReal hq0.le]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun k ↦ ENNReal.rpow_le_rpow ?_ hq0.le)
      (one_div_nonneg.mpr hq0.le)
    have hsum_rew : ∑ n ∈ Finset.range Nmax,
        (2 : ℝ) ^ (n + 1) * (discreteIntFractionalMaximal α (yn n) k * ω k) =
        (∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) * discreteIntFractionalMaximal α (yn n) k) *
          ω k := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ (mul_assoc _ _ _).symm
    have hnn1 : 0 ≤ discreteIntFractionalMaximal α x k * ω k :=
      mul_nonneg (discreteIntFractionalMaximal_nonneg α x k) (hω.nonneg k)
    have hnn2 : 0 ≤ discreteIntFractionalMaximal α y0 k * ω k +
        (∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) * discreteIntFractionalMaximal α (yn n) k) *
          ω k :=
      add_nonneg (mul_nonneg (discreteIntFractionalMaximal_nonneg α y0 k) (hω.nonneg k))
        (mul_nonneg (Finset.sum_nonneg fun n _ ↦
          mul_nonneg (by positivity) (discreteIntFractionalMaximal_nonneg α (yn n) k))
          (hω.nonneg k))
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn1, hsum_rew,
      abs_of_nonneg hnn2, ← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hM_pt k) (hω.nonneg k))
  have htri : eLpNorm (fun k ↦ discreteIntFractionalMaximal α y0 k * ω k +
      ∑ n ∈ Finset.range Nmax,
        (2 : ℝ) ^ (n + 1) * (discreteIntFractionalMaximal α (yn n) k * ω k))
      (ENNReal.ofReal q) μS ≤
      eLpNorm (fun k ↦ discreteIntFractionalMaximal α y0 k * ω k) (ENNReal.ofReal q) μS +
        ∑ n ∈ Finset.range Nmax, ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
          eLpNorm (fun k ↦ discreteIntFractionalMaximal α (yn n) k * ω k)
            (ENNReal.ofReal q) μS := by
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq1.le)).trans (add_le_add le_rfl ?_)
    have hsum_Lp : ∀ F : Finset ℕ,
        eLpNorm (fun k ↦
            ∑ n ∈ F, (2 : ℝ) ^ (n + 1) * (discreteIntFractionalMaximal α (yn n) k * ω k))
          (ENNReal.ofReal q) μS ≤
          ∑ n ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
            eLpNorm (fun k ↦ discreteIntFractionalMaximal α (yn n) k * ω k)
              (ENNReal.ofReal q) μS := by
      intro F; induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih =>
        simp only [Finset.sum_insert ha]
        refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq1.le)).trans (add_le_add ?_ ih)
        rw [show (fun k ↦ (2 : ℝ) ^ (a + 1) * (discreteIntFractionalMaximal α (yn a) k * ω k)) =
            ((2 : ℝ) ^ (a + 1)) • (fun k ↦ discreteIntFractionalMaximal α (yn a) k * ω k)
            by ext k; simp,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    exact hsum_Lp _
  have hcomb := hmono_Lp.trans htri
  rw [hLp_eq _ (discreteIntFractionalMaximal_nonneg α x),
    hLp_eq _ (discreteIntFractionalMaximal_nonneg α y0)] at hcomb
  have hterm_nn : ∀ n, 0 ≤ (2 : ℝ) ^ (n + 1) *
      (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * (ω k) ^ q) ^ (1 / q) := fun n ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg α (yn n) k) _)
      (Real.rpow_nonneg (hω.nonneg k) _)) _)
  have hy0_nn : 0 ≤ (∑ k ∈ S, (discreteIntFractionalMaximal α y0 k) ^ q * (ω k) ^ q) ^ (1 / q) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg α y0 k) _)
      (Real.rpow_nonneg (hω.nonneg k) _)) _
  have hrhs_eq : (∑ n ∈ Finset.range Nmax, ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
      eLpNorm (fun k ↦ discreteIntFractionalMaximal α (yn n) k * ω k) (ENNReal.ofReal q) μS) =
      ENNReal.ofReal (∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) *
        (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * (ω k) ^ q) ^ (1 / q)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hterm_nn n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hLp_eq _ (discreteIntFractionalMaximal_nonneg α (yn n)), ENNReal.ofReal_mul (by positivity)]
  rw [hrhs_eq, ← ENNReal.ofReal_add hy0_nn (Finset.sum_nonneg fun n _ ↦ hterm_nn n)] at hcomb
  rw [show ∑ k ∈ S, |discreteIntFractionalMaximal α x k * ω k| ^ q =
      ∑ k ∈ S, (discreteIntFractionalMaximal α x k) ^ q * (ω k) ^ q from Finset.sum_congr rfl
    fun k _ ↦ by rw [abs_mul, abs_of_nonneg (discreteIntFractionalMaximal_nonneg α x k),
      abs_of_nonneg (hω.nonneg k),
      Real.mul_rpow (discreteIntFractionalMaximal_nonneg α x k) (hω.nonneg k)]]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hy0_nn
    (Finset.sum_nonneg fun n _ ↦ hterm_nn n))).mp hcomb

private lemma u_mul_one_add_log_rpow_le {q u : ℝ} (hq1 : 1 < q) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u * (1 + Real.log (1 / u)) ^ (1 / q) ≤ (1 + 1 / (q - 1)) ^ (1 / q) * u ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1; have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  have hlog_ge : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu0).mpr hu1)
  have hlog_le : Real.log (1 / u) ≤ ((u ^ (q - 1))⁻¹ - 1) / (q - 1) := by
    rw [show Real.log (1 / u) = Real.log ((1 / u) ^ (q - 1)) / (q - 1) by
      rw [Real.log_rpow (div_pos zero_lt_one hu0), mul_div_cancel_left₀ _ hq_sub.ne'],
      one_div, Real.inv_rpow hu0.le]
    exact div_le_div_of_nonneg_right
      (Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hu0 _))) hq_sub.le
  have huq_pos : 0 < u ^ (q - 1) := Real.rpow_pos_of_pos hu0 _
  have hu_base : u ^ (q - 1) * (1 + Real.log (1 / u)) ≤ 1 + 1 / (q - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le huq_pos.le
    rw [mul_div_assoc', mul_sub, mul_inv_cancel₀ huq_pos.ne', mul_one] at h1
    have h2 : u ^ (q - 1) ≤ 1 := Real.rpow_le_one hu0.le hu1 hq_sub.le
    have h3 : (1 - u ^ (q - 1)) / (q - 1) ≤ 1 / (q - 1) :=
      div_le_div_of_nonneg_right (by linarith) hq_sub.le
    linarith
  have hrew : u * (1 + Real.log (1 / u)) ^ (1 / q) =
      (u ^ (q - 1) * (1 + Real.log (1 / u))) ^ (1 / q) * u ^ (1 / q) := by
    rw [Real.mul_rpow huq_pos.le (by linarith), ← Real.rpow_mul hu0.le, mul_right_comm,
      ← Real.rpow_add hu0, show (q - 1) * (1 / q) + 1 / q = 1 by field_simp [hq0.ne']; ring,
      Real.rpow_one]
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg huq_pos.le (by linarith)) hu_base
    (one_div_nonneg.mpr hq0.le)) (Real.rpow_nonneg hu0.le _)

/-- **Theorem 4.3 (Local $L \log^+ L$ Bound for $M_\alpha$ and $I_\alpha$)**
(`main.tex:620-694`): for $0 < \alpha < 1$, $1/q = 1 - \alpha$,
$\omega \in \mathcal{A}(1, q)(\mathbb{Z})$, and $v = \omega^q$, there exists $C > 0$ (depending on
$\alpha, q, \omega$, independent of $S_{m, N}$ and $x$) such that for every symmetric interval
$S_{m, N}$ and every sequence $x$ supported in $S_{m, N}$, both
$(\sum_{k \in S_{m, N}} |M_\alpha x(k) \omega(k)|^q)^{1/q}$ and
$(\sum_{k \in S_{m, N}} |I_\alpha x(k) \omega(k)|^q)^{1/q}$ are bounded by
$C \bigl(v(S_{m, N}) + \sum_{k \in S_{m, N}} |x(k)| \omega(k) \log^+|x(k) \omega(k)^{1 - q}|\bigr)$.
Note that the finiteness condition on the finite sum over $S_{m, N}$ holds automatically. -/
theorem theorem_4_3_discrete_llogplusl_local
    {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / q = 1 - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteA1q q ω) :
    ∃ C > 0, ∀ (m : ℤ) (N : ℕ) (x : ℤ → ℝ),
      (∀ k, k ∉ discreteSymmInterval m N → x k = 0) →
      (∑ k ∈ discreteSymmInterval m N, |discreteIntFractionalMaximal α x k * ω k| ^ q) ^ (1 / q) ≤
        C * ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ q) +
          ∑ k ∈ discreteSymmInterval m N,
            |x k| * ω k * max 0 (Real.log (|x k| * (ω k) ^ (1 - q)))) ∧
      (∑ k ∈ discreteSymmInterval m N, |discreteIntRieszPotential α x k * ω k| ^ q) ^ (1 / q) ≤
        C * ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ q) +
          ∑ k ∈ discreteSymmInterval m N,
            |x k| * ω k * max 0 (Real.log (|x k| * (ω k) ^ (1 - q)))) := by
  have hq0 : 0 < q := one_div_pos.mp (hq ▸ sub_pos.mpr hα1)
  have hq1 : 1 < q := by
    have hdiff : 1 / q < 1 := by linarith
    simpa only [one_div_one_div] using one_lt_one_div (one_div_pos.mpr hq0) hdiff
  have hq_mul : q * (1 - α) = 1 := by rw [← hq, mul_one_div_cancel hq0.ne']
  obtain ⟨C₁q, hC₁q0, hA1q⟩ := (isDiscreteA1q_iff_symmInterval hq1 hω).mp hA
  obtain ⟨C_shell, hC_shell_pos, hT_ind⟩ :=
    discreteIntFractionalMaximal_indicator_Lp_le hα0 hα1 hq hC₁q0 hω hA hA1q
  obtain ⟨Cgl, hCgl0, hgl⟩ := sum_rpow_discreteIntRieszPotential_le_maximal hα0 hα1 hq0
    ((isDiscreteA1q_iff_rpow hq1 hω).mp hA).isDiscreteAInfty
  let v : ℤ → ℝ := fun k ↦ (ω k) ^ q
  have hv_pos : ∀ k, 0 < v k := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) q
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦ (hv_pos k).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_u : ℝ := (1 + 1 / (q - 1)) ^ (1 / q)
  have hC_u_pos : 0 < C_u := by have : 0 < q - 1 := sub_pos.mpr hq1; dsimp [C_u]; positivity
  let C_log : ℝ := 1 + q * Real.log 3
  have hC_log_pos : 0 < C_log := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num); dsimp [C_log]; positivity
  let C_M : ℝ := C_shell * (C_u + 2 * C_u + 4 * C_log + 6 * C_log / Real.log 2) + 1
  have hC_M_pos : 0 < C_M := by dsimp [C_M]; positivity
  let C_tot : ℝ := max C_M (Cgl ^ (1 / q) * C_M)
  refine ⟨C_tot, lt_of_lt_of_le hC_M_pos (le_max_left _ _), fun m N x hx_supp ↦ ?_⟩
  let S : Finset ℤ := discreteSymmInterval m N
  have hvS_pos : 0 < ∑ k ∈ S, v k :=
    Finset.sum_pos (fun k _ ↦ hv_pos k) (discreteSymmInterval_nonempty m N)
  let g : ℤ → ℝ := fun k ↦ x k * (ω k) ^ (-q * α)
  have hq_exp : -q * α + q = 1 := by linear_combination hq_mul
  have hx_eq_g : ∀ k, x k = g k * (ω k) ^ (q * α) := fun k ↦ by
    dsimp [g]
    rw [mul_assoc, ← Real.rpow_add (hω.pos k), show -q * α + q * α = 0 by ring,
      Real.rpow_zero, mul_one]
  have hgv_eq : ∀ k, |g k| * v k = |x k| * ω k := fun k ↦ by
    dsimp [g, v]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg k) _), mul_assoc,
      ← Real.rpow_add (hω.pos k), hq_exp, Real.rpow_one]
  have hg_abs_eq : ∀ k, |g k| = |x k| * (ω k) ^ (1 - q) := fun k ↦ by
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg k) _)]
    congr 2; linarith [hq_exp]
  let Nmax : ℕ := Nat.floor (∑ k ∈ S, |g k|) + 1
  have hNmax_gt : ∑ k ∈ S, |g k| < (2 : ℝ) ^ Nmax := by
    have hfl := Nat.lt_floor_add_one (∑ k ∈ S, |g k|)
    have h2 : (Nmax : ℝ) < (2 : ℝ) ^ Nmax := by
      exact_mod_cast (Nat.lt_two_pow_self : Nmax < 2 ^ Nmax)
    dsimp [Nmax] at h2 ⊢; push_cast at h2 ⊢; linarith
  let E0 : Finset ℤ := S.filter (fun k ↦ |g k| ≤ 1)
  let En : ℕ → Finset ℤ :=
    fun n ↦ S.filter (fun k ↦ (2 : ℝ) ^ n < |g k| ∧ |g k| ≤ (2 : ℝ) ^ (n + 1))
  let y0 : ℤ → ℝ := fun j ↦ if j ∈ E0 then (ω j) ^ (q * α) else 0
  let yn : ℕ → ℤ → ℝ := fun n j ↦ if j ∈ En n then (ω j) ^ (q * α) else 0
  have hx_pt_le : ∀ k : ℤ,
      |x k| ≤ |y0 k| + ∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) * |yn n k| := fun k ↦ by
    by_cases hkS : k ∈ S
    · have hgk_le : |g k| ≤ (2 : ℝ) ^ Nmax :=
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) hkS).trans hNmax_gt.le
      rw [hx_eq_g k, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg k) _)]
      have hcov : k ∈ E0 ∪ (Finset.range Nmax).biUnion En := by
        simpa [E0, En] using dyadic_level_cover (h := fun j ↦ |g j|) (lam0 := 1) Nmax hkS
          (by simpa using hgk_le)
      rcases Finset.mem_union.mp hcov with hk0 | hkU
      · have hy0k : |y0 k| = (ω k) ^ (q * α) := by
          dsimp [y0]; rw [ite_eq_left hk0, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg k) _)]
        have hle1 := mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hk0).2
          (Real.rpow_nonneg (hω.nonneg k) (q * α))
        linarith [show 0 ≤ ∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) * |yn n k|
          from Finset.sum_nonneg fun n _ ↦ by positivity]
      · rcases Finset.mem_biUnion.mp hkU with ⟨n, hn_range, hkn⟩
        have hynk : |yn n k| = (ω k) ^ (q * α) := by
          dsimp [yn]; rw [ite_eq_left hkn, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg k) _)]
        have hle_n := mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hkn).2.2
          (Real.rpow_nonneg (hω.nonneg k) (q * α))
        have hsingle := Finset.single_le_sum
          (f := fun m ↦ (2 : ℝ) ^ (m + 1) * |yn m k|) (fun m _ ↦ by positivity) hn_range
        rw [hynk] at hsingle; linarith [abs_nonneg (y0 k)]
    · rw [hx_supp k hkS, abs_zero]
      exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun n _ ↦ by positivity)
  have hmink := discreteIntFractionalMaximal_finset_minkowski hα1 hq1 hω S x y0 yn Nmax
    (summable_of_ne_finset_zero (s := E0) fun j hj ↦ by simp [y0, hj])
    (fun n ↦ summable_of_ne_finset_zero (s := En n) fun j hj ↦ by simp [yn, hj]) hx_pt_le
  have hE0_term : (∑ k ∈ S, (discreteIntFractionalMaximal α y0 k) ^ q * v k) ^ (1 / q) ≤
      C_shell * C_u * ∑ k ∈ S, v k := by
    have h1 := hT_ind S E0 (Finset.filter_subset _ S) hvS_pos
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hv_nonneg j : 0 ≤ ∑ j ∈ E0, v j) with
      hv0 | hv0
    · dsimp [v, y0] at h1 ⊢; rw [← hv0, mul_zero, zero_mul] at h1
      exact h1.trans (mul_nonneg (mul_nonneg hC_shell_pos.le hC_u_pos.le) hvS_pos.le)
    · set u : ℝ := (∑ j ∈ E0, v j) / (∑ k ∈ S, v k)
      have hu0 : 0 < u := div_pos hv0 hvS_pos
      have hu1 : u ≤ 1 := (div_le_one hvS_pos).mpr
        (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (Finset.mem_filter.mp hk).1)
          fun _ _ _ ↦ hv_nonneg _)
      have hlog_ge : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu0).mpr hu1)
      have hu_bound : u * (1 + Real.log (1 / u)) ^ (1 / q) ≤ C_u :=
        (u_mul_one_add_log_rpow_le hq1 hu0 hu1).trans
          (mul_le_of_le_one_right hC_u_pos.le
            (Real.rpow_le_one hu0.le hu1 (one_div_nonneg.mpr hq0.le)))
      have hmul_S :
          (∑ j ∈ E0, v j) * (1 + max 0 (Real.log ((∑ k ∈ S, v k) / ∑ j ∈ E0, v j))) ^ (1 / q) ≤
            C_u * ∑ k ∈ S, v k := by
        rw [show (∑ k ∈ S, v k) / (∑ j ∈ E0, v j) = 1 / u by dsimp [u]; rw [one_div_div],
          max_eq_right hlog_ge]
        calc (∑ j ∈ E0, v j) * (1 + Real.log (1 / u)) ^ (1 / q)
            = (u * (1 + Real.log (1 / u)) ^ (1 / q)) * ∑ k ∈ S, v k := by
              dsimp [u]; field_simp [hvS_pos.ne']
          _ ≤ C_u * ∑ k ∈ S, v k := mul_le_mul_of_nonneg_right hu_bound hvS_pos.le
      dsimp [v] at h1 hmul_S ⊢
      exact ((h1.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hmul_S hC_shell_pos.le)).trans_eq (by ring)
  let un : ℕ → ℝ := fun n ↦ (∑ j ∈ En n, v j) / (∑ k ∈ S, v k)
  let K : Finset ℕ := (Finset.range Nmax).filter (fun n ↦ un n ≤ (3 : ℝ) ^ (-q * (n + 1 : ℝ)))
  let K' : Finset ℕ := (Finset.range Nmax).filter (fun n ↦ (3 : ℝ) ^ (-q * (n + 1 : ℝ)) < un n)
  have hK_sum : ∑ n ∈ K, (2 : ℝ) ^ (n + 1) *
      (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q) ≤
      C_shell * (2 * C_u) * ∑ k ∈ S, v k := by
    have hterm_K : ∀ n ∈ K, (2 : ℝ) ^ (n + 1) *
        (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q) ≤
        (C_shell * C_u * ∑ k ∈ S, v k) * (2 / 3 : ℝ) ^ (n + 1) := fun n hnK ↦ by
      have hun_le := (Finset.mem_filter.mp hnK).2
      have h1 := hT_ind S (En n) (Finset.filter_subset _ S) hvS_pos
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hv_nonneg j : 0 ≤ ∑ j ∈ En n, v j) with
        hv0 | hv0
      · dsimp [v, yn] at h1 ⊢; rw [← hv0, mul_zero, zero_mul] at h1
        refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg zero_le_two _)).trans ?_
        rw [mul_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hC_shell_pos.le hC_u_pos.le)
          hvS_pos.le) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) _)
      · have hun0 : 0 < un n := div_pos hv0 hvS_pos
        have hun1 : un n ≤ 1 := (div_le_one hvS_pos).mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (Finset.mem_filter.mp hk).1)
            fun _ _ _ ↦ hv_nonneg _)
        have hlog_ge : 0 ≤ Real.log (1 / un n) := Real.log_nonneg ((one_le_div hun0).mpr hun1)
        have hpart2 : un n ^ (1 / q) ≤ (3 : ℝ) ^ (-(n + 1 : ℝ)) :=
          (Real.rpow_le_rpow hun0.le hun_le (one_div_nonneg.mpr hq0.le)).trans_eq
            (by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; congr 1; field_simp [hq0.ne'])
        have hu_bound := (u_mul_one_add_log_rpow_le hq1 hun0 hun1).trans
          (mul_le_mul_of_nonneg_left hpart2 hC_u_pos.le)
        have hmul_S :
            (∑ j ∈ En n, v j) *
              (1 + max 0 (Real.log ((∑ k ∈ S, v k) / ∑ j ∈ En n, v j))) ^ (1 / q) ≤
              (C_u * ∑ k ∈ S, v k) * (3 : ℝ) ^ (-(n + 1 : ℝ)) := by
          rw [show (∑ k ∈ S, v k) / (∑ j ∈ En n, v j) = 1 / un n by dsimp [un]; rw [one_div_div],
            max_eq_right hlog_ge]
          calc (∑ j ∈ En n, v j) * (1 + Real.log (1 / un n)) ^ (1 / q)
              = (un n * (1 + Real.log (1 / un n)) ^ (1 / q)) * ∑ k ∈ S, v k := by
                dsimp [un]; field_simp [hvS_pos.ne']
            _ ≤ (C_u * (3 : ℝ) ^ (-(n + 1 : ℝ))) * ∑ k ∈ S, v k :=
                mul_le_mul_of_nonneg_right hu_bound hvS_pos.le
            _ = (C_u * ∑ k ∈ S, v k) * (3 : ℝ) ^ (-(n + 1 : ℝ)) := by ring
        dsimp [v] at h1 hmul_S ⊢
        have h1' := (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hmul_S hC_shell_pos.le)
        refine (mul_le_mul_of_nonneg_left h1' (by positivity)).trans_eq ?_
        have hrew2 : (2 : ℝ) ^ (n + 1) *
            (C_shell * ((C_u * ∑ k ∈ S, (ω k) ^ q) * (3 : ℝ) ^ (-(n + 1 : ℝ)))) =
            (C_shell * C_u * ∑ k ∈ S, (ω k) ^ q) *
              ((2 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (-(n + 1 : ℝ))) := by ring
        rw [hrew2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          ← div_eq_mul_inv, ← div_pow]
    calc ∑ n ∈ K, (2 : ℝ) ^ (n + 1) *
          (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q)
        ≤ (C_shell * C_u * ∑ k ∈ S, v k) * ∑ n ∈ Finset.range Nmax, (2 / 3 : ℝ) ^ (n + 1) := by
          rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm_K).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (Finset.mem_filter.mp hk).1)
              fun _ _ _ ↦ by positivity)
      _ ≤ (C_shell * C_u * ∑ k ∈ S, v k) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hgeom_rew : ∑ n ∈ Finset.range Nmax, (2 / 3 : ℝ) ^ (n + 1) =
              (2 / 3 : ℝ) * ∑ n ∈ Finset.range Nmax, (2 / 3 : ℝ) ^ n := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
          rw [hgeom_rew, geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
          have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ Nmax := by positivity
          have hgeom : ((2 / 3 : ℝ) ^ Nmax - 1) / (2 / 3 - 1) ≤ 3 := by
            rw [div_le_iff_of_neg (by norm_num)]; linarith
          linarith
      _ = C_shell * (2 * C_u) * ∑ k ∈ S, v k := by ring
  have hK'_sum : ∑ n ∈ K', (2 : ℝ) ^ (n + 1) *
      (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q) ≤
      C_shell * (4 * C_log * ∑ k ∈ S, v k +
        (6 * C_log / Real.log 2) * ∑ k ∈ S, |g k| * v k * max 0 (Real.log |g k|)) := by
    have hterm_K' : ∀ n ∈ K', (2 : ℝ) ^ (n + 1) *
        (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q) ≤
        C_shell * (C_log * ((2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * ∑ j ∈ En n, v j)) :=
        fun n hnK' ↦ by
      have hun_gt := (Finset.mem_filter.mp hnK').2
      have h1 := hT_ind S (En n) (Finset.filter_subset _ S) hvS_pos
      have hvEn_pos : 0 < ∑ j ∈ En n, v j := by
        by_contra hle0; push Not at hle0
        have : un n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle0 hvS_pos.le
        have : (0 : ℝ) < (3 : ℝ) ^ (-q * (n + 1 : ℝ)) := by positivity
        linarith
      have hinv_lt : (∑ k ∈ S, v k) / (∑ j ∈ En n, v j) < (3 : ℝ) ^ (q * (n + 1 : ℝ)) := by
        have h3 := mul_lt_mul_of_pos_right ((lt_div_iff₀ hvS_pos).mp hun_gt)
          (by positivity : (0 : ℝ) < (3 : ℝ) ^ (q * (n + 1 : ℝ)))
        rw [mul_comm ((3 : ℝ) ^ _) _, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          show -q * (n + 1 : ℝ) + q * (n + 1 : ℝ) = 0 by ring, Real.rpow_zero, mul_one,
          mul_comm] at h3
        exact (div_lt_iff₀ hvEn_pos).mpr h3
      have hlog_le :
          1 + max 0 (Real.log ((∑ k ∈ S, v k) / ∑ j ∈ En n, v j)) ≤ C_log * (n + 2 : ℝ) := by
        have hlog_lt := (Real.log_lt_log_iff (div_pos hvS_pos hvEn_pos) (by positivity)).mpr hinv_lt
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog_lt
        have hmax_le := max_le (by positivity) hlog_lt.le
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; dsimp [C_log]; nlinarith
      have hrpow_le : (1 + max 0 (Real.log ((∑ k ∈ S, v k) / ∑ j ∈ En n, v j))) ^ (1 / q) ≤
          C_log * (n + 2 : ℝ) := by
        have hqlog3 : 0 ≤ q * Real.log 3 := mul_nonneg hq0.le (Real.log_nonneg (by norm_num))
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hge1 : 1 ≤ C_log * (n + 2 : ℝ) := by dsimp [C_log]; nlinarith
        exact (Real.rpow_le_rpow (by positivity) hlog_le (one_div_nonneg.mpr hq0.le)).trans
          ((Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)).trans_eq (Real.rpow_one _))
      dsimp [v] at h1 ⊢
      exact (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
        (by positivity)).trans_eq (by ring)
    have hdisj_En : (↑(K'.erase 0) : Set ℕ).PairwiseDisjoint En := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro k hki hkj
      have h1 := (Finset.mem_filter.mp hki).2; have h2 := (Finset.mem_filter.mp hkj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
        linarith
      · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
        linarith
    have hpos_K' : ∀ n ∈ K'.erase 0, (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * ∑ j ∈ En n, v j ≤
        (6 / Real.log 2) * ∑ j ∈ En n, |g j| * v j * max 0 (Real.log |g j|) := fun n hn0 ↦ by
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hn0).1
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hgj_gt : (2 : ℝ) ^ n < |g j| := (Finset.mem_filter.mp hj).2.1
      have hgj_pos : 0 < |g j| := lt_trans (by positivity) hgj_gt
      have hlog_ge : (n : ℝ) * Real.log 2 ≤ max 0 (Real.log |g j|) := by
        have h1 := (Real.log_lt_log_iff (by positivity) hgj_pos).mpr hgj_gt
        rw [Real.log_pow] at h1; exact h1.le.trans (le_max_right _ _)
      have hn_le : (n + 2 : ℝ) ≤ 3 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; linarith
      have h2pow_le : (2 : ℝ) ^ (n + 1) ≤ 2 * |g j| := by
        linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by ring]
      have hcoeff_le : (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) ≤
          (6 / Real.log 2) * (|g j| * max 0 (Real.log |g j|)) := calc
        (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) ≤ (2 * |g j|) * (3 * (n : ℝ)) :=
            mul_le_mul h2pow_le hn_le (by positivity) (by positivity)
        _ = (6 / Real.log 2) * (|g j| * ((n : ℝ) * Real.log 2)) := by
            field_simp [hlog2_pos.ne']; ring
        _ ≤ (6 / Real.log 2) * (|g j| * max 0 (Real.log |g j|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ge hgj_pos.le) (by positivity)
      exact (mul_le_mul_of_nonneg_right hcoeff_le (hv_nonneg j)).trans_eq (by ring)
    have hsum_pos_K' : ∑ n ∈ K'.erase 0, (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * ∑ j ∈ En n, v j ≤
        (6 / Real.log 2) * ∑ j ∈ S, |g j| * v j * max 0 (Real.log |g j|) := calc
      ∑ n ∈ K'.erase 0, (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * ∑ j ∈ En n, v j
          ≤ (6 / Real.log 2) *
              ∑ j ∈ (K'.erase 0).biUnion En, |g j| * v j * max 0 (Real.log |g j|) := by
            rw [Finset.sum_biUnion hdisj_En, Finset.mul_sum]; exact Finset.sum_le_sum hpos_K'
      _ ≤ (6 / Real.log 2) * ∑ j ∈ S, |g j| * v j * max 0 (Real.log |g j|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ ?_)
            fun j _ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (hv_nonneg j)) (le_max_left _ _))
            (by positivity)
          rcases Finset.mem_biUnion.mp hj with ⟨n, _, hjn⟩
          exact (Finset.mem_filter.mp hjn).1
    have hsplit_K' : ∑ n ∈ K', (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * ∑ j ∈ En n, v j ≤
        4 * ∑ k ∈ S, v k + (6 / Real.log 2) * ∑ j ∈ S, |g j| * v j * max 0 (Real.log |g j|) := by
      by_cases h0_mem : 0 ∈ K'
      · rw [← Finset.add_sum_erase K' _ h0_mem]
        have hsub0 : En 0 ⊆ S := Finset.filter_subset _ S
        have hsub0_sum :=
          Finset.sum_le_sum_of_subset_of_nonneg (f := v) hsub0 fun _ _ _ ↦ hv_nonneg _
        norm_num at *; linarith
      · rw [← Finset.erase_eq_of_notMem h0_mem]
        linarith [show 0 ≤ 4 * ∑ k ∈ S, v k by positivity]
    calc ∑ n ∈ K', (2 : ℝ) ^ (n + 1) *
          (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q)
        ≤ C_shell * (C_log * ∑ n ∈ K', (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * ∑ j ∈ En n, v j) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum hterm_K'
      _ ≤ C_shell * (4 * C_log * ∑ k ∈ S, v k +
            (6 * C_log / Real.log 2) * ∑ k ∈ S, |g k| * v k * max 0 (Real.log |g k|)) := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsplit_K' hC_log_pos.le) hC_shell_pos.le
          have hrew3 : C_shell * (C_log * (4 * ∑ k ∈ S, v k +
              (6 / Real.log 2) * ∑ j ∈ S, |g j| * v j * max 0 (Real.log |g j|))) =
              C_shell * (4 * C_log * ∑ k ∈ S, v k +
                (6 * C_log / Real.log 2) *
                  ∑ k ∈ S, |g k| * v k * max 0 (Real.log |g k|)) := by ring
          linarith
  have hrange_split : ∑ n ∈ Finset.range Nmax, (2 : ℝ) ^ (n + 1) *
        (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q) =
      (∑ n ∈ K, (2 : ℝ) ^ (n + 1) *
        (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q)) +
      (∑ n ∈ K', (2 : ℝ) ^ (n + 1) *
        (∑ k ∈ S, (discreteIntFractionalMaximal α (yn n) k) ^ q * v k) ^ (1 / q)) := by
    have hK'_eq : K' = (Finset.range Nmax).filter
        (fun n ↦ ¬(un n ≤ (3 : ℝ) ^ (-q * (n + 1 : ℝ)))) := by ext n; simp [K', not_le]
    rw [hK'_eq]
    dsimp [K]; symm
    exact Finset.sum_filter_add_sum_filter_not (Finset.range Nmax)
      (fun n ↦ un n ≤ (3 : ℝ) ^ (-q * (n + 1 : ℝ))) _
  have hM_CM : (∑ k ∈ S, |discreteIntFractionalMaximal α x k * ω k| ^ q) ^ (1 / q) ≤
      C_M * ((∑ k ∈ S, (ω k) ^ q) +
        ∑ k ∈ S, |x k| * ω k * max 0 (Real.log (|x k| * (ω k) ^ (1 - q)))) := by
    have hsum_g_nn : 0 ≤ ∑ k ∈ S, |g k| * v k * max 0 (Real.log |g k|) :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (hv_nonneg k)) (le_max_left _ _)
    have hcoeff_log : C_shell * (6 * C_log / Real.log 2) ≤ C_M := by
      have : 0 ≤ C_shell * C_u := mul_nonneg hC_shell_pos.le hC_u_pos.le
      have : 0 ≤ C_shell * C_log := mul_nonneg hC_shell_pos.le hC_log_pos.le
      dsimp [C_M]; linarith
    have hcoeff_v : C_shell * C_u + C_shell * (2 * C_u) + C_shell * (4 * C_log) ≤ C_M := by
      have : 0 ≤ C_shell * (6 * C_log / Real.log 2) := by positivity
      dsimp [C_M]; linarith
    rw [hrange_split] at hmink
    have h1 := add_le_add (mul_le_mul_of_nonneg_right hcoeff_v hvS_pos.le)
      (mul_le_mul_of_nonneg_right hcoeff_log hsum_g_nn)
    have hsum_g_eq : ∑ k ∈ S, |g k| * v k * max 0 (Real.log |g k|) =
        ∑ k ∈ S, |x k| * ω k * max 0 (Real.log (|x k| * (ω k) ^ (1 - q))) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hgv_eq k, hg_abs_eq k]
    rw [hsum_g_eq] at h1 hK'_sum
    dsimp [v] at hmink hE0_term hK_sum hK'_sum h1
    have hrew4 : C_M * ((∑ k ∈ S, (ω k) ^ q) +
        ∑ k ∈ S, |x k| * ω k * max 0 (Real.log (|x k| * (ω k) ^ (1 - q)))) =
        C_M * ∑ k ∈ S, (ω k) ^ q +
          C_M * ∑ k ∈ S, |x k| * ω k * max 0 (Real.log (|x k| * (ω k) ^ (1 - q))) := by ring
    linarith
  have hRHS_nonneg : 0 ≤ (∑ k ∈ S, (ω k) ^ q) +
      ∑ k ∈ S, |x k| * ω k * max 0 (Real.log (|x k| * (ω k) ^ (1 - q))) :=
    add_nonneg hvS_pos.le (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (hω.nonneg k)) (le_max_left _ _))
  refine ⟨hM_CM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRHS_nonneg), ?_⟩
  have hI_sum : ∑ k ∈ S, |discreteIntRieszPotential α x k * ω k| ^ q ≤
      Cgl * ∑ k ∈ S, |discreteIntFractionalMaximal α x k * ω k| ^ q := by
    have h1 : ∑ k ∈ S, |discreteIntRieszPotential α x k * ω k| ^ q =
        ∑ k ∈ S, |discreteIntRieszPotential α x k| ^ q * (ω k) ^ q :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (hω.nonneg k), Real.mul_rpow (abs_nonneg _) (hω.nonneg k)]
    have h2 : ∑ k ∈ S, |discreteIntFractionalMaximal α x k * ω k| ^ q =
        ∑ k ∈ S, (discreteIntFractionalMaximal α x k) ^ q * (ω k) ^ q :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (discreteIntFractionalMaximal_nonneg α x k),
          abs_of_nonneg (hω.nonneg k),
          Real.mul_rpow (discreteIntFractionalMaximal_nonneg α x k) (hω.nonneg k)]
    rw [h1, h2]
    exact hgl m N x hx_supp
  have hI_rpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hI_sum (one_div_nonneg.mpr hq0.le)
  rw [Real.mul_rpow hCgl0.le
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hI_rpow
  exact ((hI_rpow.trans
    (mul_le_mul_of_nonneg_left hM_CM (Real.rpow_nonneg hCgl0.le _))).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right C_M (Cgl ^ (1 / q) * C_M)) hRHS_nonneg)

/-! ### Remark 4.4: General Two-Parameter Pointwise Interpolation of $I_\alpha$ -/

private lemma discreteIntFractionalMaximalENorm_pos_of_ne_zero (α : ℝ) {x : ℤ → ℝ}
    (hx : x ≠ 0) (k : ℤ) :
    0 < discreteIntFractionalMaximalENorm α x k := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℤ, x i₀ ≠ 0 := Function.ne_iff.mp hx
  let N : ℕ := (k - i₀).natAbs
  have hi₀_mem : i₀ ∈ discreteSymmInterval k N := by
    rw [mem_discreteSymmInterval]
    have : ((k - i₀).natAbs : ℤ) = (N : ℤ) := rfl
    omega
  have hpos_term : 0 < (∑ i ∈ discreteSymmInterval k N, |x i|) /
      ((discreteSymmInterval k N).card : ℝ) ^ (1 - α) := by
    refine div_pos ?_ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (Finset.card_pos.mpr (discreteSymmInterval_nonempty k N))) _)
    exact lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (f := fun i ↦ |x i|) (fun _ _ ↦ abs_nonneg _) hi₀_mem)
  exact (ENNReal.ofReal_pos.mpr hpos_term).trans_le
    (le_iSup (fun n : ℕ ↦ ENNReal.ofReal
      ((∑ i ∈ discreteSymmInterval k n, |x i|) /
        ((discreteSymmInterval k n).card : ℝ) ^ (1 - α))) N)

private lemma remark_4_4_partial_sum_le
    {α₁ α α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁ : α₁ < α) (hα : α < α₂) (hα₂1 : α₂ < 1)
    {x : ℤ → ℝ} {k : ℤ}
    (hM₁ : discreteIntFractionalMaximalENorm α₁ x k < ⊤)
    (hM₂ : discreteIntFractionalMaximalENorm α₂ x k < ⊤)
    (s : Finset ℤ) :
    ∑ i ∈ s, (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ≤
      (2 * max (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1))
               (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α))))) *
        (discreteIntFractionalMaximal α₁ x k) ^ ((α₂ - α) / (α₂ - α₁)) *
        (discreteIntFractionalMaximal α₂ x k) ^ ((α - α₁) / (α₂ - α₁)) := by
  let C : ℝ := 2 * max (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1))
                       (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α))))
  have hC₁ : 0 < 2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1) :=
    div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hα₁)))
  have hC : 0 < C := mul_pos zero_lt_two (lt_of_lt_of_le hC₁ (le_max_left _ _))
  have hα₁₂ : 0 < α₂ - α₁ := sub_pos.mpr (hα₁.trans hα)
  have hθ₁ : 0 ≤ (α₂ - α) / (α₂ - α₁) := div_nonneg (sub_nonneg.mpr hα.le) hα₁₂.le
  have hθ₂ : 0 ≤ (α - α₁) / (α₂ - α₁) := div_nonneg (sub_nonneg.mpr hα₁.le) hα₁₂.le
  let M : ℕ := s.sup (fun i ↦ (k - i).natAbs)
  let xM : ℤ → ℝ := fun i ↦ if i ∈ discreteSymmInterval k M then |x i| else 0
  have hxM_supp : ∀ i, i ∉ discreteSymmInterval k M → xM i = 0 := fun i hi ↦ by
    simp only [xM, hi, ↓reduceIte]
  have hxM_summ : Summable (fun i ↦ |xM i|) :=
    summable_of_ne_finset_zero (s := discreteSymmInterval k M) fun i hi ↦ by
      rw [hxM_supp i hi, abs_zero]
  have hxM_abs_le : ∀ i, |xM i| ≤ |x i| := fun i ↦ by
    dsimp [xM]; split_ifs <;> simp [abs_nonneg]
  have hM₁_le : discreteIntFractionalMaximal α₁ xM k ≤ discreteIntFractionalMaximal α₁ x k :=
    ENNReal.toReal_mono hM₁.ne (discreteIntFractionalMaximalENorm_mono_abs hxM_abs_le k)
  have hM₂_le : discreteIntFractionalMaximal α₂ xM k ≤ discreteIntFractionalMaximal α₂ x k :=
    ENNReal.toReal_mono hM₂.ne (discreteIntFractionalMaximalENorm_mono_abs hxM_abs_le k)
  have hinterp := discreteIntRieszPotential_abs_le_interp hα₁0 hα₁ hα hα₂1 hxM_summ k
  have hIM_le : discreteIntRieszPotential α xM k ≤
      C * (discreteIntFractionalMaximal α₁ x k) ^ ((α₂ - α) / (α₂ - α₁)) *
        (discreteIntFractionalMaximal α₂ x k) ^ ((α - α₁) / (α₂ - α₁)) := by
    refine (le_abs_self _).trans (hinterp.trans ?_)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (discreteIntFractionalMaximal_nonneg _ _ _) hM₁_le hθ₁) hC.le)
      (Real.rpow_le_rpow (discreteIntFractionalMaximal_nonneg _ _ _) hM₂_le hθ₂)
      (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
      (mul_nonneg hC.le (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _))
  have hs_sub : s ⊆ discreteSymmInterval k M := fun i hi ↦ by
    rw [mem_discreteSymmInterval]
    have hle : (k - i).natAbs ≤ M := Finset.le_sup (f := fun j ↦ (k - j).natAbs) hi
    omega
  have hk_mem : k ∈ discreteSymmInterval k M := by
    rw [mem_discreteSymmInterval]; omega
  have hsum_erase :
      ∑ i ∈ discreteSymmInterval k M,
        (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) =
      discreteIntRieszPotential α xM k := by
    rw [discreteIntRieszPotential_eq_sum_of_support hxM_supp k,
      ← Finset.add_sum_erase (discreteSymmInterval k M) _ hk_mem]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem := Finset.mem_erase.mp hi
    simp only [xM, hmem.1, hmem.2, ↓reduceIte]
  have hf_nn : ∀ i : ℤ,
      0 ≤ (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := fun i ↦ by
    split_ifs <;> positivity
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ hf_nn _).trans_eq
    hsum_erase).trans hIM_le

private lemma remark_4_4_abs_tsum_le {α : ℝ} {x : ℤ → ℝ} {k : ℤ} {B : ℝ}
    (h_part : ∀ s : Finset ℤ,
      ∑ i ∈ s, (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ≤ B) :
    Summable (fun i : ℤ ↦
      if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ∧
    |discreteIntRieszPotential α x k| ≤ B := by
  let f : ℤ → ℝ := fun i ↦ if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
  have hf_nn : ∀ i : ℤ, 0 ≤ f i := fun i ↦ by dsimp [f]; split_ifs <;> positivity
  have hsumm_f : Summable f := summable_of_sum_le hf_nn h_part
  constructor
  · exact hsumm_f
  · have htsum_f_le : ∑' i : ℤ, f i ≤ B := hsumm_f.tsum_le_of_sum_le h_part
    let g : ℤ → ℝ := fun i ↦ if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)
    have hnorm_pt : ∀ i : ℤ, ‖g i‖ = f i := fun i ↦ by
      dsimp [g, f]; split_ifs
      · simp
      · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hsumm_norm_g : Summable (fun i ↦ ‖g i‖) :=
      hsumm_f.congr (fun i ↦ (hnorm_pt i).symm)
    have htsum_eq : ∑' i : ℤ, ‖g i‖ = ∑' i : ℤ, f i := tsum_congr hnorm_pt
    have hI_le : |discreteIntRieszPotential α x k| ≤ ∑' i : ℤ, f i := by
      rw [discreteIntRieszPotential_def, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsumm_norm_g).trans_eq htsum_eq
    exact hI_le.trans htsum_f_le

/-- **Remark 4.4 (Two-Parameter Pointwise Interpolation of $I_\alpha$, Real Form)**
(`main.tex:761-766`): for $0 \le \alpha_1 < \alpha < \alpha_2 < 1$, there exists $C > 0$ such that
for any sequence $x : \mathbb{Z} \to \mathbb{R}$ and $k \in \mathbb{Z}$ with
$M_{\alpha_1} x(k) < \infty$ and $M_{\alpha_2} x(k) < \infty$, the discrete Riesz potential
$I_\alpha x(k)$ converges absolutely and satisfies
$|I_\alpha x(k)| \le C (M_{\alpha_1} x(k))^{\frac{\alpha_2 - \alpha}{\alpha_2 - \alpha_1}}
(M_{\alpha_2} x(k))^{\frac{\alpha - \alpha_1}{\alpha_2 - \alpha_1}}$. -/
theorem remark_4_4_two_parameter_interp_real
    {α₁ α α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁ : α₁ < α) (hα : α < α₂) (hα₂1 : α₂ < 1) :
    ∃ C > 0, ∀ {x : ℤ → ℝ} {k : ℤ},
      discreteIntFractionalMaximalENorm α₁ x k < ⊤ →
      discreteIntFractionalMaximalENorm α₂ x k < ⊤ →
      Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ∧
      |discreteIntRieszPotential α x k| ≤
        C * (discreteIntFractionalMaximal α₁ x k) ^ ((α₂ - α) / (α₂ - α₁)) *
          (discreteIntFractionalMaximal α₂ x k) ^ ((α - α₁) / (α₂ - α₁)) := by
  let C : ℝ := 2 * max (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1))
                       (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α))))
  have hC₁ : 0 < 2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1) :=
    div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hα₁)))
  have hC : 0 < C := mul_pos zero_lt_two (lt_of_lt_of_le hC₁ (le_max_left _ _))
  exact ⟨C, hC, fun {x} {k} hM₁ hM₂ ↦
    remark_4_4_abs_tsum_le (remark_4_4_partial_sum_le hα₁0 hα₁ hα hα₂1 hM₁ hM₂)⟩

/-- **Remark 4.4 (Two-Parameter Pointwise Interpolation of $I_\alpha$)**
(`main.tex:761-766`): for $0 \le \alpha_1 < \alpha < \alpha_2 < 1$, there exists $C > 0$ such that
for every sequence $x : \mathbb{Z} \to \mathbb{R}$ and every $k \in \mathbb{Z}$ (with no
$\ell^1(\mathbb{Z})$ restriction on $x$),
$I_\alpha x(k)$ converges absolutely whenever $M_{\alpha_1} x(k), M_{\alpha_2} x(k) < \infty$, and
$|I_\alpha x(k)| \le C (M_{\alpha_1} x(k))^{\frac{\alpha_2 - \alpha}{\alpha_2 - \alpha_1}}
(M_{\alpha_2} x(k))^{\frac{\alpha - \alpha_1}{\alpha_2 - \alpha_1}}$
in $\mathbb{R}_{\ge 0\infty}$. -/
theorem remark_4_4_two_parameter_interp
    {α₁ α α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁ : α₁ < α) (hα : α < α₂) (hα₂1 : α₂ < 1) :
    ∃ C > 0, ∀ {x : ℤ → ℝ} {k : ℤ},
      (discreteIntFractionalMaximalENorm α₁ x k < ⊤ →
       discreteIntFractionalMaximalENorm α₂ x k < ⊤ →
       Summable (fun i : ℤ ↦
         if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
      ENNReal.ofReal |discreteIntRieszPotential α x k| ≤
        ENNReal.ofReal C *
          (discreteIntFractionalMaximalENorm α₁ x k) ^ ((α₂ - α) / (α₂ - α₁)) *
          (discreteIntFractionalMaximalENorm α₂ x k) ^ ((α - α₁) / (α₂ - α₁)) := by
  obtain ⟨C, hC, hreal⟩ := remark_4_4_two_parameter_interp_real hα₁0 hα₁ hα hα₂1
  refine ⟨C, hC, fun {x} {k} ↦ ?_⟩
  let θ₁ : ℝ := (α₂ - α) / (α₂ - α₁)
  let θ₂ : ℝ := (α - α₁) / (α₂ - α₁)
  have hα₁₂ : 0 < α₂ - α₁ := sub_pos.mpr (hα₁.trans hα)
  have hθ₁_pos : 0 < θ₁ := div_pos (sub_pos.mpr hα) hα₁₂
  have hθ₂_pos : 0 < θ₂ := div_pos (sub_pos.mpr hα₁) hα₁₂
  refine ⟨fun h₁ h₂ ↦ (hreal h₁ h₂).1, ?_⟩
  change ENNReal.ofReal |discreteIntRieszPotential α x k| ≤
    ENNReal.ofReal C *
      (discreteIntFractionalMaximalENorm α₁ x k) ^ θ₁ *
      (discreteIntFractionalMaximalENorm α₂ x k) ^ θ₂
  by_cases hfin :
      discreteIntFractionalMaximalENorm α₁ x k < ⊤ ∧
      discreteIntFractionalMaximalENorm α₂ x k < ⊤
  · obtain ⟨_, hbd⟩ := hreal hfin.1 hfin.2
    refine (ENNReal.ofReal_le_ofReal hbd).trans_eq ?_
    change ENNReal.ofReal (C * (discreteIntFractionalMaximal α₁ x k) ^ θ₁ *
        (discreteIntFractionalMaximal α₂ x k) ^ θ₂) =
      ENNReal.ofReal C *
        (discreteIntFractionalMaximalENorm α₁ x k) ^ θ₁ *
        (discreteIntFractionalMaximalENorm α₂ x k) ^ θ₂
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg
        (discreteIntFractionalMaximal_nonneg _ _ _) _)),
      ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_rpow_of_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) hθ₁_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) hθ₂_pos.le,
      discreteIntFractionalMaximal_def, discreteIntFractionalMaximal_def,
      ENNReal.ofReal_toReal hfin.1.ne, ENNReal.ofReal_toReal hfin.2.ne]
  · have hx_ne : x ≠ 0 := by
      rintro rfl
      apply hfin
      simp [discreteIntFractionalMaximalENorm_zero]
    have hpos₁ : 0 < discreteIntFractionalMaximalENorm α₁ x k :=
      discreteIntFractionalMaximalENorm_pos_of_ne_zero α₁ hx_ne k
    have hpos₂ : 0 < discreteIntFractionalMaximalENorm α₂ x k :=
      discreteIntFractionalMaximalENorm_pos_of_ne_zero α₂ hx_ne k
    have hrpow_ne_zero : ∀ {a : ℝ≥0∞} {θ : ℝ}, 0 < a → 0 < θ → a ^ θ ≠ 0 :=
      fun {a} {θ} ha hθ ↦ by
        by_cases htop : a = ⊤
        · rw [htop, ENNReal.top_rpow_of_pos hθ]; exact ENNReal.top_ne_zero
        · exact (ENNReal.rpow_pos ha htop).ne'
    have htop_rhs : ENNReal.ofReal C *
        (discreteIntFractionalMaximalENorm α₁ x k) ^ θ₁ *
        (discreteIntFractionalMaximalENorm α₂ x k) ^ θ₂ = ⊤ := by
      rw [not_and_or] at hfin
      rcases hfin with h₁ | h₂
      · have h1_top : discreteIntFractionalMaximalENorm α₁ x k = ⊤ :=
          top_le_iff.mp (not_lt.mp h₁)
        have hC_ne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
        have h2_ne : (discreteIntFractionalMaximalENorm α₂ x k) ^ θ₂ ≠ 0 :=
          hrpow_ne_zero hpos₂ hθ₂_pos
        rw [h1_top, ENNReal.top_rpow_of_pos hθ₁_pos, ENNReal.mul_top hC_ne,
          ENNReal.top_mul h2_ne]
      · have h2_top : discreteIntFractionalMaximalENorm α₂ x k = ⊤ :=
          top_le_iff.mp (not_lt.mp h₂)
        have h1_ne : (discreteIntFractionalMaximalENorm α₁ x k) ^ θ₁ ≠ 0 :=
          hrpow_ne_zero hpos₁ hθ₁_pos
        have hC_ne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
        rw [h2_top, ENNReal.top_rpow_of_pos hθ₂_pos,
          ENNReal.mul_top (mul_ne_zero hC_ne h1_ne)]
    rw [htop_rhs]
    exact le_top

end

end Papers.arxiv_2412_19402
