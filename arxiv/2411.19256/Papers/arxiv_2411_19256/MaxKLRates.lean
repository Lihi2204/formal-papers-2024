module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19256.MaxKLConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences

/-!
# Convergence Rates for the Max Nonmonotone Proximal Gradient Method

This module formalizes Theorem 4.10 (`\label{Thm:maxRate-of-Conv}`, lines 2263–2334) at the end
of Section 4.2 of `NMG.tex` (`arXiv:2411.19256`), together with a
counterexample to Q-linear convergence of `{q(x^{l(k)})}` when `m ≥ 1` and `θ ∈ [1 / 2, 1)`, the
stride-`(m + 1)` Q-linear / R-linear repair (recovering Q-linearity when `m = 0`), and a
non-globally-Lipschitz composite witness on `EuclideanSpace ℝ (Fin 2)` with `m = 2` instantiating
Algorithm 4.1, Theorem 4.9, and Theorem 4.10 under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.19256».counterexample_thm4_10_ii`.
- `Papers.«arxiv-2411.19256».MaxNPGSeq.rates_theta_eq_one`,
  `Papers.«arxiv-2411.19256».MaxNPGSeq.rates_theta_ge_half`,
  `Papers.«arxiv-2411.19256».MaxNPGSeq.qLinear_q_maxIdx_theta_ge_half_of_m_eq_zero`,
  `Papers.«arxiv-2411.19256».MaxNPGSeq.rates_theta_lt_half`.
- `Papers.«arxiv-2411.19256».witness_maxNPG_nonGloballyLipschitz`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Theorem 4.10(i) (`\label{Thm:maxRate-of-Conv}`, line 2273): `MaxNPGSeq.rates_theta_eq_one`.
- Theorem 4.10(ii) (`\label{Thm:maxRate-of-Conv}`, line 2274) and monotone specialization (`m = 0`,
  line 2261): `counterexample_thm4_10_ii`, `MaxNPGSeq.rates_theta_ge_half`,
  `MaxNPGSeq.qLinear_q_maxIdx_theta_ge_half_of_m_eq_zero`.
- Theorem 4.10(iii) (`\label{Thm:maxRate-of-Conv}`, lines 2275–2280):
  `MaxNPGSeq.rates_theta_lt_half`.
- Joint intended-domain non-vacuity for Section 4 (`f(x) = (x₀⁴ + x₁⁴) / 4`,
  `g(x) = |x₀| + |x₁|` on `EuclideanSpace ℝ (Fin 2)`, `m = 2`):
  `witness_maxNPG_nonGloballyLipschitz`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Counterexample to Q-Linear Convergence of `{q(x^{l(k)})}` in Theorem 4.10(ii) -/

section CounterexampleThm410

private noncomputable abbrev fQuad : ℝ → ℝ := fun t ↦ t ^ 2 / 2
private noncomputable abbrev gNil : ℝ → EReal := fun _ ↦ (0 : EReal)

private lemma gradient_fQuad (x : ℝ) : gradient fQuad x = x := by
  have hd : HasDerivAt fQuad x x := by convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
  have hf : HasFDerivAt fQuad (InnerProductSpace.toDual ℝ ℝ x) x := by
    convert hd.hasFDerivAt using 1; ext; simp [InnerProductSpace.toDual_apply_apply]
  exact HasGradientAt.gradient hf

private lemma toReal_compositeObj_fQuad (x : ℝ) :
    (compositeObj fQuad gNil x).toReal = x ^ 2 / 2 := by
  rw [toReal_compositeObj (g := gNil) EReal.zero_ne_bot EReal.zero_ne_top,
    EReal.toReal_zero, add_zero]

private lemma proxGradAssumptions_fQuad : ProxGradAssumptions fQuad gNil := by
  rw [proxGradAssumptions_iff]
  refine ⟨(contDiff_id.pow 2).div_const 2, lowerSemicontinuous_const, ⟨0, ?_⟩,
    ⟨0, 0, fun _ ↦ by simp⟩,
    by rw [funext gradient_fQuad]; exact LipschitzWith.id.locallyLipschitz⟩
  rintro _ ⟨x, _, rfl⟩; dsimp only; rw [toReal_compositeObj_fQuad]; positivity

private lemma continuousOnEffDom_fQuad : ContinuousOnEffDom fQuad gNil := by
  rw [continuousOnEffDom_iff]
  exact ((continuous_pow 2).div_const 2).continuousOn.congr fun x _ ↦ toReal_compositeObj_fQuad x

private lemma innerLimitingSubdiff_gNil (x : ℝ) :
    VariationalAnalysis.innerLimitingSubdiff gNil x = {0} := by
  have hconv : Convex ℝ (VariationalAnalysis.epigraph gNil) := by
    intro p hp q hq a b ha hb _
    rw [VariationalAnalysis.mem_epigraph_iff] at hp hq ⊢
    change (0 : EReal) ≤ ↑p.2 at hp; change (0 : EReal) ≤ ↑q.2 at hq; change (0 : EReal) ≤ _
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    dsimp only [Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; nlinarith
  rw [innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv
    (fun _ ↦ EReal.zero_ne_bot) (by rw [mem_effDom_iff]; exact EReal.zero_lt_top)]
  ext η; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, EReal.toReal_zero, zero_add]
  refine ⟨fun h ↦ ?_, by rintro rfl _ _; simp⟩
  have h1 := h (x + η) (by rw [mem_effDom_iff]; exact EReal.zero_lt_top)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _)))

private lemma hasKLPropertyWith_fQuad :
    HasKLPropertyWith (compositeObj fQuad gNil) 0 1 Set.univ (powerDesingularizer 2 (1 / 2)) := by
  have hf_c1 : ContDiff ℝ 1 fQuad := (contDiff_id.pow 2).div_const 2
  have hsub : ∀ x : ℝ, VariationalAnalysis.innerLimitingSubdiff
      (compositeObj fQuad gNil) x = {x} := fun x ↦ by
    ext ξ; rw [mem_innerLimitingSubdiff_compositeObj_iff hf_c1, innerLimitingSubdiff_gNil,
      gradient_fQuad, Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  rw [hasKLPropertyWith_iff]
  refine ⟨⟨0, by rw [hsub]; exact Set.mem_singleton 0⟩, Filter.univ_mem,
    isKLDesingularizer_powerDesingularizer zero_lt_one two_pos ⟨by norm_num, by norm_num⟩, ?_⟩
  intro x _ _ _ hlt1 _
  rw [toReal_compositeObj_fQuad x, toReal_compositeObj_fQuad 0] at hlt1 ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    at hlt1 ⊢
  rw [hsub x, extInfDist_eq_coe_infDist_of_nonempty ⟨x, Set.mem_singleton x⟩,
    Metric.infDist_singleton, dist_zero_left, ← EReal.coe_mul, ← EReal.coe_one,
    EReal.coe_le_coe_iff, deriv_powerDesingularizer hlt1,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hlt1.le, ← Real.sqrt_eq_rpow,
    inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hlt1), one_mul, Real.norm_eq_abs]
  have hsqrt := Real.sqrt_le_sqrt (show x ^ 2 / 2 ≤ |x| ^ 2 by rw [sq_abs]; nlinarith [sq_nonneg x])
  rwa [Real.sqrt_sq (abs_nonneg x)] at hsqrt

private lemma isMinOn_proxLinearModel_fQuad {xk γ : ℝ} (hγ : 0 < γ) :
    IsMinOn (proxLinearModel fQuad gNil xk γ) Set.univ ((1 - 1 / γ) * xk) := fun y _ ↦ by
  change proxLinearModel fQuad gNil xk γ ((1 - 1 / γ) * xk) ≤ proxLinearModel fQuad gNil xk γ y
  rw [proxLinearModel_apply, proxLinearModel_apply]
  simp only [add_zero, EReal.coe_le_coe_iff, gradient_fQuad, Real.norm_eq_abs, sq_abs, inner,
    RCLike.re_to_real, star_trivial]
  have hdiff : (xk ^ 2 / 2 + (y - xk) * xk + γ / 2 * (y - xk) ^ 2) -
      (xk ^ 2 / 2 + ((1 - 1 / γ) * xk - xk) * xk + γ / 2 * ((1 - 1 / γ) * xk - xk) ^ 2) =
      (γ / 2) * (y - (1 - 1 / γ) * xk) ^ 2 := by field_simp [hγ.ne']; ring
  nlinarith [sq_nonneg (y - (1 - 1 / γ) * xk)]

private noncomputable def ceMaxX (k : ℕ) : ℝ :=
  if k % 2 = 0 then (-3 / 4 : ℝ) ^ (k / 2) else (1 / 2 : ℝ) * (-3 / 4 : ℝ) ^ (k / 2)

private noncomputable def ceMaxGamma0 (k : ℕ) : ℝ :=
  if k % 2 = 0 then 2 else 2 / 5

private lemma ceMaxX_even (n : ℕ) : ceMaxX (2 * n) = (-3 / 4 : ℝ) ^ n := by
  simp [ceMaxX]

private lemma ceMaxX_odd (n : ℕ) : ceMaxX (2 * n + 1) = (1 / 2 : ℝ) * (-3 / 4 : ℝ) ^ n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [ceMaxX, h1, h2]

private noncomputable def ceMaxSeq : MaxNPGSeq fQuad gNil :=
  ⟨2, by norm_num, 2 / 5, 2, by norm_num, by norm_num, 1, 1 / 2, ⟨by norm_num, by norm_num⟩,
    ceMaxX, by rw [mem_effDom_compositeObj_iff, mem_effDom_iff]; exact EReal.zero_lt_top,
    fun k ↦ 2 * (k / 2), fun k ↦ by omega, fun k ↦ by omega,
    fun k j hj ↦ by
      rw [toReal_compositeObj_fQuad, toReal_compositeObj_fQuad]
      have hj1 : j = 0 ∨ j = 1 := by omega
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · have hdiv : 2 * (2 * n / 2) = 2 * n := by omega
        rw [hdiv, ceMaxX_even]
        rcases hj1 with rfl | rfl
        · simp [ceMaxX_even]
        · cases n with
          | zero => simp at hj
          | succ n =>
            rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, ceMaxX_odd]
            have hpow : ((-3 / 4 : ℝ) ^ (n + 1)) ^ 2 = (9 / 16 : ℝ) * ((-3 / 4 : ℝ) ^ n) ^ 2 := by
              rw [pow_succ]; ring
            rw [hpow]; nlinarith [sq_nonneg ((-3 / 4 : ℝ) ^ n)]
      · have hdiv : 2 * ((2 * n + 1) / 2) = 2 * n := by omega
        rw [hdiv, ceMaxX_even]
        rcases hj1 with rfl | rfl
        · rw [Nat.sub_zero, ceMaxX_odd]; nlinarith [sq_nonneg ((-3 / 4 : ℝ) ^ n)]
        · rw [show 2 * n + 1 - 1 = 2 * n by omega, ceMaxX_even],
    ceMaxGamma0, fun k ↦ by dsimp [ceMaxGamma0]; split_ifs <;> constructor <;> norm_num,
    fun k i ↦ (1 - 1 / ((2 : ℝ) ^ i * ceMaxGamma0 k)) * ceMaxX k,
    fun k i ↦ isMinOn_proxLinearModel_fQuad (mul_pos (pow_pos two_pos i)
      (by dsimp [ceMaxGamma0]; split_ifs <;> norm_num)),
    fun _ ↦ 0,
    fun k ↦ by
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · have hm : (2 * n) % 2 = 0 := by omega
        rw [ceMaxX_odd, ceMaxX_even, pow_zero, one_mul, ceMaxGamma0,
          ite_eq_left_iff.2 (fun h ↦ absurd hm h)]; ring
      · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, ceMaxX_even, ceMaxX_odd, pow_zero, one_mul,
          ceMaxGamma0, ite_eq_right_iff.2 (fun h ↦ by omega), pow_succ]; ring,
    fun k ↦ by
      rw [toReal_compositeObj_fQuad, toReal_compositeObj_fQuad, pow_zero, one_mul]
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · have hm : (2 * n) % 2 = 0 := by omega
        have hdiv : 2 * (2 * n / 2) = 2 * n := by omega
        rw [hdiv, ceMaxX_odd, ceMaxX_even, ceMaxGamma0,
          ite_eq_left_iff.2 (fun h ↦ absurd hm h), Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ((-3 / 4 : ℝ) ^ n)]
      · have hdiv : 2 * ((2 * n + 1) / 2) = 2 * n := by omega
        rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, hdiv, ceMaxX_even, ceMaxX_even, ceMaxX_odd,
          ceMaxGamma0, ite_eq_right_iff.2 (fun h ↦ by omega), Real.norm_eq_abs, sq_abs]
        have hpow : (-3 / 4 : ℝ) ^ (n + 1) = (-3 / 4 : ℝ) ^ n * (-3 / 4 : ℝ) := pow_succ _ n
        rw [hpow]; nlinarith [sq_nonneg ((-3 / 4 : ℝ) ^ n)],
    fun _ _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩

/-- Counterexample to single-step Q-linear convergence of `{q(x^{l(k)})}` when `m ≥ 1` and
`θ = 1 / 2`: on `ℝ` with `f(x) = x ^ 2 / 2` and `g ≡ 0`, `compositeObj f g` satisfies
`ProxGradAssumptions`, `ContinuousOnEffDom`, and the Kurdyka–Łojasiewicz property at `0` with
`powerDesingularizer 2 (1 / 2)`, while a max-line-search sequence `S : MaxNPGSeq f g` with `m = 1`
converges to `0` with every even index in `S.indexSetK μ` and satisfies
`q(0) < q(x^{l(2 * n)}) = q(x^{l(2 * n + 1)})` for every `n : ℕ`, ruling out `ConvergesQLinearly`.
-/
theorem counterexample_thm4_10_ii :
    ∃ (S : MaxNPGSeq (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))),
      ProxGradAssumptions (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) ∧
      ContinuousOnEffDom (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) ∧
      HasKLPropertyWith (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)))
        0 1 Set.univ (powerDesingularizer 2 (1 / 2)) ∧
      S.m = 1 ∧
      Tendsto S.x atTop (𝓝 0) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) (S.δ * S.γMin), ∀ n : ℕ, 2 * n ∈ S.indexSetK μ) ∧
      (∀ n : ℕ,
        (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) 0).toReal <
          (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))
            (S.x (S.maxIdx (2 * n)))).toReal ∧
        (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))
            (S.x (S.maxIdx (2 * n + 1)))).toReal =
          (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))
            (S.x (S.maxIdx (2 * n)))).toReal) ∧
      ¬ ConvergesQLinearly
          (fun k ↦ (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))
            (S.x (S.maxIdx k))).toReal)
          (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) 0).toReal := by
  have hlim : Tendsto ceMaxSeq.x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ (k / 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((tendsto_atTop_atTop (f := fun k : ℕ ↦ k / 2)).2 fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow
    change ‖ceMaxX k‖ ≤ (3 / 4 : ℝ) ^ (k / 2)
    rw [Real.norm_eq_abs]; dsimp [ceMaxX]; split_ifs
    · rw [abs_pow, show |(-3 / 4 : ℝ)| = 3 / 4 by norm_num]
    · rw [abs_mul, abs_pow, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        show |(-3 / 4 : ℝ)| = 3 / 4 by norm_num]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (k / 2)]
  have hK : ∀ μ ∈ Set.Ioo (0 : ℝ) (ceMaxSeq.δ * ceMaxSeq.γMin), ∀ n : ℕ,
      2 * n ∈ ceMaxSeq.indexSetK μ := by
    intro μ hμ n
    rw [ceMaxSeq.mem_indexSetK_iff]
    change (μ / 2) * ‖ceMaxX (2 * n + 1) - ceMaxX (2 * n)‖ ^ 2 <
      (compositeObj fQuad gNil (ceMaxX (2 * ((2 * n + 1) / 2)))).toReal -
        (compositeObj fQuad gNil (ceMaxX (2 * n + 1))).toReal
    rw [show 2 * ((2 * n + 1) / 2) = 2 * n by omega, toReal_compositeObj_fQuad,
      toReal_compositeObj_fQuad, ceMaxX_even, ceMaxX_odd, Real.norm_eq_abs, sq_abs]
    have hμ_lt : μ < 1 / 5 := by
      have h : ceMaxSeq.δ * ceMaxSeq.γMin = 1 / 5 := by
        change (1 / 2 : ℝ) * (2 / 5) = 1 / 5; norm_num
      linarith [hμ.2]
    have hsq_pos : 0 < ((-3 / 4 : ℝ) ^ n) ^ 2 :=
      sq_pos_of_ne_zero (pow_ne_zero n (by norm_num))
    nlinarith
  have hplat : ∀ n : ℕ,
      (compositeObj fQuad gNil 0).toReal <
        (compositeObj fQuad gNil (ceMaxSeq.x (ceMaxSeq.maxIdx (2 * n)))).toReal ∧
      (compositeObj fQuad gNil (ceMaxSeq.x (ceMaxSeq.maxIdx (2 * n + 1)))).toReal =
        (compositeObj fQuad gNil (ceMaxSeq.x (ceMaxSeq.maxIdx (2 * n)))).toReal := fun n ↦ by
    have h1 : ceMaxSeq.maxIdx (2 * n) = 2 * n := by change 2 * (2 * n / 2) = 2 * n; omega
    have h2 : ceMaxSeq.maxIdx (2 * n + 1) = 2 * n := by
      change 2 * ((2 * n + 1) / 2) = 2 * n; omega
    rw [h1, h2]
    refine ⟨?_, rfl⟩
    change (compositeObj fQuad gNil 0).toReal < (compositeObj fQuad gNil (ceMaxX (2 * n))).toReal
    rw [toReal_compositeObj_fQuad, toReal_compositeObj_fQuad, ceMaxX_even]
    have hsq_pos : 0 < ((-3 / 4 : ℝ) ^ n) ^ 2 :=
      sq_pos_of_ne_zero (pow_ne_zero n (by norm_num))
    linarith [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]
  refine ⟨ceMaxSeq, proxGradAssumptions_fQuad, continuousOnEffDom_fQuad, hasKLPropertyWith_fQuad,
    rfl, hlim, hK, hplat, ?_⟩
  intro hq
  obtain ⟨c, hc, hev⟩ := convergesQLinearly_iff_exists_norm_le.1 hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hstep := hN (2 * N) (by omega)
  obtain ⟨hpos, heq⟩ := hplat N
  rw [heq, Real.norm_of_nonneg (sub_pos.2 hpos).le] at hstep
  nlinarith [sub_pos.2 hpos, hc.2]

end CounterexampleThm410

/-! ### 2. Convergence Rates Under Power KL Desingularizers -/

section MaxKLRates

private lemma rpow_le_rpow_of_le_one_max {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : t ^ b ≤ t ^ a := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [Real.zero_rpow (ha.trans_le hab).ne', Real.zero_rpow ha.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos ht1 hab

private lemma convergesRLinearly_sub_zero_iff {u : ℕ → ℝ} {L : ℝ} :
    Optimization.ConvergesRLinearlyTo u L ↔
      Optimization.ConvergesRLinearlyTo (fun k ↦ u k - L) 0 := by
  rw [Optimization.convergesRLinearlyTo_iff_exists_norm_le,
    Optimization.convergesRLinearlyTo_iff_exists_norm_le]
  simp only [sub_zero]

private lemma convergesRLinearly_of_rLinear_delayed_sqrt {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} {xBar : X} {M : ℕ → ℝ} {B : ℝ} {d N : ℕ}
    (hB : 0 < B) (hM_rlin : Optimization.ConvergesRLinearlyTo M 0)
    (hM_nn : ∀ k, 0 ≤ M k) (hNd : d ≤ N)
    (htail : ∀ k ≥ N, ‖x k - xBar‖ ≤ B * Real.sqrt (M (k - d))) :
    Optimization.ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyRoot x xBar := by
  obtain ⟨μ, hμ, C₀, hC₀, k₀, hk₀⟩ :=
    Optimization.convergesRLinearlyTo_iff_exists_norm_le.1 hM_rlin
  let r : ℝ := Real.sqrt μ
  have hr_pos : 0 < r := Real.sqrt_pos.2 hμ.1
  have hr_lt : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hμ.1.le hμ.2
  have hsqrt_pow : ∀ k : ℕ, Real.sqrt (μ ^ k) = r ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hμ.1.le k), ih]
  let C₁ : ℝ := C₀ / μ ^ d
  have hC₁_pos : 0 < C₁ := div_pos hC₀ (pow_pos hμ.1 d)
  have hrlin : Optimization.ConvergesRLinearlyTo x xBar := by
    refine Optimization.convergesRLinearlyTo_of_eventually_le hr_pos hr_lt
      (C := B * Real.sqrt C₁) ?_
    filter_upwards [eventually_ge_atTop (max N (k₀ + d))] with k hk
    have hkN : N ≤ k := (le_max_left N _).trans hk
    have hkd : k₀ ≤ k - d := by have := (le_max_right N (k₀ + d)).trans hk; omega
    have hM_le : M (k - d) ≤ C₀ * μ ^ (k - d) := by
      have h1 := hk₀ (k - d) hkd
      rwa [sub_zero, Real.norm_of_nonneg (hM_nn (k - d))] at h1
    have hpow_eq : μ ^ (k - d) = μ ^ k / μ ^ d := by
      have hdk : d ≤ k := hNd.trans hkN
      rw [eq_div_iff (pow_ne_zero d hμ.1.ne'), ← pow_add, Nat.sub_add_cancel hdk]
    have hM_le' : M (k - d) ≤ C₁ * μ ^ k := by
      rw [hpow_eq] at hM_le; dsimp [C₁]; linarith [show C₀ * (μ ^ k / μ ^ d) = C₀ / μ ^ d * μ ^ k
        by ring]
    have hsqrt_le : Real.sqrt (M (k - d)) ≤ Real.sqrt C₁ * r ^ k := by
      have hs := Real.sqrt_le_sqrt hM_le'; rwa [Real.sqrt_mul hC₁_pos.le, hsqrt_pow k] at hs
    rw [dist_eq_norm]
    exact (htail k hkN).trans ((mul_le_mul_of_nonneg_left hsqrt_le hB.le).trans_eq (by ring))
  exact ⟨hrlin, convergesRLinearlyRoot_iff_convergesRLinearlyTo.2 hrlin⟩

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

private lemma step_sq_le_q_diff_rate (S : MaxNPGSeq f g) (p : ℕ) :
    (S.δ * (S.γMin / 2)) * ‖S.x (p + 1) - S.x p‖ ^ 2 ≤
      (compositeObj f g (S.x (S.maxIdx p))).toReal - (compositeObj f g (S.x (p + 1))).toReal := by
  have h1 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (S.γMin_le_γ p) zero_le_two) S.hδ.1.le
  linarith [S.haccept_γ p, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖S.x (p + 1) - S.x p‖)]

private lemma eventually_const_of_q_maxIdx_eq_rate (S : MaxNPGSeq f g) {qBar : ℝ}
    (hq_ge : ∀ k, qBar ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal)
    {kBar : ℕ} (hkBar : (compositeObj f g (S.x (S.maxIdx kBar))).toReal = qBar) :
    ∀ j ≥ kBar, S.x (j + 1) = S.x j := by
  have hq_eq : ∀ k ≥ kBar, (compositeObj f g (S.x (S.maxIdx k))).toReal = qBar := fun k hk ↦
    le_antisymm ((S.q_maxIdx_antitone hk).trans_eq hkBar) (hq_ge k)
  intro j hj; by_contra hne
  have hc_pos : 0 < S.δ * (S.γMin / 2) := mul_pos S.hδ.1 (half_pos S.hγMin)
  have hq_lt0 : (compositeObj f g (S.x (j + 1))).toReal < qBar := by
    have h1 := step_sq_le_q_diff_rate S j; rw [hq_eq j hj] at h1
    nlinarith [sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))]
  have hlt_all : ∀ t : ℕ, (compositeObj f g (S.x (j + 1 + t))).toReal < qBar := fun t ↦ by
    induction t with
    | zero => simpa using hq_lt0
    | succ t ih =>
      by_cases heq : S.x (j + 1 + (t + 1)) = S.x (j + 1 + t)
      · rwa [heq]
      · have h1 := step_sq_le_q_diff_rate S (j + 1 + t)
        rw [hq_eq (j + 1 + t) (by omega), show j + 1 + t + 1 = j + 1 + (t + 1) by omega] at h1
        nlinarith [sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 heq))]
  let k' := j + 1 + S.m
  have hlo := S.hmaxIdx_lo k'; have hhi := S.hmaxIdx_hi k'
  have heq_idx : S.maxIdx k' = j + 1 + (S.maxIdx k' - (j + 1)) := by dsimp [k'] at hlo hhi ⊢; omega
  have hcontra := hlt_all (S.maxIdx k' - (j + 1))
  rw [← heq_idx, hq_eq k' (by dsimp [k']; omega)] at hcontra; exact lt_irrefl _ hcontra

private lemma maxPowerKL_stride_setup [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ θ : ℝ} {U : Set X} (hκ : 0 < κ) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ θ)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      (∀ k, (compositeObj f g xBar).toReal ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal) ∧
      ∃ (C₁ C₂ C : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C ∧ 2 * S.m + 1 ≤ N₀ ∧
        ∀ k ≥ N₀,
          (compositeObj f g (S.x (S.maxIdx (k - (2 * S.m + 1))))).toReal -
            (compositeObj f g xBar).toReal ≤ 1 ∧
          ‖S.x k - xBar‖ ≤
            C₁ * Real.sqrt ((compositeObj f g (S.x (S.maxIdx (k - (2 * S.m + 1))))).toReal -
              (compositeObj f g xBar).toReal) +
            C₂ * κ * ((compositeObj f g (S.x (S.maxIdx (k - (2 * S.m + 1))))).toReal -
              (compositeObj f g xBar).toReal) ^ θ ∧
          (0 < (compositeObj f g (S.x (S.maxIdx (k + (S.m + 1))))).toReal -
              (compositeObj f g xBar).toReal →
            ((compositeObj f g (S.x (S.maxIdx (k + (S.m + 1))))).toReal -
                (compositeObj f g xBar).toReal) ^ (2 * (1 - θ)) ≤
              C * ((compositeObj f g (S.x (S.maxIdx k))).toReal -
                (compositeObj f g (S.x (S.maxIdx (k + (S.m + 1))))).toReal)) := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  have hq_lim := (S.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero hAss hCont hφ hlim).2.2
  have hM_lim : Tendsto (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar)
      atTop (𝓝 0) := by
    have h1 := hq_lim.sub (tendsto_const_nhds (x := qBar))
    rwa [show (compositeObj f g xBar).toReal - qBar = 0 by dsimp [qBar]; ring] at h1
  have hq_ge : ∀ k, qBar ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal := fun k ↦
    le_of_tendsto hq_lim (eventually_atTop.2 ⟨k, fun _ hkm ↦ S.q_maxIdx_antitone hkm⟩)
  obtain ⟨C₁, C₂, K₀, hC₁, hC₂, _, _, hx_lim, htail⟩ :=
    S.finite_length_and_tail_bound_of_KL hAss hCont hφ hlim hKL
  obtain ⟨Lρ, hLρ, hlip⟩ := lipschitzOnWith_gradient_closedBall hAss.locallyLipschitz_grad xBar 1
  obtain ⟨γBar, hγBar_pos, hγBar⟩ := S.exists_gamma_bound_on_ball hAss xBar zero_lt_one
  have h2half : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  obtain ⟨K₁, hK₁⟩ := S.extInfDist_subdiff_le hAss hCont xBar (ρ := 1 / 2) (Lρ := Lρ)
    (γBar := γBar) (by norm_num) hLρ (by rw [h2half]; exact hlip.mono Set.inter_subset_left)
    (fun k hk ↦ by rw [h2half] at hk; exact hγBar k hk.1)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
    (hx_lim.eventually (Metric.closedBall_mem_nhds xBar (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.1 (hM_lim.eventually (Iic_mem_nhds zero_lt_one))
  let G : ℝ := γBar + Lρ
  have hG_pos : 0 < G := add_pos hγBar_pos hLρ
  let c₀ : ℝ := S.δ * (S.γMin / 2)
  have hc₀_pos : 0 < c₀ := mul_pos S.hδ.1 (half_pos S.hγMin)
  let C : ℝ := (κ * θ * G) ^ 2 / c₀
  have hC_pos : 0 < C := div_pos (sq_pos_of_pos (mul_pos (mul_pos hκ hθ.1) hG_pos)) hc₀_pos
  let N₀ : ℕ := max (max K₀ (K₁ + 1)) (max (K₂ + 1) K₃) + (2 * S.m + 1)
  refine ⟨hx_lim, hq_ge, C₁, C₂, C, N₀, hC₁, hC₂, hC_pos, by dsimp [N₀]; omega, fun k hk ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := by dsimp [N₀] at hk; omega
  have hdelK₃ : K₃ ≤ k - (2 * S.m + 1) := by dsimp [N₀] at hk; omega
  obtain ⟨_, _, _, hnorm_le⟩ := htail k hkK₀
  rw [powerDesingularizer_of_nonneg hθ.1 (sub_nonneg.2 (hq_ge (k - (2 * S.m + 1)))),
    ← mul_assoc] at hnorm_le
  refine ⟨hK₃ _ hdelK₃, hnorm_le, fun hM_pos ↦ ?_⟩
  let s : ℕ := S.m + 1
  let l : ℕ := S.maxIdx (k + s)
  have hl_lo : k + 1 ≤ l := by
    have h := S.hmaxIdx_lo (k + s)
    have hmin : min (k + s) S.m = S.m := Nat.min_eq_right (by dsimp [s]; omega)
    rw [hmin] at h; dsimp [l, s] at h ⊢; omega
  have hl1_eq : (l - 1) + 1 = l := by omega
  have hdesc : c₀ * ‖S.x l - S.x (l - 1)‖ ^ 2 ≤
      (compositeObj f g (S.x (S.maxIdx k))).toReal - (compositeObj f g (S.x l)).toReal := by
    have h1 := step_sq_le_q_diff_rate S (l - 1)
    rw [hl1_eq] at h1
    have hanti := S.q_maxIdx_antitone (show k ≤ l - 1 by omega)
    dsimp [c₀]; linarith
  have hl_K₀ : K₀ ≤ l := by omega
  have hks_K₀ : K₀ ≤ k + s := by omega
  have hsub : extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x l)) ≤
      (((G * ‖S.x l - S.x (l - 1)‖ : ℝ) : EReal)) := by
    have h1 := hK₁ (l - 1) (by dsimp [N₀] at hk; omega) (hK₂ (l - 1) (by dsimp [N₀] at hk; omega))
    rwa [hl1_eq] at h1
  obtain ⟨hne_sub, hinf_le⟩ := nonempty_and_infDist_le_of_extInfDist_le_coe hsub
  have htop : compositeObj f g (S.x l) ≠ ⊤ :=
    mem_effDom_iff_ne_top.1 (mem_effDom_compositeObj_iff.2 (S.x_mem_effDom_g l))
  have hkl1 := hKL.one_le_deriv_mul_infDist (htail l hl_K₀).1 (hAss.q_ne_bot _) htop
    (sub_pos.1 hM_pos) (by linarith [(htail (k + s) hks_K₀).2.2.1]) hne_sub
  have hd_pos := (hasKLPropertyWith_iff.1 hKL).2.2.1.deriv_pos
    ⟨hM_pos, (htail (k + s) hks_K₀).2.2.1⟩
  have hkl2 := hkl1.trans (mul_le_mul_of_nonneg_left hinf_le hd_pos.le)
  rw [deriv_powerDesingularizer hM_pos] at hkl2
  set Δ : ℝ := (compositeObj f g (S.x l)).toReal - qBar
  have hpow_pos : 0 < Δ ^ (1 - θ) := Real.rpow_pos_of_pos hM_pos _
  have hmul := mul_le_mul_of_nonneg_left hkl2 hpow_pos.le
  have hexp : Δ ^ (1 - θ) * Δ ^ (θ - 1) = 1 := by
    rw [← Real.rpow_add hM_pos, show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero]
  have hcancel : Δ ^ (1 - θ) * (κ * θ * Δ ^ (θ - 1) * (G * ‖S.x l - S.x (l - 1)‖)) =
      (κ * θ * G) * ‖S.x l - S.x (l - 1)‖ := by
    calc Δ ^ (1 - θ) * (κ * θ * Δ ^ (θ - 1) * (G * ‖S.x l - S.x (l - 1)‖))
        = (κ * θ * G) * ((Δ ^ (1 - θ) * Δ ^ (θ - 1)) * ‖S.x l - S.x (l - 1)‖) := by ring
      _ = (κ * θ * G) * ‖S.x l - S.x (l - 1)‖ := by rw [hexp, one_mul]
  rw [mul_one, hcancel] at hmul
  have hsq : (Δ ^ (1 - θ)) ^ 2 ≤ (κ * θ * G) ^ 2 * ‖S.x l - S.x (l - 1)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ hpow_pos.le hmul 2; rwa [mul_pow] at h1
  have hlhs : (Δ ^ (1 - θ)) ^ 2 = Δ ^ (2 * (1 - θ)) := by
    rw [← Real.rpow_natCast (Δ ^ (1 - θ)) 2, ← Real.rpow_mul hM_pos.le]; congr 1; ring
  have hdesc_div : ‖S.x l - S.x (l - 1)‖ ^ 2 ≤
      ((compositeObj f g (S.x (S.maxIdx k))).toReal - (compositeObj f g (S.x l)).toReal) / c₀ :=
    (le_div_iff₀ hc₀_pos).2 (by linarith)
  rw [hlhs] at hsq
  exact hsq.trans ((mul_le_mul_of_nonneg_left hdesc_div (sq_nonneg _)).trans_eq
    (by dsimp [C]; ring))

namespace MaxNPGSeq

/-- Finite-step termination in the `θ = 1` regime: in a finite-dimensional real Hilbert space
under `ProxGradAssumptions f g` and `ContinuousOnEffDom f g`, if a max-line-search sequence
`S : MaxNPGSeq f g` (with any window size `m : ℕ`) has an accumulation point `xBar` at which
`compositeObj f g` satisfies the Kurdyka–Łojasiewicz property with `powerDesingularizer κ 1`
(`κ > 0`), then both `k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal` and `S.x` reach their
limits in finitely many steps. -/
theorem rates_theta_eq_one [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ : ℝ} {U : Set X} (hκ : 0 < κ)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ 1)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      ∃ K : ℕ, ∀ k ≥ K,
        (compositeObj f g (S.x (S.maxIdx k))).toReal = (compositeObj f g xBar).toReal ∧
        S.x k = xBar := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  obtain ⟨hx_lim, hq_ge, _, _, C, N₀, _, _, hC_pos, _, hN₀⟩ :=
    maxPowerKL_stride_setup S hAss hCont hφ hlim hκ ⟨zero_lt_one, le_rfl⟩ hKL
  let M : ℕ → ℝ := fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar
  have hstep : ∀ k ≥ N₀, 0 < M (k + (S.m + 1)) → 1 / C ≤ M k - M (k + (S.m + 1)) := by
    intro k hk hpos
    have h1 := (hN₀ k hk).2.2 hpos
    rw [sub_self, mul_zero, Real.rpow_zero] at h1
    rw [div_le_iff₀' hC_pos]; dsimp [M]; linarith
  obtain ⟨K, _, hK⟩ := exists_eq_zero_of_stride_step_lower (Δ := M) (s := S.m + 1) (N := N₀)
    (Nat.succ_pos S.m) (one_div_pos.2 hC_pos) (fun k _ ↦ sub_nonneg.2 (hq_ge k))
    (fun k _ ↦ sub_le_sub_right (S.q_maxIdx_antitone (Nat.le_succ k)) qBar) hstep
  have hqK : (compositeObj f g (S.x (S.maxIdx K))).toReal = qBar := sub_eq_zero.1 (hK K le_rfl)
  have hx_step := eventually_const_of_q_maxIdx_eq_rate S hq_ge hqK
  have hx_const : ∀ k ≥ K, S.x k = S.x K := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc, hx_step (K + d) (by omega), ih (by omega)]
  have hxBar_eq : S.x K = xBar := tendsto_nhds_unique tendsto_const_nhds
    (hx_lim.congr' ((eventually_ge_atTop K).mono hx_const))
  exact ⟨hx_lim, K, fun k hk ↦ ⟨sub_eq_zero.1 (hK k hk), (hx_const k hk).trans hxBar_eq⟩⟩

/-- Linear convergence rates in the `θ ∈ [1 / 2, 1)` regime: in a finite-dimensional real Hilbert
space under `ProxGradAssumptions f g` and `ContinuousOnEffDom f g`, if a max-line-search sequence
`S : MaxNPGSeq f g` (with any window size `m : ℕ`) has an accumulation point `xBar` at which
`compositeObj f g` satisfies the Kurdyka–Łojasiewicz property with `powerDesingularizer κ θ`
(`κ > 0`, `θ ∈ Set.Ico (1 / 2) 1`), then `S.x` converges to `xBar`,
`k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal` contracts Q-linearly with stride `S.m + 1`
(and hence converges R-linearly to `(compositeObj f g xBar).toReal`), and `S.x` converges
R-linearly to `xBar`. -/
theorem rates_theta_ge_half [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ θ : ℝ} {U : Set X} (hκ : 0 < κ) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ θ)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        (compositeObj f g (S.x (S.maxIdx (k + (S.m + 1))))).toReal -
            (compositeObj f g xBar).toReal ≤
          c * ((compositeObj f g (S.x (S.maxIdx k))).toReal -
            (compositeObj f g xBar).toReal)) ∧
      Optimization.ConvergesRLinearlyTo
        (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) (compositeObj f g xBar).toReal ∧
      ConvergesRLinearlyRoot
        (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) (compositeObj f g xBar).toReal ∧
      Optimization.ConvergesRLinearlyTo S.x xBar ∧
      ConvergesRLinearlyRoot S.x xBar := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  obtain ⟨hx_lim, hq_ge, C₁, C₂, C, N₀, hC₁, hC₂, hC_pos, hN₀_ge, hN₀⟩ :=
    maxPowerKL_stride_setup S hAss hCont hφ hlim hκ ⟨hθ_pos, hθ.2.le⟩ hKL
  let M : ℕ → ℝ := fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ sub_nonneg.2 (hq_ge k)
  have hM_anti : Antitone M := fun _ _ hab ↦ sub_le_sub_right (S.q_maxIdx_antitone hab) qBar
  let c : ℝ := C / (1 + C)
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hC_pos (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hcontract : ∀ k ≥ N₀, M (k + (S.m + 1)) ≤ c * M k := fun k hk ↦ by
    have hle_diff : M (k + (S.m + 1)) ≤ C * (M k - M (k + (S.m + 1))) := by
      rcases eq_or_lt_of_le (hM_nn (k + (S.m + 1))) with heq | hpos
      · rw [← heq, sub_zero]; exact mul_nonneg hC_pos.le (hM_nn k)
      · have hle1 : M (k + (S.m + 1)) ≤ 1 :=
          (hM_anti (show k - (2 * S.m + 1) ≤ k + (S.m + 1) by omega)).trans (hN₀ k hk).1
        have hexp_le : M (k + (S.m + 1)) ≤ M (k + (S.m + 1)) ^ (2 * (1 - θ)) := by
          simpa only [Real.rpow_one] using rpow_le_rpow_of_le_one_max (b := 1) hpos.le hle1
            (mul_pos two_pos (sub_pos.2 hθ.2)) (by linarith [hθ.1])
        have hstep := (hN₀ k hk).2.2 hpos
        dsimp [M] at hexp_le ⊢; linarith
    dsimp [c]; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + C)]; linarith
  have hM_rlin : Optimization.ConvergesRLinearlyTo M 0 :=
    convergesRLinearlyTo_of_stride_contraction (Nat.succ_pos S.m) hc_mem.1 hc_mem.2
      (fun k _ ↦ hM_nn k) (fun k _ ↦ hM_anti (Nat.le_succ k)) hcontract
  have hq_rlin : Optimization.ConvergesRLinearlyTo
      (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) qBar :=
    convergesRLinearly_sub_zero_iff.2 hM_rlin
  let B : ℝ := C₁ + C₂ * κ
  have hB : 0 < B := add_pos hC₁ (mul_pos hC₂ hκ)
  have htail_B : ∀ k ≥ N₀, ‖S.x k - xBar‖ ≤ B * Real.sqrt (M (k - (2 * S.m + 1))) := fun k hk ↦ by
    obtain ⟨hM_le1, hnorm_le, _⟩ := hN₀ k hk
    have hrpow_le : (M (k - (2 * S.m + 1))) ^ θ ≤ Real.sqrt (M (k - (2 * S.m + 1))) := by
      rw [Real.sqrt_eq_rpow]
      exact rpow_le_rpow_of_le_one_max (hM_nn _) hM_le1 (by norm_num) hθ.1
    exact hnorm_le.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hrpow_le (mul_pos hC₂ hκ).le)).trans_eq (by dsimp [B]; ring))
  obtain ⟨hx_rlin, hx_root⟩ :=
    convergesRLinearly_of_rLinear_delayed_sqrt hB hM_rlin hM_nn hN₀_ge htail_B
  exact ⟨hx_lim, ⟨c, hc_mem, N₀, hcontract⟩, hq_rlin,
    convergesRLinearlyRoot_iff_convergesRLinearlyTo.2 hq_rlin, hx_rlin, hx_root⟩

/-- Monotone specialization (`S.m = 0`) in the `θ ∈ [1 / 2, 1)` regime: when `S.m = 0`, the
stride-`(S.m + 1)` contraction reduces to single-step Q-linear convergence of
`k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal` to `(compositeObj f g xBar).toReal`. -/
theorem qLinear_q_maxIdx_theta_ge_half_of_m_eq_zero [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ θ : ℝ} {U : Set X} (hκ : 0 < κ) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ θ))
    (hm : S.m = 0) :
    ConvergesQLinearly
      (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) (compositeObj f g xBar).toReal := by
  have hq_lim := (S.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero hAss hCont hφ hlim).2.2
  have hq_ge : ∀ k, (compositeObj f g xBar).toReal ≤
      (compositeObj f g (S.x (S.maxIdx k))).toReal := fun k ↦
    le_of_tendsto hq_lim (eventually_atTop.2 ⟨k, fun _ hkm ↦ S.q_maxIdx_antitone hkm⟩)
  obtain ⟨_, ⟨c, hc, K, hK⟩, _⟩ := S.rates_theta_ge_half hAss hCont hφ hlim hκ hθ hKL
  refine convergesQLinearly_iff_exists_norm_le.2 ⟨c, hc, eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (sub_nonneg.2 (hq_ge (k + 1))),
    Real.norm_of_nonneg (sub_nonneg.2 (hq_ge k))]
  simpa only [hm, zero_add] using hK k hk

/-- Sublinear polynomial convergence rates in the `θ ∈ (0, 1 / 2)` regime: in a finite-dimensional
real Hilbert space under `ProxGradAssumptions f g` and `ContinuousOnEffDom f g`, if a
max-line-search sequence `S : MaxNPGSeq f g` (with any window size `m : ℕ`) has an accumulation
point `xBar` at which `compositeObj f g` satisfies the Kurdyka–Łojasiewicz property with
`powerDesingularizer κ θ` (`κ > 0`, `θ ∈ Set.Ioo 0 (1 / 2)`), then `S.x` converges to `xBar` and
there exist `η₁, η₂ > 0` and `K : ℕ` such that
`(compositeObj f g (S.x (S.maxIdx k))).toReal - (compositeObj f g xBar).toReal ≤
η₁ * k ^ (-(1 / (1 - 2 * θ)))` and `‖S.x k - xBar‖ ≤ η₂ * k ^ (-(θ / (1 - 2 * θ)))` for all
`k ≥ K`. -/
theorem rates_theta_lt_half [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ θ : ℝ} {U : Set X} (hκ : 0 < κ) (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ θ)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      ∃ (η₁ η₂ : ℝ) (K : ℕ), 0 < η₁ ∧ 0 < η₂ ∧
        ∀ k ≥ K,
          (compositeObj f g (S.x (S.maxIdx k))).toReal - (compositeObj f g xBar).toReal ≤
            η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * θ))) ∧
          ‖S.x k - xBar‖ ≤ η₂ * (k : ℝ) ^ (-(θ / (1 - 2 * θ))) := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  have hθ_le1 : θ ≤ 1 := hθ.2.le.trans (by norm_num)
  obtain ⟨hx_lim, hq_ge, C₁, C₂, C, N₀, hC₁, hC₂, _, _, hN₀⟩ :=
    maxPowerKL_stride_setup S hAss hCont hφ hlim hκ ⟨hθ.1, hθ_le1⟩ hKL
  let M : ℕ → ℝ := fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ sub_nonneg.2 (hq_ge k)
  have hM_anti : Antitone M := fun _ _ hab ↦ sub_le_sub_right (S.q_maxIdx_antitone hab) qBar
  let α : ℝ := 2 * (1 - θ)
  have hα_gt1 : 1 < α := by dsimp [α]; linarith [hθ.2]
  have hα_sub : α - 1 = 1 - 2 * θ := by dsimp [α]; ring
  have h12θ_pos : 0 < 1 - 2 * θ := by linarith [hθ.2]
  obtain ⟨η₁, K₁, hη₁, hK₁⟩ :=
    rpow_sub_stride_rate_gt_one (Δ := M) (C := C) (s := S.m + 1) (N := N₀)
      (Nat.succ_pos S.m) hα_gt1 (fun k _ ↦ hM_nn k) (fun k _ ↦ hM_anti (Nat.le_succ k))
      (fun k hk ↦ (hM_anti (Nat.sub_le k (2 * S.m + 1))).trans (hN₀ k hk).1)
      (fun k hk hpos ↦ by
        have h1 := (hN₀ k hk).2.2 hpos
        dsimp [M, α, qBar]; linarith)
  let B : ℝ := C₁ + C₂ * κ
  have hB : 0 < B := add_pos hC₁ (mul_pos hC₂ hκ)
  let η₂ : ℝ := B * (η₁ * (2 : ℝ) ^ (1 / (1 - 2 * θ))) ^ θ
  have hη₂ : 0 < η₂ := mul_pos hB (Real.rpow_pos_of_pos (mul_pos hη₁ (by positivity)) _)
  let d : ℕ := 2 * S.m + 1
  let K : ℕ := max (max N₀ (K₁ + d)) (2 * d)
  refine ⟨hx_lim, η₁, η₂, K, hη₁, hη₂, fun k hk ↦ ?_⟩
  have hkN₀ : N₀ ≤ k := ((le_max_left N₀ _).trans (le_max_left _ _)).trans hk
  have hkK₁ : K₁ ≤ k := by have := ((le_max_right N₀ _).trans (le_max_left _ _)).trans hk; omega
  have hkdK₁ : K₁ ≤ k - d := by
    have := ((le_max_right N₀ _).trans (le_max_left _ _)).trans hk; omega
  have hk_rate : M k ≤ η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * θ))) := by
    have h1 := hK₁ k hkK₁; rwa [hα_sub] at h1
  have hkd_rate : M (k - d) ≤ η₁ * ((k - d : ℕ) : ℝ) ^ (-(1 / (1 - 2 * θ))) := by
    have h1 := hK₁ (k - d) hkdK₁; rwa [hα_sub] at h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by dsimp [K, d] at hk; omega)
  have hkd_ge : (k : ℝ) / 2 ≤ ((k - d : ℕ) : ℝ) := by
    have h2d : 2 * d ≤ k := (le_max_right _ _).trans hk
    have hnat : k ≤ 2 * (k - d) := by omega
    have hr : (k : ℝ) ≤ 2 * ((k - d : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hkd_pos : (0 : ℝ) < ((k - d : ℕ) : ℝ) := lt_of_lt_of_le (half_pos hk_pos) hkd_ge
  have hpow_shift : ((k - d : ℕ) : ℝ) ^ (-(1 / (1 - 2 * θ))) ≤
      (2 : ℝ) ^ (1 / (1 - 2 * θ)) * (k : ℝ) ^ (-(1 / (1 - 2 * θ))) := by
    have hinv : ((k - d : ℕ) : ℝ)⁻¹ ≤ ((k : ℝ) / 2)⁻¹ :=
      (inv_le_inv₀ hkd_pos (half_pos hk_pos)).2 hkd_ge
    rw [Real.rpow_neg hkd_pos.le, ← Real.inv_rpow hkd_pos.le, Real.rpow_neg hk_pos.le,
      ← div_eq_mul_inv]
    have h1 := Real.rpow_le_rpow (inv_nonneg.2 hkd_pos.le) hinv (one_div_pos.2 h12θ_pos).le
    rw [inv_div, Real.div_rpow two_pos.le hk_pos.le] at h1
    exact h1
  have hMd_le : M (k - d) ≤ (η₁ * (2 : ℝ) ^ (1 / (1 - 2 * θ))) * (k : ℝ) ^ (-(1 / (1 - 2 * θ))) :=
    hkd_rate.trans ((mul_le_mul_of_nonneg_left hpow_shift hη₁.le).trans_eq (by ring))
  obtain ⟨hMd_le1, hnorm_le, _⟩ := hN₀ k hkN₀
  have hsqrt_le : Real.sqrt (M (k - d)) ≤ (M (k - d)) ^ θ := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_le_one_max (hM_nn _) hMd_le1 hθ.1 hθ.2.le
  have hnorm_B : ‖S.x k - xBar‖ ≤ B * (M (k - d)) ^ θ :=
    hnorm_le.trans ((add_le_add (mul_le_mul_of_nonneg_left hsqrt_le hC₁.le) le_rfl).trans_eq
      (by dsimp [B]; ring))
  have hrpow_θ := Real.rpow_le_rpow (hM_nn (k - d)) hMd_le hθ.1.le
  rw [Real.mul_rpow (mul_pos hη₁ (by positivity)).le (Real.rpow_nonneg hk_pos.le _),
    ← Real.rpow_mul hk_pos.le, show -(1 / (1 - 2 * θ)) * θ = -(θ / (1 - 2 * θ)) by ring] at hrpow_θ
  exact ⟨hk_rate, hnorm_B.trans
    ((mul_le_mul_of_nonneg_left hrpow_θ hB.le).trans_eq (by dsimp [η₂]; ring))⟩

end MaxNPGSeq

end MaxKLRates

/-! ### 3. Non-Globally-Lipschitz `Fin 2` Non-Vacuity Witness for Section 4 -/

section MaxNonVacuityWitness

private noncomputable def maxWitF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 ^ 4 + x 1 ^ 4) / 4

private def maxWitG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((|x 0| + |x 1| : ℝ) : EReal)

private noncomputable def maxWitGradVec (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (x 0 ^ 3) • EuclideanSpace.single 0 (1 : ℝ) + (x 1 ^ 3) • EuclideanSpace.single 1 (1 : ℝ)

private lemma contDiff_maxWitF : ContDiff ℝ 1 maxWitF := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((hp0.pow 4).add (hp1.pow 4)).div_const 4

private lemma gradient_maxWitF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient maxWitF x = maxWitGradVec x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hdf0 : HasFDerivAt maxWitF
      ((1 / 4 : ℝ) •
        ((4 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ (4 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (4 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) ^ (4 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    (((hp0.pow 4).add (hp1.pow 4)).const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp [maxWitF, Pi.add_apply]; ring)
  have hder : (1 / 4 : ℝ) •
      ((4 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ (4 - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (4 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) ^ (4 - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (maxWitGradVec x) := by
    ext v
    simp only [maxWitGradVec, InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul, smul_apply, add_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hder] at hdf0
  exact HasGradientAt.gradient hdf0

private lemma locallyLipschitz_gradient_maxWitF : LocallyLipschitz (gradient maxWitF) := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hcd : ContDiff ℝ 1 maxWitGradVec :=
    ((hp0.pow 3).smul contDiff_const).add ((hp1.pow 3).smul contDiff_const)
  rw [funext gradient_maxWitF]; exact hcd.locallyLipschitz

private lemma not_lipschitzWith_gradient_maxWitF :
    ¬ ∃ L : ℝ≥0, LipschitzWith L (gradient maxWitF) := by
  rintro ⟨L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let t : ℝ := (L : ℝ) + 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let x : EuclideanSpace ℝ (Fin 2) := t • e₀
  have hgx : gradient maxWitF x = (t ^ 3) • e₀ := by
    rw [gradient_maxWitF]; simp [maxWitGradVec, x, e₀]
  have hg0 : gradient maxWitF 0 = 0 := by rw [gradient_maxWitF]; simp [maxWitGradVec]
  have hlip := hL.dist_le_mul x 0
  rw [hgx, hg0, dist_zero_right, dist_zero_right, norm_smul, norm_smul, he₀_norm, mul_one,
    mul_one, Real.norm_of_nonneg (pow_nonneg ht_pos.le 3), Real.norm_of_nonneg ht_pos.le] at hlip
  have ht2 : (L : ℝ) < t ^ 2 := by dsimp [t]; nlinarith [NNReal.coe_nonneg L]
  have ht3 := mul_lt_mul_of_pos_right ht2 ht_pos
  linarith [show t ^ 2 * t = t ^ 3 by ring]

private lemma lsc_coe_of_continuous_max {Y : Type*} [TopologicalSpace Y] {h : Y → ℝ}
    (hh : Continuous h) : LowerSemicontinuous (fun y ↦ ((h y : ℝ) : EReal)) := by
  simpa only [add_zero] using lowerSemicontinuous_add_coe_left hh
    (lowerSemicontinuous_const : LowerSemicontinuous fun _ : Y ↦ (0 : EReal))

private lemma proxGradAssumptions_maxWit : ProxGradAssumptions maxWitF maxWitG := by
  have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + |x 1|) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)
  rw [proxGradAssumptions_iff]
  refine ⟨contDiff_maxWitF, lsc_coe_of_continuous_max hcont_g, ⟨0, ?_⟩,
    ⟨0, 0, fun x ↦ by
      rw [inner_zero_left, zero_add]
      exact EReal.coe_le_coe_iff.2 (add_nonneg (abs_nonneg _) (abs_nonneg _))⟩,
    locallyLipschitz_gradient_maxWitF⟩
  rintro _ ⟨x, _, rfl⟩; dsimp only
  rw [compositeObj_apply, maxWitG, ← EReal.coe_add, EReal.toReal_coe]
  have hf_nn : 0 ≤ maxWitF x := by dsimp [maxWitF]; positivity
  positivity

private lemma continuousOnEffDom_maxWit : ContinuousOnEffDom maxWitF maxWitG := by
  have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + |x 1|) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)
  rw [continuousOnEffDom_iff]
  exact (contDiff_maxWitF.continuous.add hcont_g).continuousOn.congr fun x _ ↦ by
    rw [compositeObj_apply, maxWitG, ← EReal.coe_add, EReal.toReal_coe]; rfl

private lemma norm_le_l1_fin2_max (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_abs (x 0), sq_abs (x 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x),
    Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hs

private lemma subgrad_and_kl_maxWit :
    (∀ {x v : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj maxWitF maxWitG) x → 1 ≤ ‖v‖) ∧
      HasKLPropertyWith (compositeObj maxWitF maxWitG) 0 1 Set.univ (powerDesingularizer 1 1) := by
  have hconv : Convex ℝ (VariationalAnalysis.epigraph maxWitG) := by
    intro p hp q hq a b ha hb _
    rw [VariationalAnalysis.mem_epigraph_iff] at hp hq ⊢
    have hp' : |p.1 0| + |p.1 1| ≤ p.2 := EReal.coe_le_coe_iff.1 hp
    have hq' : |q.1 0| + |q.1 1| ≤ q.2 := EReal.coe_le_coe_iff.1 hq
    change (((|(a • p.1 + b • q.1) 0| + |(a • p.1 + b • q.1) 1| : ℝ) : EReal) ≤
      ((a * p.2 + b * q.2 : ℝ) : EReal))
    rw [EReal.coe_le_coe_iff]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : |a * p.1 0 + b * q.1 0| ≤ a * |p.1 0| + b * |q.1 0| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h1 : |a * p.1 1 + b * q.1 1| ≤ a * |p.1 1| + b * |q.1 1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    nlinarith
  have hnorm1 : ∀ {x v : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj maxWitF maxWitG) x → 1 ≤ ‖v‖ := by
    intro x v hx hv
    rw [mem_innerLimitingSubdiff_compositeObj_iff contDiff_maxWitF,
      innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv (fun _ ↦ EReal.coe_ne_bot _)
        (by rw [mem_effDom_iff]; exact EReal.coe_lt_top _), Set.mem_ofPred_eq] at hv
    have hv0 := hv 0 (by rw [mem_effDom_iff]; exact EReal.coe_lt_top _)
    simp only [maxWitG, PiLp.zero_apply, abs_zero, add_zero, EReal.toReal_coe, zero_sub,
      inner_neg_right, inner_sub_left] at hv0
    have hgrad_mono : 0 ≤ ⟪gradient maxWitF x, x⟫ := by
      simp only [gradient_maxWitF, maxWitGradVec, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      rw [show x 0 ^ 3 * x 0 = x 0 ^ 4 by ring, show x 1 ^ 3 * x 1 = x 1 ^ 4 by ring]; positivity
    have hle : ‖x‖ ≤ ⟪v, x⟫ := (norm_le_l1_fin2_max x).trans (by linarith)
    have hcs : ⟪v, x⟫ ≤ ‖v‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm v x)
    exact le_of_mul_le_mul_right (by linarith : 1 * ‖x‖ ≤ ‖v‖ * ‖x‖) (norm_pos_iff.2 hx)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerLimitingSubdiff (compositeObj maxWitF maxWitG) 0 := by
    rw [mem_innerLimitingSubdiff_compositeObj_iff contDiff_maxWitF,
      show gradient maxWitF 0 = 0 by rw [gradient_maxWitF]; simp [maxWitGradVec], sub_zero,
      innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv (fun _ ↦ EReal.coe_ne_bot _)
        (by rw [mem_effDom_iff]; exact EReal.coe_lt_top _), Set.mem_ofPred_eq]
    intro y _
    simp only [maxWitG, PiLp.zero_apply, abs_zero, add_zero, EReal.toReal_coe, inner_zero_left]
    positivity
  refine ⟨hnorm1, hasKLPropertyWith_iff.2 ⟨⟨0, h0_mem⟩, Filter.univ_mem,
    isKLDesingularizer_powerDesingularizer zero_lt_one zero_lt_one ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩
  intro x _ _ _ hlt1 _
  have hx_ne : x ≠ 0 := by rintro rfl; exact lt_irrefl _ hlt1
  rw [deriv_powerDesingularizer (sub_pos.2 hlt1)]
  simp only [one_mul, sub_self, Real.rpow_zero]
  by_cases hne :
      (VariationalAnalysis.innerLimitingSubdiff (compositeObj maxWitF maxWitG) x).Nonempty
  · rw [extInfDist_eq_coe_infDist_of_nonempty hne, ← EReal.coe_mul, one_mul, ← EReal.coe_one,
      EReal.coe_le_coe_iff, Metric.le_infDist hne]
    intro v hv; rw [dist_zero_left]; exact hnorm1 hx_ne hv
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, extInfDist_empty,
      EReal.coe_mul_top_of_pos zero_lt_one]
    exact le_top

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the max line-search
method: for the quartic-`ℓ₁` composite objective `f(x) = (x 0 ^ 4 + x 1 ^ 4) / 4` and
`g(x) = |x 0| + |x 1|`, `ProxGradAssumptions f g` and `ContinuousOnEffDom f g` hold while
`gradient f` is not globally Lipschitz, `compositeObj f g` satisfies `HasKLPropertyAt` at `0` with
`powerDesingularizer 1 1`, and a max-line-search sequence `S : MaxNPGSeq f g` with nontrivial
window `S.m = 2` starting from `S.x 0 ≠ 0` converges to `0` with summable step lengths and
finite-step termination. -/
theorem witness_maxNPG_nonGloballyLipschitz :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (S : MaxNPGSeq f g),
      ProxGradAssumptions f g ∧
      ContinuousOnEffDom f g ∧
      (¬ ∃ L : ℝ≥0, LipschitzWith L (gradient f)) ∧
      HasKLPropertyAt (compositeObj f g) 0 ∧
      S.m = 2 ∧
      S.x 0 ≠ 0 ∧
      Tendsto S.x atTop (𝓝 0) ∧
      Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) ∧
      ∃ K : ℕ, ∀ k ≥ K, S.x k = 0 := by
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hx0_ne : x0 ≠ 0 := by
    intro h; have h0 : x0 0 = 0 := by rw [h]; simp
    simp [x0] at h0
  have hx0_dom : x0 ∈ effDom (compositeObj maxWitF maxWitG) := by
    rw [mem_effDom_compositeObj_iff, mem_effDom_iff]; exact EReal.coe_lt_top _
  obtain ⟨S, _, _, _, hm_eq, _, _, hx0_eq⟩ := exists_maxNPGSeq proxGradAssumptions_maxWit
    (τ := 2) (γMin := 1) (γMax := 1) (m := 2) (δ := 1 / 2) (γ0 := fun _ ↦ 1) (x0 := x0)
    (by norm_num) zero_lt_one le_rfl ⟨by norm_num, by norm_num⟩ (fun _ ↦ ⟨le_rfl, le_rfl⟩) hx0_dom
  have hball : ∀ k : ℕ, S.x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) := by
    intro k
    have hsub := (mem_sublevelSet_iff.1 (S.mem_sublevelSet k)).2
    rw [hx0_eq, compositeObj_apply, compositeObj_apply, maxWitG, maxWitG, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hqx0 : maxWitF x0 + (|x0 0| + |x0 1|) = 5 / 4 := by simp [maxWitF, x0]; norm_num
    have hf_nn : 0 ≤ maxWitF (S.x k) := by dsimp [maxWitF]; positivity
    rw [mem_closedBall_iff_norm_sub_le, sub_zero]
    exact (norm_le_l1_fin2_max (S.x k)).trans (by linarith)
  obtain ⟨xBar, _, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4)).tendsto_subseq hball
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerLimitingSubdiff (compositeObj maxWitF maxWitG) xBar :=
    (isMStationaryPoint_iff_zero_mem_innerLimitingSubdiff contDiff_maxWitF).1
      (S.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero proxGradAssumptions_maxWit
        continuousOnEffDom_maxWit hφ hlim).1
  have hxBar_eq : xBar = 0 := by
    by_contra hne; have hge1 := subgrad_and_kl_maxWit.1 hne h0_sub; rw [norm_zero] at hge1; linarith
  rw [hxBar_eq] at hlim
  have hKL_at : HasKLPropertyAt (compositeObj maxWitF maxWitG) 0 :=
    hasKLPropertyAt_iff.2 ⟨1, Set.univ, powerDesingularizer 1 1, subgrad_and_kl_maxWit.2⟩
  obtain ⟨hx_lim, hsum⟩ := S.tendsto_of_hasKLPropertyAt proxGradAssumptions_maxWit
    continuousOnEffDom_maxWit hφ hlim hKL_at
  obtain ⟨_, K, hK⟩ := S.rates_theta_eq_one proxGradAssumptions_maxWit
    continuousOnEffDom_maxWit hφ hlim zero_lt_one subgrad_and_kl_maxWit.2
  exact ⟨maxWitF, maxWitG, S, proxGradAssumptions_maxWit, continuousOnEffDom_maxWit,
    not_lipschitzWith_gradient_maxWitF, hKL_at, hm_eq, hx0_eq ▸ hx0_ne, hx_lim, hsum,
    ⟨K, fun k hk ↦ (hK k hk).2⟩⟩

end MaxNonVacuityWitness

end Papers.arxiv_2411_19256
