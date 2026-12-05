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

public import Papers.arxiv_2411_19256.AverageLineSearch
public import Papers.arxiv_2411_19256.KLProperty
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Global KL Convergence for the Average Nonmonotone Proximal Gradient Method

This module formalizes Section 3.2 of `NMG.tex` (`arXiv:2411.19256`):
the index set `S` (`\eqref{Eq:S}`), the parameter constant `l` (`\eqref{Eq:l}`), counterexamples
and repaired formulations for Lemma 3.7 (`\label{LemNon:beta-small}`), Lemma 3.8
(`\label{LemNon:DistanceSubgrad}`), and the unconditional finite-length global convergence theorem
(Theorem 3.9, `\label{Thmnon:GlobConv}`) with an explicit KL tail-distance bound valid for all
`pMin ∈ [4 / 5, 1]`, proved under standard Lean axioms.

## Main declarations

- `AvgNPGSeq.indexSetS`, `AvgNPGSeq.indexSetS_def`, `AvgNPGSeq.mem_indexSetS_iff`, `avgLConst`,
  `avgLConst_def`, `avgLConst_pos_of_gt_four_fifths`.
- `counterexample_lemma3_7_pMin_eq_four_fifths`, `counterexample_lemma3_7_empty_Sbar`,
  `AvgNPGSeq.exists_small_radius_index`, `AvgNPGSeq.exists_small_alpha_strict`.
- `AvgNPGSeq.extInfDist_subdiff_le`, `AvgNPGSeq.finite_length_and_tail_bound_of_KL`,
  `AvgNPGSeq.tendsto_of_hasKLPropertyAt`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Section 3.2 setup (`\eqref{Eq:l}`, line 683; `\eqref{Eq:S}`, line 687): `avgLConst`, `indexSetS`.
- Lemma 3.7 (`\label{LemNon:beta-small}`, lines 728–747): counterexamples and repaired forms.
- Lemma 3.8 (`\label{LemNon:DistanceSubgrad}`, lines 796–811): `AvgNPGSeq.extInfDist_subdiff_le`.
- Theorem 3.9 (`\label{Thmnon:GlobConv}`, lines 847–1505):
  `AvgNPGSeq.finite_length_and_tail_bound_of_KL`, `AvgNPGSeq.tendsto_of_hasKLPropertyAt`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Index Set `S`, Parameter Constant `l`, and Lemma 3.7 Counterexamples -/

/-- The averaging constant `1 / 2 - √((1 - pMin) / pMin)` associated with averaging lower bound
`pMin`. -/
noncomputable def avgLConst (pMin : ℝ) : ℝ :=
  1 / 2 - Real.sqrt ((1 - pMin) / pMin)

/-- Definitional unfolding of `avgLConst`. -/
theorem avgLConst_def (pMin : ℝ) :
    avgLConst pMin = 1 / 2 - Real.sqrt ((1 - pMin) / pMin) := by rfl

/-- Strict positivity of `avgLConst pMin` for `pMin ∈ (4 / 5, 1]`. -/
theorem avgLConst_pos_of_gt_four_fifths {pMin : ℝ} (h1 : (4 / 5 : ℝ) < pMin) (h2 : pMin ≤ 1) :
    0 < avgLConst pMin := by
  rw [avgLConst_def]
  have hp_pos : 0 < pMin := by linarith
  have hsqrt_lt := Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.2 h2) hp_pos.le)
    (show (1 - pMin) / pMin < (1 / 2 : ℝ) ^ 2 from (div_lt_iff₀ hp_pos).2 (by linarith))
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsqrt_lt
  linarith

namespace AvgNPGSeq

/-- Index set `{k | q(S.x k) - S.Φ (k + 1) ≤ (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2}` of iterations
where the objective-to-next-merit drop is dominated by a scaled squared step length. -/
def indexSetS {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {f : X → ℝ} {g : X → EReal} (S : AvgNPGSeq f g) (μ : ℝ) : Set ℕ :=
  {k | (compositeObj f g (S.x k)).toReal - S.Φ (k + 1) ≤ (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2}

/-- Definitional unfolding of `AvgNPGSeq.indexSetS`. -/
theorem indexSetS_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {f : X → ℝ} {g : X → EReal} (S : AvgNPGSeq f g) (μ : ℝ) :
    S.indexSetS μ =
      {k | (compositeObj f g (S.x k)).toReal - S.Φ (k + 1) ≤
        (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2} := by rfl

/-- Membership characterization for `AvgNPGSeq.indexSetS`. -/
@[grind =]
theorem mem_indexSetS_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {f : X → ℝ} {g : X → EReal} (S : AvgNPGSeq f g) {μ : ℝ} {k : ℕ} :
    k ∈ S.indexSetS μ ↔
      (compositeObj f g (S.x k)).toReal - S.Φ (k + 1) ≤
        (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 := by rfl

end AvgNPGSeq

/-- At the boundary averaging lower bound `pMin = 4 / 5 ∈ [4 / 5, 1]`, the constant
`avgLConst (4 / 5)` vanishes. -/
theorem counterexample_lemma3_7_pMin_eq_four_fifths :
    ((4 / 5 : ℝ) ∈ Set.Icc (4 / 5 : ℝ) 1) ∧ avgLConst (4 / 5 : ℝ) = 0 := by
  refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
  have h : (1 - (4 / 5 : ℝ)) / (4 / 5) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [avgLConst_def, h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num

private lemma gradient_half_sq (x : ℝ) : gradient (fun t : ℝ ↦ t ^ 2 / 2) x = x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
  have hf : HasFDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (InnerProductSpace.toDual ℝ ℝ x) x := by
    convert hd.hasFDerivAt using 1; ext; simp [InnerProductSpace.toDual_apply_apply]
  exact HasGradientAt.gradient hf

private lemma toReal_compositeObj_half_sq (x : ℝ) :
    (compositeObj (fun t : ℝ ↦ t ^ 2 / 2) (fun _ ↦ (0 : EReal)) x).toReal = x ^ 2 / 2 := by
  rw [compositeObj_apply, add_zero, EReal.toReal_coe]

private lemma proxGradAssumptions_half_sq :
    ProxGradAssumptions (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) := by
  rw [proxGradAssumptions_iff]
  refine ⟨(contDiff_id.pow 2).div_const 2, lowerSemicontinuous_const, ⟨0, ?_⟩,
    ⟨0, 0, fun _ ↦ by simp⟩,
    by rw [funext gradient_half_sq]; exact LipschitzWith.id.locallyLipschitz⟩
  rintro _ ⟨x, _, rfl⟩; dsimp only; rw [toReal_compositeObj_half_sq]; positivity

private lemma innerLimitingSubdiff_zero_real (x : ℝ) :
    VariationalAnalysis.innerLimitingSubdiff (fun _ : ℝ ↦ (0 : EReal)) x = {0} := by
  have hconv : Convex ℝ (VariationalAnalysis.epigraph (fun _ : ℝ ↦ (0 : EReal))) := by
    intro p hp q hq a b ha hb _
    rw [VariationalAnalysis.mem_epigraph_iff, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    dsimp only [Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; nlinarith
  rw [innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv
    (fun _ ↦ EReal.zero_ne_bot) (by rw [mem_effDom_iff]; exact EReal.zero_lt_top)]
  ext η; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, EReal.toReal_zero, zero_add]
  refine ⟨fun h ↦ ?_, by rintro rfl _ _; simp⟩
  have h1 := h (x + η) (by rw [mem_effDom_iff]; exact EReal.zero_lt_top)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _)))

private lemma hasKLPropertyAt_half_sq :
    HasKLPropertyAt (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))) 0 := by
  have hf_c1 : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  have hsub : ∀ x : ℝ,
      VariationalAnalysis.innerLimitingSubdiff
        (compositeObj (fun t : ℝ ↦ t ^ 2 / 2) (fun _ ↦ (0 : EReal))) x = {x} := fun x ↦ by
    ext ξ; rw [mem_innerLimitingSubdiff_compositeObj_iff hf_c1, innerLimitingSubdiff_zero_real,
      gradient_half_sq, Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  rw [hasKLPropertyAt_iff]
  refine ⟨1, Set.univ, powerDesingularizer 2 (1 / 2), hasKLPropertyWith_iff.2
    ⟨⟨0, by rw [hsub]; exact Set.mem_singleton 0⟩, Filter.univ_mem,
      isKLDesingularizer_powerDesingularizer zero_lt_one two_pos ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  intro x _ _ _ hlt1 _
  rw [toReal_compositeObj_half_sq x, toReal_compositeObj_half_sq 0] at hlt1 ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    at hlt1 ⊢
  rw [hsub x, extInfDist_eq_coe_infDist_of_nonempty ⟨x, Set.mem_singleton x⟩,
    Metric.infDist_singleton, dist_zero_left, ← EReal.coe_mul, ← EReal.coe_one,
    EReal.coe_le_coe_iff, deriv_powerDesingularizer hlt1]
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hlt1.le, ← Real.sqrt_eq_rpow,
    inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hlt1), one_mul, Real.norm_eq_abs]
  have hsqrt := Real.sqrt_le_sqrt (show x ^ 2 / 2 ≤ |x| ^ 2 by rw [sq_abs]; nlinarith [sq_nonneg x])
  rwa [Real.sqrt_sq (abs_nonneg x)] at hsqrt

private noncomputable def counterexamplePhi : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 =>
      (1 / 10 : ℝ) * counterexamplePhi k + (9 / 10 : ℝ) * (((1 / 10 : ℝ) ^ (k + 1)) ^ 2 / 2)

private lemma counterexamplePhi_ge (k : ℕ) :
    (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ k ≤ counterexamplePhi k := by
  induction k with
  | zero => simp [counterexamplePhi]
  | succ k ih =>
    simp only [counterexamplePhi]
    have hnn : 0 ≤ (9 / 10 : ℝ) * (((1 / 10 : ℝ) ^ (k + 1)) ^ 2 / 2) := by positivity
    calc (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (k + 1)
        = (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (1 / 10 : ℝ) ^ k) := by rw [pow_succ']; ring
      _ ≤ (1 / 10 : ℝ) * counterexamplePhi k +
            (9 / 10 : ℝ) * (((1 / 10 : ℝ) ^ (k + 1)) ^ 2 / 2) := by linarith

/-- Counterexample showing that `(S.indexSetS μ)ᶜ` can be finite and bounded away from the limit:
for `f(x) = x ^ 2 / 2` and `g ≡ 0` on `ℝ`, there is an average-line-search sequence with
`pMin = 9 / 10 > 4 / 5`, `x k = (1 / 10) ^ k → 0`, and `q(0) < Φ k` for all `k`, such that every
`k ≥ 1` belongs to `S.indexSetS μ` and every `k ∈ (S.indexSetS μ)ᶜ` has `1 / 2 ≤ ‖S.x k - 0‖`. -/
theorem counterexample_lemma3_7_empty_Sbar :
    ∃ S : AvgNPGSeq (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)),
      ProxGradAssumptions (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) ∧
      HasKLPropertyAt (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))) 0 ∧
      (4 / 5 : ℝ) < S.pMin ∧
      (∀ k, S.x k = (1 / 10 : ℝ) ^ k) ∧
      (∀ k, (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) 0).toReal < S.Φ k) ∧
      Tendsto S.x atTop (𝓝 0) ∧
      ∀ μ ∈ Set.Ioc (0 : ℝ) ((1 / 2) * S.δ * S.pMin * S.γMin),
        (∀ k ≥ 1, k ∈ S.indexSetS μ) ∧
        (∀ k ∈ (S.indexSetS μ)ᶜ, (1 / 2 : ℝ) ≤ ‖S.x k - 0‖) := by
  let S : AvgNPGSeq (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) :=
    ⟨2, by norm_num, 1, 10 / 9, by norm_num, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩,
      9 / 10, ⟨by norm_num, by norm_num⟩, fun _ ↦ 9 / 10, fun _ ↦ ⟨le_rfl, by norm_num⟩,
      fun k ↦ (1 / 10 : ℝ) ^ k,
      by rw [mem_effDom_compositeObj_iff, mem_effDom_iff]; exact EReal.zero_lt_top,
      counterexamplePhi, by rw [toReal_compositeObj_half_sq]; simp [counterexamplePhi],
      fun _ ↦ 10 / 9, fun _ ↦ ⟨by norm_num, le_rfl⟩,
      fun k i ↦ (1 - 1 / ((2 : ℝ) ^ i * (10 / 9))) * (1 / 10 : ℝ) ^ k,
      fun k i y _ ↦ by
        change proxLinearModel _ _ _ _ _ ≤ proxLinearModel _ _ _ _ y
        rw [proxLinearModel_apply, proxLinearModel_apply]
        simp only [add_zero, EReal.coe_le_coe_iff, gradient_half_sq, RCLike.inner_apply,
          conj_trivial, Real.norm_eq_abs, sq_abs]
        set γ : ℝ := (2 : ℝ) ^ i * (10 / 9); set xk : ℝ := (1 / 10 : ℝ) ^ k
        have hγ : 0 < γ := by positivity
        have hdiff : (xk ^ 2 / 2 + (y - xk) * xk + γ / 2 * (y - xk) ^ 2) -
            (xk ^ 2 / 2 + ((1 - 1 / γ) * xk - xk) * xk + γ / 2 * ((1 - 1 / γ) * xk - xk) ^ 2) =
            (γ / 2) * (y - (1 - 1 / γ) * xk) ^ 2 := by field_simp [hγ.ne']; ring
        nlinarith [sq_nonneg (y - (1 - 1 / γ) * xk)],
      fun _ ↦ 0, fun k ↦ by rw [pow_zero, one_mul, pow_succ']; ring,
      fun k ↦ by
        rw [toReal_compositeObj_half_sq, pow_zero, one_mul, Real.norm_eq_abs, sq_abs]
        have h0 : 0 ≤ (1 / 10 : ℝ) ^ k := by positivity
        have hpow_le : ((1 / 10 : ℝ) ^ k) ^ 2 ≤ (1 / 10 : ℝ) ^ k := by
          nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num) (n := k)]
        simp only [pow_succ']
        nlinarith [counterexamplePhi_ge k, sq_nonneg ((1 / 10 : ℝ) ^ k)],
      fun _ _ hi ↦ False.elim (Nat.not_lt_zero _ hi),
      fun k ↦ by rw [toReal_compositeObj_half_sq]; simp only [counterexamplePhi]; ring⟩
  refine ⟨S, proxGradAssumptions_half_sq, hasKLPropertyAt_half_sq, by norm_num, fun _ ↦ rfl,
    fun k ↦ ?_, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun μ hμ ↦ ?_⟩
  · rw [toReal_compositeObj_half_sq]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ k := by positivity
    linarith [counterexamplePhi_ge k, show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]
  · have hmem : ∀ k ≥ 1, k ∈ S.indexSetS μ := fun k hk ↦ by
      rw [S.mem_indexSetS_iff, toReal_compositeObj_half_sq, ← pow_mul]
      have hpow_le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)
        (show k + 1 ≤ k * 2 by omega)
      have hpen := mul_nonneg (div_nonneg hμ.1.le zero_le_two) (sq_nonneg ‖S.x (k + 1) - S.x k‖)
      change (1 / 10 : ℝ) ^ (k * 2) / 2 - counterexamplePhi (k + 1) ≤ _
      linarith [counterexamplePhi_ge (k + 1)]
    exact ⟨hmem, fun k hk ↦ match k with
      | 0 => by change (1 / 2 : ℝ) ≤ ‖(1 / 10 : ℝ) ^ 0 - 0‖; norm_num
      | m + 1 => False.elim (hk (hmem (m + 1) (Nat.succ_le_succ (Nat.zero_le m))))⟩

/-! ### 2. Repaired Lemma 3.7, Lemma 3.8, and Theorem 3.9 -/

private lemma norm_sub_add_le_sum_range {X : Type*} [NormedAddCommGroup X] (y : ℕ → X)
    (k m : ℕ) : ‖y (k + m) - y k‖ ≤ ∑ t ∈ Finset.range m, ‖y (k + t + 1) - y (k + t)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    have htri : ‖y (k + m + 1) - y k‖ ≤ ‖y (k + m + 1) - y (k + m)‖ + ‖y (k + m) - y k‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y (k + m + 1) - y (k + m)) (y (k + m) - y k)
    linarith

private lemma sum_le_of_three_quarter_recurrence {a ψ : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (ha : ∀ t ≤ n, 0 ≤ a t) (hψ_nn : 0 ≤ ψ (n + 1)) (hB : 0 ≤ B)
    (hone : ∀ t < n, a (t + 1) ≤ (3 / 4 : ℝ) * a t + B * (ψ (t + 1) - ψ (t + 2))) :
    ∑ t ∈ Finset.range (n + 1), a t ≤ 4 * a 0 + 4 * B * ψ 1 := by
  have htel : ∀ m ≤ n,
      (1 / 4 : ℝ) * (∑ t ∈ Finset.range (m + 1), a t) + (3 / 4 : ℝ) * a m ≤
        a 0 + B * (ψ 1 - ψ (m + 1)) := by
    intro m hm; induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hih := ih (Nat.le_of_succ_le hm); have hstep := hone m hm
      rw [Finset.sum_range_succ]; linarith
  have h1 := htel n le_rfl; have h2 := ha n le_rfl; nlinarith

section AvgKLAnalysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

private lemma phi_ge_q_of_subseq [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar)) (k : ℕ) :
    (compositeObj f g xBar).toReal ≤ S.Φ k :=
  le_of_tendsto (S.isMStationaryPoint_and_limit_of_subseq hAss hφ hlim).2.2
    (eventually_atTop.2 ⟨k, fun _ hkm ↦ S.phi_antitone hkm⟩)

private lemma norm_sub_sq_le_phi_diff (S : AvgNPGSeq f g) (k : ℕ) :
    S.δ * (S.pMin * S.γMin / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ S.Φ k - S.Φ (k + 1) := by
  have hdesc := (S.phi_descent_sandwich k).2
  have hprod := mul_le_mul (S.hp k).1 (S.γMin_le_γ k) S.hγMin.le (S.p_pos k).le
  have hcoeff := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod zero_le_two) S.hδ.1.le
  linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖S.x (k + 1) - S.x k‖)]

private lemma norm_sub_le_sqrt_phi_diff (S : AvgNPGSeq f g) (k : ℕ) :
    ‖S.x (k + 1) - S.x k‖ ≤
      Real.sqrt (2 / (S.δ * S.pMin * S.γMin)) * Real.sqrt (S.Φ k - S.Φ (k + 1)) := by
  have hden : 0 < S.δ * S.pMin * S.γMin := mul_pos (mul_pos S.hδ.1 S.pMin_pos) S.hγMin
  have hsq : ‖S.x (k + 1) - S.x k‖ ^ 2 ≤
      (2 / (S.δ * S.pMin * S.γMin)) * (S.Φ k - S.Φ (k + 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith [norm_sub_sq_le_phi_diff S k]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_pos two_pos hden).le] at hsqrt

namespace AvgNPGSeq

/-- For any accumulation point `xBar` of an average-line-search sequence `S` (with any
`pMin ∈ [4 / 5, 1]`) at which `compositeObj f g` has the Kurdyka–Łojasiewicz property, any positive
weights `C₁, C₂ > 0`, any target radius `r > 0`, and any `N : ℕ`, there exists a subsequence index
`φ j ≥ N` making `S.Φ (φ j) - (compositeObj f g xBar).toReal < η` and the combined distance and
desingularizer radius strictly smaller than `r`. -/
theorem exists_small_radius_index [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η : ℝ} {U : Set X} {χ : ℝ → ℝ} (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    {C₁ C₂ r : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hr : 0 < r) (N : ℕ) :
    ∃ j : ℕ, N ≤ φ j ∧
      S.Φ (φ j) - (compositeObj f g xBar).toReal < η ∧
      ‖S.x (φ j) - xBar‖ +
        C₁ * Real.sqrt (S.Φ (φ j) - (compositeObj f g xBar).toReal) +
        C₂ * χ (S.Φ (φ j) - (compositeObj f g xBar).toReal) < r := by
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  have hΦ_lim := (S.isMStationaryPoint_and_limit_of_subseq hAss hφ hlim).2.2
  let u : ℕ → ℝ := fun j ↦ S.Φ (φ j) - (compositeObj f g xBar).toReal
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa [u, Function.comp_apply, sub_self] using (hΦ_lim.comp hφ.tendsto_atTop).sub
      (tendsto_const_nhds (x := (compositeObj f g xBar).toReal))
  have hu_lt_η : ∀ᶠ j in atTop, u j < η := hu_lim.eventually (Iio_mem_nhds hχ.eta_pos)
  have hχ_lim := hχ.tendsto_zero_of_tendsto_Icc
    (hu_lt_η.mono fun j hj ↦ ⟨sub_nonneg.2 (phi_ge_q_of_subseq S hAss hφ hlim (φ j)), hj.le⟩)
    hu_lim
  have hsqrt_lim : Tendsto (fun j ↦ Real.sqrt (u j)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hu_lim
  have hN : ∀ᶠ j in atTop, N ≤ φ j := hφ.tendsto_atTop.eventually (eventually_ge_atTop N)
  have h1 : ∀ᶠ j in atTop, ‖S.x (φ j) - xBar‖ < r / 3 :=
    (hlim.eventually (Metric.ball_mem_nhds xBar (by positivity : 0 < r / 3))).mono fun _ hj ↦ by
      simpa [Function.comp_apply, Metric.mem_ball, dist_eq_norm] using hj
  have h2 := hsqrt_lim.eventually (Iio_mem_nhds (div_pos (by positivity : 0 < r / 3) hC₁))
  have h3 := hχ_lim.eventually (Iio_mem_nhds (div_pos (by positivity : 0 < r / 3) hC₂))
  obtain ⟨j, hjN, hjη, hj1, hj2, hj3⟩ := (hN.and (hu_lt_η.and (h1.and (h2.and h3)))).exists
  have hC₁_mul : C₁ * Real.sqrt (u j) < r / 3 := by
    have := mul_lt_mul_of_pos_left hj2 hC₁; rwa [mul_div_cancel₀ _ hC₁.ne'] at this
  have hC₂_mul : C₂ * χ (u j) < r / 3 := by
    have := mul_lt_mul_of_pos_left hj3 hC₂; rwa [mul_div_cancel₀ _ hC₂.ne'] at this
  exact ⟨j, hjN, hjη, by linarith⟩

/-- Strict-weight specialization (`4 / 5 < S.pMin`) producing a subsequence index `φ j ≥ N` for
which the explicit `avgLConst`-weighted KL tail radius falls strictly below `1 / 2`. -/
theorem exists_small_alpha_strict [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hpMin : (4 / 5 : ℝ) < S.pMin)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η : ℝ} {U : Set X} {χ : ℝ → ℝ} (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    {γBar Lρ : ℝ} (hγBar : 0 < γBar) (hLρ : 0 < Lρ) (N : ℕ) :
    ∃ j : ℕ, N ≤ φ j ∧
      S.Φ (φ j) - (compositeObj f g xBar).toReal < η ∧
      ‖S.x (φ j) - xBar‖ +
        (1 / avgLConst S.pMin) * Real.sqrt (2 / (S.δ * S.pMin * S.γMin)) *
          Real.sqrt (S.Φ (φ j) - (compositeObj f g xBar).toReal) +
        ((γBar + Lρ) / (2 * avgLConst S.pMin)) *
          χ (S.Φ (φ j) - (compositeObj f g xBar).toReal) < 1 / 2 := by
  have hl_pos := avgLConst_pos_of_gt_four_fifths hpMin S.hpMin.2
  have hC₁ : 0 < (1 / avgLConst S.pMin) * Real.sqrt (2 / (S.δ * S.pMin * S.γMin)) := by
    have hδ := S.hδ.1; have hp := S.pMin_pos; have hγ := S.hγMin; positivity
  exact S.exists_small_radius_index hAss hφ hlim hKL hC₁ (by positivity) (by norm_num) N

/-- Local relative-error bound for the limiting subdifferential: for all sufficiently large `k` with
`S.x k ∈ Metric.closedBall xBar α` (`α < ρ`), the extended distance from `0` to
`innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))` is at most
`(γBar + Lρ) * ‖S.x (k + 1) - S.x k‖`. -/
theorem extInfDist_subdiff_le (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (xBar : X) {ρ α Lρ γBar : ℝ} (hα : α < ρ) (hLρ : 0 < Lρ)
    (hlip : LipschitzOnWith Lρ.toNNReal (gradient f) (Metric.closedBall xBar ρ))
    (hγBar : ∀ k, S.x k ∈ Metric.closedBall xBar ρ → S.γ k ≤ γBar) :
    ∃ K : ℕ, ∀ k ≥ K, S.x k ∈ Metric.closedBall xBar α →
      extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))) ≤
        (((γBar + Lρ) * ‖S.x (k + 1) - S.x k‖ : ℝ) : EReal) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((S.tendsto_norm_sub_zero hAss).eventually (Iio_mem_nhds (sub_pos.2 hα)))
  refine ⟨K, fun k hk hxk ↦ ?_⟩
  have hxk_ρ : S.x k ∈ Metric.closedBall xBar ρ := Metric.closedBall_subset_closedBall hα.le hxk
  have hxk1_ρ : S.x (k + 1) ∈ Metric.closedBall xBar ρ := by
    rw [mem_closedBall_iff_norm_sub_le] at hxk ⊢
    have htri : ‖S.x (k + 1) - xBar‖ ≤ ‖S.x (k + 1) - S.x k‖ + ‖S.x k - xBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (S.x (k + 1) - S.x k) (S.x k - xBar)
    linarith [hK k hk]
  let ξ : X := S.γ k • (S.x k - S.x (k + 1)) + (gradient f (S.x (k + 1)) - gradient f (S.x k))
  have hξ_mem : ξ ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1)) :=
    subproblem_residual_mem_innerLimitingSubdiff hAss.contDiff_f hAss.g_ne_bot
      (S.x_mem_effDom_g k) (S.x_min k)
  have hdist : extInfDist 0
      (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))) ≤
      ((‖ξ‖ : ℝ) : EReal) := by
    have h := extInfDist_le_coe_norm_sub_of_mem (x := (0 : X)) hξ_mem; rwa [sub_zero] at h
  have hlip_le : ‖gradient f (S.x (k + 1)) - gradient f (S.x k)‖ ≤
      Lρ * ‖S.x (k + 1) - S.x k‖ := by
    have h1 := hlip.dist_le_mul (S.x (k + 1)) hxk1_ρ (S.x k) hxk_ρ
    rwa [Real.coe_toNNReal Lρ hLρ.le, dist_eq_norm, dist_eq_norm] at h1
  have htri := norm_add_le (S.γ k • (S.x k - S.x (k + 1)))
    (gradient f (S.x (k + 1)) - gradient f (S.x k))
  rw [norm_smul, Real.norm_of_nonneg (S.γ_pos k).le, norm_sub_rev] at htri
  refine hdist.trans (EReal.coe_le_coe_iff.2 ?_)
  dsimp only [ξ]
  linarith [mul_le_mul_of_nonneg_right (hγBar k hxk_ρ) (norm_nonneg (S.x (k + 1) - S.x k))]

end AvgNPGSeq

private lemma phi_diff_succ_le_quarter_add (S : AvgNPGSeq f g) (j : ℕ) :
    S.Φ (j + 1) - S.Φ (j + 2) ≤
      (1 / 4 : ℝ) * (S.Φ j - S.Φ (j + 1)) +
        ((compositeObj f g (S.x (j + 1))).toReal - S.Φ (j + 2)) := by
  have hp_pos := S.p_pos j; have hp_ge : (4 / 5 : ℝ) ≤ S.p j := S.hpMin.1.trans (S.hp j).1
  have hdiff_nn : 0 ≤ S.Φ j - S.Φ (j + 1) := sub_nonneg.2 (S.phi_antitone (Nat.le_succ j))
  have hratio : (1 - S.p j) / S.p j ≤ 1 / 4 := (div_le_iff₀ hp_pos).2 (by linarith)
  have hident : S.Φ (j + 1) - (compositeObj f g (S.x (j + 1))).toReal =
      ((1 - S.p j) / S.p j) * (S.Φ j - S.Φ (j + 1)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hp_pos.ne']; linarith [S.hΦ_succ j]
  linarith [mul_le_mul_of_nonneg_right hratio hdiff_nn]

private lemma sqrt_phi_diff_one_step (S : AvgNPGSeq f g) (hAss : ProxGradAssumptions f g)
    {xBar : X} {η r γBar Lρ : ℝ} {U : Set X} {χ : ℝ → ℝ} {K₂ : ℕ}
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    (hrU : Metric.closedBall xBar r ⊆ U) (hγL : 0 < γBar + Lρ)
    (hΦ_gt : ∀ k, (compositeObj f g xBar).toReal < S.Φ k)
    (hΦ_η : ∀ k ≥ K₂, S.Φ k - (compositeObj f g xBar).toReal < η)
    (hsub : ∀ k ≥ K₂, S.x k ∈ Metric.closedBall xBar r →
      extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))) ≤
        (((γBar + Lρ) * ‖S.x (k + 1) - S.x k‖ : ℝ) : EReal))
    {j : ℕ} (hj : K₂ ≤ j) (hxj : S.x j ∈ Metric.closedBall xBar r)
    (hxj1 : S.x (j + 1) ∈ Metric.closedBall xBar r) :
    Real.sqrt (S.Φ (j + 1) - S.Φ (j + 2)) ≤
      (3 / 4 : ℝ) * Real.sqrt (S.Φ j - S.Φ (j + 1)) +
        ((γBar + Lρ) * Real.sqrt (2 / (S.δ * S.pMin * S.γMin))) *
          (χ (S.Φ (j + 1) - (compositeObj f g xBar).toReal) -
            χ (S.Φ (j + 2) - (compositeObj f g xBar).toReal)) := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  let cStep : ℝ := Real.sqrt (2 / (S.δ * S.pMin * S.γMin)); let B : ℝ := (γBar + Lρ) * cStep
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (S.Φ k - S.Φ (k + 1))
  let Δ : ℝ := χ (S.Φ (j + 1) - qBar) - χ (S.Φ (j + 2) - qBar)
  let μ : ℝ := (1 / 3 : ℝ) * S.δ * S.pMin * S.γMin
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  have hB_nn : 0 ≤ B := mul_nonneg hγL.le (Real.sqrt_nonneg _)
  have ha_nn : 0 ≤ a j := Real.sqrt_nonneg _
  have ha_sq : ∀ k, a k ^ 2 = S.Φ k - S.Φ (k + 1) := fun k ↦
    Real.sq_sqrt (sub_nonneg.2 (S.phi_antitone (Nat.le_succ k)))
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.2 <| hχ.monoOn
    ⟨sub_nonneg.2 (hΦ_gt (j + 2)).le, (hΦ_η (j + 2) (by omega)).le⟩
    ⟨sub_nonneg.2 (hΦ_gt (j + 1)).le, (hΦ_η (j + 1) (by omega)).le⟩
    (sub_le_sub_right (S.phi_antitone (Nat.le_succ (j + 1))) _)
  have hmaster : a (j + 1) ^ 2 ≤
      (1 / 4 : ℝ) * a j ^ 2 + ((compositeObj f g (S.x (j + 1))).toReal - S.Φ (j + 2)) := by
    rw [ha_sq (j + 1), ha_sq j]; exact phi_diff_succ_le_quarter_add S j
  by_cases hmem : j + 1 ∈ S.indexSetS μ
  · rw [S.mem_indexSetS_iff] at hmem
    have hpen : (μ / 2) * ‖S.x (j + 2) - S.x (j + 1)‖ ^ 2 ≤ (1 / 3 : ℝ) * a (j + 1) ^ 2 := by
      rw [ha_sq (j + 1)]
      have hμeq : (μ / 2) * ‖S.x (j + 2) - S.x (j + 1)‖ ^ 2 =
          (1 / 3 : ℝ) * (S.δ * (S.pMin * S.γMin / 2) * ‖S.x (j + 2) - S.x (j + 1)‖ ^ 2) := by
        dsimp [μ]; ring
      linarith [norm_sub_sq_le_phi_diff S (j + 1)]
    have hsqrt := Real.sqrt_le_sqrt (show a (j + 1) ^ 2 ≤ ((3 / 4 : ℝ) * a j) ^ 2 by
      nlinarith [sq_nonneg (a j)])
    rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num) ha_nn)] at hsqrt
    linarith [mul_nonneg hB_nn hΔ_nn]
  · rw [S.mem_indexSetS_iff, not_le] at hmem
    have hμ_pos : 0 < μ := by
      have hδ := S.hδ.1; have hp := S.pMin_pos; have hγ := S.hγMin; dsimp [μ]; positivity
    have hΦ2_lt_q : S.Φ (j + 2) < (compositeObj f g (S.x (j + 1))).toReal := by
      have hnn : 0 ≤ (μ / 2) * ‖S.x (j + 2) - S.x (j + 1)‖ ^ 2 := by positivity
      linarith
    have hqBar_lt_q := (hΦ_gt (j + 2)).trans hΦ2_lt_q
    have hq_lt_η : (compositeObj f g (S.x (j + 1))).toReal < qBar + η := by
      linarith [S.q_le_phi (j + 1), hΦ_η (j + 1) (by omega)]
    have htop : compositeObj f g (S.x (j + 1)) ≠ ⊤ :=
      mem_effDom_iff_ne_top.1 (mem_effDom_compositeObj_iff.2 (S.x_mem_effDom_g (j + 1)))
    obtain ⟨hne_sub, hinf_le⟩ := nonempty_and_infDist_le_of_extInfDist_le_coe (hsub j hj hxj)
    have hkl1 := hKL.one_le_deriv_mul_infDist (hrU hxj1) (hAss.q_ne_bot _) htop
      hqBar_lt_q hq_lt_η hne_sub
    have hd_pos := hχ.deriv_pos ⟨sub_pos.2 hqBar_lt_q, by linarith⟩
    have hdist_le : Metric.infDist 0
        (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (j + 1))) ≤ B * a j :=
      hinf_le.trans ((mul_le_mul_of_nonneg_left (norm_sub_le_sqrt_phi_diff S j) hγL.le).trans_eq
        (by dsimp [B]; ring))
    have hkl2 := hkl1.trans (mul_le_mul_of_nonneg_left hdist_le hd_pos.le)
    have h1 := hχ.deriv_mul_sub_le_sub (a := S.Φ (j + 2) - qBar)
      (b := (compositeObj f g (S.x (j + 1))).toReal - qBar) (sub_nonneg.2 (hΦ_gt (j + 2)).le)
      (sub_le_sub_right hΦ2_lt_q.le qBar) (sub_pos.2 hqBar_lt_q) (by linarith)
    have hmono := hχ.monoOn ⟨sub_nonneg.2 hqBar_lt_q.le, by linarith⟩
      ⟨sub_nonneg.2 (hΦ_gt (j + 1)).le, (hΦ_η (j + 1) (by omega)).le⟩
      (sub_le_sub_right (S.q_le_phi (j + 1)) qBar)
    have hconc : deriv χ ((compositeObj f g (S.x (j + 1))).toReal - qBar) *
        ((compositeObj f g (S.x (j + 1))).toReal - S.Φ (j + 2)) ≤ Δ := by dsimp [Δ]; linarith
    have hq_diff_le : (compositeObj f g (S.x (j + 1))).toReal - S.Φ (j + 2) ≤ B * Δ * a j := by
      linarith [mul_le_mul_of_nonneg_left hkl2 (sub_nonneg.2 hΦ2_lt_q.le),
        mul_le_mul_of_nonneg_right hconc (mul_nonneg hB_nn ha_nn)]
    have hsqrt := Real.sqrt_le_sqrt (show a (j + 1) ^ 2 ≤ ((3 / 4 : ℝ) * a j + B * Δ) ^ 2 by
      have hBΔ_nn : 0 ≤ B * Δ := mul_nonneg hB_nn hΔ_nn; nlinarith)
    rwa [Real.sqrt_sq (Real.sqrt_nonneg _),
      Real.sqrt_sq (add_nonneg (mul_nonneg (by norm_num) ha_nn) (mul_nonneg hB_nn hΔ_nn))] at hsqrt

namespace AvgNPGSeq

/-- Finite-length global convergence with an explicit KL tail-distance bound for
average-line-search sequences: in a finite-dimensional real Hilbert space under
`ProxGradAssumptions f g`, if `S : AvgNPGSeq f g` (with any `pMin ∈ [4 / 5, 1]`) has an
accumulation point `xBar` at which `compositeObj f g` satisfies `HasKLPropertyWith` with
desingularizer `χ`, then `S.x` converges to `xBar`, has summable step lengths, and eventually
satisfies `‖S.x k - xBar‖ ≤ C₁ * √(S.Φ k - q(xBar)) + C₂ * χ(S.Φ k - q(xBar))`. -/
theorem finite_length_and_tail_bound_of_KL [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η : ℝ} {U : Set X} {χ : ℝ → ℝ} (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ) :
    ∃ (C₁ C₂ : ℝ) (K₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧
      Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) ∧ Tendsto S.x atTop (𝓝 xBar) ∧
      ∀ k ≥ K₀, S.x k ∈ U ∧ 0 ≤ S.Φ k - (compositeObj f g xBar).toReal ∧
        S.Φ k - (compositeObj f g xBar).toReal < η ∧
        ‖S.x k - xBar‖ ≤ C₁ * Real.sqrt (S.Φ k - (compositeObj f g xBar).toReal) +
          C₂ * χ (S.Φ k - (compositeObj f g xBar).toReal) := by
  have hΦ_lim := (S.isMStationaryPoint_and_limit_of_subseq hAss hφ hlim).2.2
  have hΦ_ge := phi_ge_q_of_subseq S hAss hφ hlim
  have hU_nhds : U ∈ 𝓝 xBar := (hasKLPropertyWith_iff.1 hKL).2.1
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  by_cases hdeg : ∃ kBar : ℕ, S.Φ kBar = (compositeObj f g xBar).toReal
  · rcases hdeg with ⟨kBar, hkBar⟩
    have hΦ_eq : ∀ k ≥ kBar, S.Φ k = (compositeObj f g xBar).toReal := fun k hk ↦
      le_antisymm ((S.phi_antitone hk).trans_eq hkBar) (hΦ_ge k)
    have hx_step : ∀ k ≥ kBar, S.x (k + 1) = S.x k := fun k hk ↦ by
      have hsq := norm_sub_sq_le_phi_diff S k
      rw [hΦ_eq k hk, hΦ_eq (k + 1) (by omega), sub_self] at hsq
      have hc := mul_pos S.hδ.1 (div_pos (mul_pos S.pMin_pos S.hγMin) two_pos)
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
        (le_antisymm (nonpos_of_mul_nonpos_right hsq hc) (sq_nonneg _))))
    have hx_const : ∀ k ≥ kBar, S.x k = S.x kBar := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih => rw [← Nat.add_assoc, hx_step (kBar + d) (by omega), ih (by omega)]
    have hev := (hφ.tendsto_atTop.eventually (eventually_ge_atTop kBar)).mono fun _ hj ↦
      hx_const _ hj
    have hxBar_eq := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      hlim
    have hx_eq : ∀ k ≥ kBar, S.x k = xBar := fun k hk ↦ (hx_const k hk).trans hxBar_eq
    have hsum : Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) :=
      summable_of_ne_finset_zero (s := Finset.range kBar) fun k hk ↦ by
        rw [hx_eq (k + 1) (by simp [Finset.mem_range] at hk; omega),
          hx_eq k (not_lt.1 (by simpa [Finset.mem_range] using hk)), sub_self, norm_zero]
    refine ⟨1, 1, kBar, zero_lt_one, zero_lt_one, hsum,
      tendsto_atTop_of_eventually_const (i₀ := kBar) hx_eq, fun k hk ↦ ?_⟩
    rw [hx_eq k hk, hΦ_eq k hk, sub_self, sub_self, norm_zero, Real.sqrt_zero, hχ.map_zero]
    exact ⟨mem_of_mem_nhds hU_nhds, le_rfl, hχ.eta_pos, by norm_num⟩
  · push Not at hdeg
    have hΦ_gt : ∀ k, (compositeObj f g xBar).toReal < S.Φ k := fun k ↦
      lt_of_le_of_ne (hΦ_ge k) (Ne.symm (hdeg k))
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 hU_nhds
    let r : ℝ := min (r₀ / 2) (1 / 2); let ρ : ℝ := r + 1
    have hr_pos : 0 < r := lt_min (half_pos hr₀) (by norm_num)
    have hrU : Metric.closedBall xBar r ⊆ U := fun _ hx ↦ hr₀U <| Metric.mem_ball.2 <|
      (Metric.mem_closedBall.1 hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    obtain ⟨Lρ, hLρ, hlip⟩ := lipschitzOnWith_gradient_closedBall hAss.locallyLipschitz_grad xBar ρ
    obtain ⟨γBar, hγBar_pos, hγBar⟩ :=
      S.exists_gamma_bound_on_ball hAss xBar (by positivity : 0 < ρ)
    obtain ⟨K₁, hK₁⟩ :=
      S.extInfDist_subdiff_le hAss xBar (α := r) (by dsimp [ρ]; linarith) hLρ hlip hγBar
    obtain ⟨K_η, hK_η⟩ := eventually_atTop.1
      (((hΦ_lim.sub (tendsto_const_nhds (x := (compositeObj f g xBar).toReal))).congr
        fun _ ↦ rfl).eventually (by rw [sub_self]; exact Iio_mem_nhds hχ.eta_pos))
    let K₂ : ℕ := max K₁ K_η
    have hΦ_η : ∀ k ≥ K₂, S.Φ k - (compositeObj f g xBar).toReal < η :=
      fun k hk ↦ hK_η k ((le_max_right K₁ K_η).trans hk)
    have hsub : ∀ k ≥ K₂, S.x k ∈ Metric.closedBall xBar r →
        extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))) ≤
          (((γBar + Lρ) * ‖S.x (k + 1) - S.x k‖ : ℝ) : EReal) :=
      fun k hk hxk ↦ hK₁ k ((le_max_left K₁ K_η).trans hk) hxk
    let cStep : ℝ := Real.sqrt (2 / (S.δ * S.pMin * S.γMin)); let B : ℝ := (γBar + Lρ) * cStep
    let C₁ : ℝ := 4 * cStep; let C₂ : ℝ := 4 * cStep * B
    have hcStep_pos : 0 < cStep :=
      Real.sqrt_pos.2 (div_pos two_pos (mul_pos (mul_pos S.hδ.1 S.pMin_pos) S.hγMin))
    have hγL := add_pos hγBar_pos hLρ; have hC₁_pos : 0 < C₁ := mul_pos (by norm_num) hcStep_pos
    have hC₂_pos : 0 < C₂ := mul_pos hC₁_pos (mul_pos hγL hcStep_pos)
    have htel_sum : ∀ {m₀ n : ℕ}, K₂ ≤ m₀ →
        (∀ t ≤ n, S.x (m₀ + t) ∈ Metric.closedBall xBar r) →
        ∑ t ∈ Finset.range (n + 1), ‖S.x (m₀ + t + 1) - S.x (m₀ + t)‖ ≤
          C₁ * Real.sqrt (S.Φ m₀ - (compositeObj f g xBar).toReal) +
            C₂ * χ (S.Φ m₀ - (compositeObj f g xBar).toReal) := fun {m₀ n} hm₀ hball ↦ by
      have hrec := sum_le_of_three_quarter_recurrence
        (a := fun t ↦ Real.sqrt (S.Φ (m₀ + t) - S.Φ (m₀ + t + 1)))
        (ψ := fun t ↦ χ (S.Φ (m₀ + t) - (compositeObj f g xBar).toReal))
        (B := B) (n := n) (fun _ _ ↦ Real.sqrt_nonneg _)
        (hχ.nonneg ⟨sub_nonneg.2 (hΦ_gt _).le, (hΦ_η _ (by omega)).le⟩)
        (by dsimp [B]; positivity) fun t ht ↦ by
          have h1 := sqrt_phi_diff_one_step S hAss hKL hrU hγL hΦ_gt hΦ_η hsub
            (j := m₀ + t) (by omega) (hball t ht.le) (hball (t + 1) ht)
          simp only [Nat.add_assoc] at h1 ⊢; exact h1
      have ha0 : Real.sqrt (S.Φ (m₀ + 0) - S.Φ (m₀ + 0 + 1)) ≤
          Real.sqrt (S.Φ m₀ - (compositeObj f g xBar).toReal) :=
        Real.sqrt_le_sqrt (by rw [Nat.add_zero]; linarith [hΦ_gt (m₀ + 1)])
      have hχ1 := hχ.monoOn ⟨sub_nonneg.2 (hΦ_gt (m₀ + 1)).le, (hΦ_η (m₀ + 1) (by omega)).le⟩
        ⟨sub_nonneg.2 (hΦ_gt m₀).le, (hΦ_η m₀ hm₀).le⟩
        (sub_le_sub_right (S.phi_antitone (Nat.le_succ m₀)) _)
      have hsum_le : ∑ t ∈ Finset.range (n + 1), ‖S.x (m₀ + t + 1) - S.x (m₀ + t)‖ ≤
          cStep * ∑ t ∈ Finset.range (n + 1), Real.sqrt (S.Φ (m₀ + t) - S.Φ (m₀ + t + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ norm_sub_le_sqrt_phi_diff S (m₀ + t)
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have hmul := mul_le_mul_of_nonneg_left (show ∑ t ∈ Finset.range (n + 1),
        Real.sqrt (S.Φ (m₀ + t) - S.Φ (m₀ + t + 1)) ≤
          4 * Real.sqrt (S.Φ m₀ - (compositeObj f g xBar).toReal) +
            4 * B * χ (S.Φ m₀ - (compositeObj f g xBar).toReal) by nlinarith) hcStep_pos.le
      dsimp [C₁, C₂]; linarith
    obtain ⟨j₀, hk₀_ge, hk₀_η, hk₀_rad⟩ :=
      S.exists_small_radius_index hAss hφ hlim hKL hC₁_pos hC₂_pos hr_pos K₂
    let k₀ : ℕ := φ j₀
    let M : ℝ := C₁ * Real.sqrt (S.Φ k₀ - (compositeObj f g xBar).toReal) +
      C₂ * χ (S.Φ k₀ - (compositeObj f g xBar).toReal)
    have hM_nn : 0 ≤ M := by
      have hχ0 := hχ.nonneg ⟨sub_nonneg.2 (hΦ_gt k₀).le, hk₀_η.le⟩; dsimp [M]; positivity
    have hjoint : ∀ n : ℕ, (∀ t ≤ n, S.x (k₀ + t) ∈ Metric.closedBall xBar r) ∧
        ∑ t ∈ Finset.range (n + 1), ‖S.x (k₀ + t + 1) - S.x (k₀ + t)‖ ≤ M := fun n ↦ by
      induction n with
      | zero =>
        have hball0 : ∀ t ≤ 0, S.x (k₀ + t) ∈ Metric.closedBall xBar r := fun t ht ↦ by
          obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
          rw [Nat.add_zero, mem_closedBall_iff_norm_sub_le]
          dsimp [M, k₀] at hM_nn hk₀_rad ⊢; linarith
        exact ⟨hball0, htel_sum hk₀_ge hball0⟩
      | succ n ih =>
        have hnext : S.x (k₀ + (n + 1)) ∈ Metric.closedBall xBar r := by
          rw [mem_closedBall_iff_norm_sub_le]
          have htri : ‖S.x (k₀ + (n + 1)) - xBar‖ ≤
              ‖S.x (k₀ + (n + 1)) - S.x k₀‖ + ‖S.x k₀ - xBar‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le (S.x (k₀ + (n + 1)) - S.x k₀) (S.x k₀ - xBar)
          have hpath := norm_sub_add_le_sum_range S.x k₀ (n + 1)
          dsimp [M, k₀] at hk₀_rad ⊢; linarith [ih.2]
        have hball_succ : ∀ t ≤ n + 1, S.x (k₀ + t) ∈ Metric.closedBall xBar r := fun t ht ↦
          (Nat.of_le_succ ht).elim (ih.1 t) (fun h ↦ h ▸ hnext)
        exact ⟨hball_succ, htel_sum hk₀_ge hball_succ⟩
    have hball_all : ∀ k ≥ k₀, S.x k ∈ Metric.closedBall xBar r := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; exact (hjoint d).1 d le_rfl
    have hsum : Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) :=
      (summable_nat_add_iff k₀).1 <| summable_of_sum_range_le (c := M) (fun _ ↦ norm_nonneg _)
        fun n ↦ match n with
        | 0 => by simpa using hM_nn
        | m + 1 =>
            (Finset.sum_congr rfl fun t _ ↦ by rw [Nat.add_comm t k₀]).le.trans (hjoint m).2
    have hcauchy : CauchySeq S.x := cauchySeq_of_summable_dist
      (hsum.congr fun k ↦ by rw [dist_comm, dist_eq_norm])
    obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim_full : Tendsto S.x atTop (𝓝 xBar) :=
      (tendsto_nhds_unique (hxStar.comp hφ.tendsto_atTop) hlim) ▸ hxStar
    refine ⟨C₁, C₂, k₀, hC₁_pos, hC₂_pos, hsum, hlim_full, fun k hk ↦
      ⟨hrU (hball_all k hk), sub_nonneg.2 (hΦ_gt k).le, hΦ_η k (hk₀_ge.trans hk), ?_⟩⟩
    have hshift : Tendsto (fun n ↦ ‖S.x (k + (n + 1)) - S.x k‖) atTop (𝓝 ‖xBar - S.x k‖) :=
      ((hlim_full.comp ((tendsto_add_atTop_nat 1).comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n k) tendsto_id))).sub
        tendsto_const_nhds).norm
    rw [norm_sub_rev]
    exact le_of_tendsto hshift (Eventually.of_forall fun n ↦
      (norm_sub_add_le_sum_range S.x k (n + 1)).trans
        (htel_sum (hk₀_ge.trans hk) fun t _ ↦ hball_all (k + t) (by omega)))

/-- Global convergence and finite length for average-line-search sequences under the KL property:
in a finite-dimensional real Hilbert space under `ProxGradAssumptions f g`, if `S : AvgNPGSeq f g`
(with any `pMin ∈ [4 / 5, 1]`) has an accumulation point `xBar` at which `compositeObj f g`
satisfies `HasKLPropertyAt`, then the entire sequence `S.x` converges to `xBar` and has finite
length `Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖)`. -/
theorem tendsto_of_hasKLPropertyAt [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    (hKL : HasKLPropertyAt (compositeObj f g) xBar) :
    Tendsto S.x atTop (𝓝 xBar) ∧ Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) := by
  obtain ⟨_, _, _, hKLWith⟩ := hasKLPropertyAt_iff.1 hKL
  obtain ⟨_, _, _, _, _, hsum, hlim_full, _⟩ :=
    S.finite_length_and_tail_bound_of_KL hAss hφ hlim hKLWith
  exact ⟨hlim_full, hsum⟩

end AvgNPGSeq

end AvgKLAnalysis

end Papers.arxiv_2411_19256
