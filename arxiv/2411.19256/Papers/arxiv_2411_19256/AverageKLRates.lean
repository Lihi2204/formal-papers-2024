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

public import Papers.arxiv_2411_19256.AverageKLConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences

/-!
# Convergence Rates for the Average Nonmonotone Proximal Gradient Method

This module formalizes Theorem 3.10 (`\label{Thm:Rate-of-Conv}`, lines 1511–1532) at the end of
Section 3.2 of `NMG.tex` (`arXiv:2411.19256`), together with a
counterexample and sharp repair for the `θ = 1` regime when `p_k < 1` and a non-globally-Lipschitz
composite witness on `EuclideanSpace ℝ (Fin 2)` instantiating Algorithm 3.1, Theorem 3.9, and
Theorem 3.10 under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.19256».counterexample_thm3_10_i`,
  `Papers.«arxiv-2411.19256».AvgNPGSeq.rates_theta_eq_one`,
  `Papers.«arxiv-2411.19256».AvgNPGSeq.finite_termination_theta_eq_one_of_monotone`.
- `Papers.«arxiv-2411.19256».AvgNPGSeq.rates_theta_ge_half`,
  `Papers.«arxiv-2411.19256».AvgNPGSeq.rates_theta_lt_half`.
- `Papers.«arxiv-2411.19256».witness_avgNPG_nonGloballyLipschitz`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Theorem 3.10(i) (`\label{Thm:Rate-of-Conv}`, lines 1520–1522) and monotone specialization note
  (line 1506): `counterexample_thm3_10_i`, `AvgNPGSeq.rates_theta_eq_one`,
  `AvgNPGSeq.finite_termination_theta_eq_one_of_monotone`.
- Theorem 3.10(ii) (`\label{Thm:Rate-of-Conv}`, line 1523): `AvgNPGSeq.rates_theta_ge_half`.
- Theorem 3.10(iii) (`\label{Thm:Rate-of-Conv}`, lines 1524–1530):
  `AvgNPGSeq.rates_theta_lt_half`.
- Joint intended-domain non-vacuity for Section 3 (`f(x) = (x₀⁴ + x₁⁴) / 4`,
  `g(x) = |x₀| + |x₁|` on `EuclideanSpace ℝ (Fin 2)`): `witness_avgNPG_nonGloballyLipschitz`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Shared Convex-Penalty KL Helper & Counterexample to Theorem 3.10(i) -/

private lemma lsc_coe_of_continuous {Y : Type*} [TopologicalSpace Y] {h : Y → ℝ}
    (hh : Continuous h) : LowerSemicontinuous (fun y ↦ ((h y : ℝ) : EReal)) := by
  simpa only [add_zero] using lowerSemicontinuous_add_coe_left hh
    (lowerSemicontinuous_const : LowerSemicontinuous fun _ : Y ↦ (0 : EReal))

private lemma convex_epigraph_coe {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] {N : Y → ℝ}
    (hconv : ∀ (x y : Y) (a b : ℝ), 0 ≤ a → 0 ≤ b → N (a • x + b • y) ≤ a * N x + b * N y) :
    Convex ℝ (VariationalAnalysis.epigraph (fun y ↦ ((N y : ℝ) : EReal))) := by
  intro p hp q hq a b ha hb _
  rw [VariationalAnalysis.mem_epigraph_iff] at hp hq ⊢
  have hp' : N p.1 ≤ p.2 := EReal.coe_le_coe_iff.1 hp
  have hq' : N q.1 ≤ q.2 := EReal.coe_le_coe_iff.1 hq
  change (((N (a • p.1 + b • q.1) : ℝ) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal))
  exact EReal.coe_le_coe_iff.2 ((hconv p.1 q.1 a b ha hb).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)))

private lemma norm_subgrad_ge_one_and_kl_of_norm_minorant {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : Y → ℝ} {N : Y → ℝ}
    (hf : ContDiff ℝ 1 f) (hg0 : gradient f 0 = 0)
    (hgrad_mono : ∀ y : Y, 0 ≤ ⟪gradient f y, y⟫) (hN0 : N 0 = 0)
    (hN_norm : ∀ y : Y, ‖y‖ ≤ N y)
    (hN_conv : ∀ (x y : Y) (a b : ℝ), 0 ≤ a → 0 ≤ b → N (a • x + b • y) ≤ a * N x + b * N y) :
    (∀ {x v : Y}, x ≠ 0 →
      v ∈ VariationalAnalysis.innerLimitingSubdiff
        (compositeObj f (fun y ↦ ((N y : ℝ) : EReal))) x → 1 ≤ ‖v‖) ∧
      HasKLPropertyWith (compositeObj f (fun y ↦ ((N y : ℝ) : EReal))) 0 1 Set.univ
        (powerDesingularizer 1 1) := by
  let g : Y → EReal := fun y ↦ ((N y : ℝ) : EReal)
  have hconv := convex_epigraph_coe hN_conv
  have hnorm1 : ∀ {x v : Y}, x ≠ 0 →
      v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) x → 1 ≤ ‖v‖ := by
    intro x v hx hv
    rw [mem_innerLimitingSubdiff_compositeObj_iff hf,
      innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv (fun _ ↦ EReal.coe_ne_bot _)
        (by rw [mem_effDom_iff]; exact EReal.coe_lt_top _), Set.mem_ofPred_eq] at hv
    have hv0 := hv 0 (by rw [mem_effDom_iff]; exact EReal.coe_lt_top _)
    simp only [hN0, EReal.toReal_coe, zero_sub, inner_neg_right, inner_sub_left] at hv0
    have hle : ‖x‖ ≤ ⟪v, x⟫ := (hN_norm x).trans (by linarith [hgrad_mono x])
    have hcs : ⟪v, x⟫ ≤ ‖v‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm v x)
    exact le_of_mul_le_mul_right (by linarith : 1 * ‖x‖ ≤ ‖v‖ * ‖x‖) (norm_pos_iff.2 hx)
  have h0_mem : (0 : Y) ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) 0 := by
    rw [mem_innerLimitingSubdiff_compositeObj_iff hf, hg0, sub_zero,
      innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv (fun _ ↦ EReal.coe_ne_bot _)
        (by rw [mem_effDom_iff]; exact EReal.coe_lt_top _), Set.mem_ofPred_eq]
    intro y _; simp only [hN0, EReal.toReal_coe, inner_zero_left, add_zero]
    exact (norm_nonneg y).trans (hN_norm y)
  refine ⟨hnorm1, hasKLPropertyWith_iff.2 ⟨⟨0, h0_mem⟩, Filter.univ_mem,
    isKLDesingularizer_powerDesingularizer zero_lt_one zero_lt_one ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩
  intro x _ _ _ hlt1 _
  have hx_ne : x ≠ 0 := by rintro rfl; exact lt_irrefl _ hlt1
  rw [deriv_powerDesingularizer (sub_pos.2 hlt1)]
  simp only [one_mul, sub_self, Real.rpow_zero]
  by_cases hne : (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) x).Nonempty
  · rw [extInfDist_eq_coe_infDist_of_nonempty hne, ← EReal.coe_mul, one_mul, ← EReal.coe_one,
      EReal.coe_le_coe_iff, Metric.le_infDist hne]
    intro v hv; rw [dist_zero_left]; exact hnorm1 hx_ne hv
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, extInfDist_empty,
      EReal.coe_mul_top_of_pos zero_lt_one]
    exact le_top

private def ceObjF (_ : ℝ) : ℝ := 0
private def ceObjG (x : ℝ) : EReal := ((|x| : ℝ) : EReal)

private lemma gradient_ceObjF (x : ℝ) : gradient ceObjF x = 0 := by
  have hf : HasFDerivAt ceObjF (InnerProductSpace.toDual ℝ ℝ (0 : ℝ)) x := by
    rw [map_zero]; exact hasFDerivAt_const (0 : ℝ) x
  exact HasGradientAt.gradient hf

private lemma toReal_compositeObj_ce (x : ℝ) :
    (compositeObj ceObjF ceObjG x).toReal = |x| := by
  rw [compositeObj_apply, show ceObjF x = 0 by rfl, EReal.coe_zero, zero_add, ceObjG,
    EReal.toReal_coe]

private lemma proxGradAssumptions_ce : ProxGradAssumptions ceObjF ceObjG := by
  rw [proxGradAssumptions_iff]
  refine ⟨contDiff_const, lsc_coe_of_continuous continuous_abs, ⟨0, ?_⟩,
    ⟨0, 0, fun x ↦ by rw [inner_zero_left, zero_add]; exact EReal.coe_le_coe_iff.2 (abs_nonneg x)⟩,
    by rw [funext gradient_ceObjF]; exact (LipschitzWith.const 0).locallyLipschitz⟩
  rintro _ ⟨x, _, rfl⟩; dsimp only; rw [toReal_compositeObj_ce]; exact abs_nonneg x

private lemma hasKLPropertyWith_ce :
    HasKLPropertyWith (compositeObj ceObjF ceObjG) 0 1 Set.univ (powerDesingularizer 1 1) := by
  refine (norm_subgrad_ge_one_and_kl_of_norm_minorant (f := ceObjF) contDiff_const
    (gradient_ceObjF 0) (fun y ↦ by rw [gradient_ceObjF, inner_zero_left]) abs_zero
    (fun y ↦ by rw [Real.norm_eq_abs]) (fun x y a b ha hb ↦ ?_)).2
  dsimp only [smul_eq_mul]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private noncomputable def ceSeq : AvgNPGSeq ceObjF ceObjG :=
  ⟨2, by norm_num, 1, 1, by norm_num, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩,
    9 / 10, ⟨by norm_num, by norm_num⟩, fun _ ↦ 9 / 10, fun _ ↦ ⟨le_rfl, by norm_num⟩,
    fun k ↦ if k = 0 then 1 else 0,
    by rw [mem_effDom_compositeObj_iff, mem_effDom_iff]; exact EReal.coe_lt_top _,
    fun k ↦ (1 / 10 : ℝ) ^ k, by rw [toReal_compositeObj_ce]; norm_num,
    fun _ ↦ 1, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    fun k i ↦ if k = 0 then 1 - 1 / (2 : ℝ) ^ i else 0,
    fun k i y _ ↦ by
      change proxLinearModel _ _ _ _ _ ≤ proxLinearModel _ _ _ _ y
      rw [proxLinearModel_apply, proxLinearModel_apply, gradient_ceObjF]
      simp only [ceObjF, ceObjG, inner_zero_left, add_zero, zero_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, mul_one, Real.norm_eq_abs, sq_abs]
      set γ : ℝ := (2 : ℝ) ^ i
      have hγ1 : 1 ≤ γ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ1
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        rw [abs_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hγ1 hγ_pos.le))]
        have hident : (|y| - y) + (γ / 2) * (y - (1 - 1 / γ)) ^ 2 =
            ((γ / 2) * (y - 1) ^ 2 + |y|) - ((γ / 2) * (1 - 1 / γ - 1) ^ 2 + (1 - 1 / γ)) := by
          field_simp [hγ_pos.ne']; ring
        nlinarith [le_abs_self y, sq_nonneg (y - (1 - 1 / γ))]
      · simp only [hk, ↓reduceIte, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, abs_zero, add_zero]
        positivity,
    fun _ ↦ 0,
    fun k ↦ by cases k with | zero => norm_num | succ m => simp,
    fun k ↦ by
      rw [toReal_compositeObj_ce]
      cases k with
      | zero => norm_num
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, abs_zero, pow_zero,
          one_mul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sub_zero]
        positivity,
    fun _ _ hi ↦ False.elim (Nat.not_lt_zero _ hi),
    fun k ↦ by
      rw [toReal_compositeObj_ce]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, abs_zero, mul_zero,
        add_zero, pow_succ']; ring⟩

/-- Counterexample to finite merit termination when `θ = 1` and `p_k < 1`: on `ℝ` with `f = 0` and
`g(x) = |x|`, `compositeObj f g` satisfies `ProxGradAssumptions` and the Kurdyka–Łojasiewicz
property at `0` on `Set.univ` with `powerDesingularizer 1 1`, while the average-line-search
sequence `S : AvgNPGSeq f g` with `p_k = pMin = 9 / 10` and `x 0 = 1`, `x k = 0` (`k ≥ 1`) has
`Φ k = (1 / 10) ^ k > 0 = q(0)` for all `k : ℕ` and therefore never reaches
`(compositeObj f g 0).toReal` in finitely many steps. -/
theorem counterexample_thm3_10_i :
    ∃ (f : ℝ → ℝ) (g : ℝ → EReal) (S : AvgNPGSeq f g),
      ProxGradAssumptions f g ∧
      HasKLPropertyWith (compositeObj f g) 0 1 Set.univ (powerDesingularizer 1 1) ∧
      Tendsto S.x atTop (𝓝 0) ∧
      (∀ k ≥ 1, S.x k = 0) ∧
      (∀ k, S.Φ k = (1 / 10 : ℝ) ^ k) ∧
      ¬ ∃ N : ℕ, ∀ k ≥ N, S.Φ k = (compositeObj f g 0).toReal := by
  have hx_zero : ∀ k ≥ 1, ceSeq.x k = 0 := fun k hk ↦ by
    change (if k = 0 then (1 : ℝ) else 0) = 0
    exact ite_eq_right_iff.2 fun hk0 ↦ absurd hk0 (by omega)
  refine ⟨ceObjF, ceObjG, ceSeq, proxGradAssumptions_ce, hasKLPropertyWith_ce,
    tendsto_atTop_of_eventually_const (i₀ := 1) hx_zero, hx_zero, fun _ ↦ rfl, ?_⟩
  rintro ⟨N, hN⟩
  have h1 := hN N le_rfl; rw [toReal_compositeObj_ce, abs_zero] at h1
  exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 10) N).ne' h1

/-! ### 2. Convergence Rates Under Power KL Desingularizers -/

private lemma rpow_le_rpow_of_le_one {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : t ^ b ≤ t ^ a := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [Real.zero_rpow (ha.trans_le hab).ne', Real.zero_rpow ha.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos ht1 hab

private lemma convergesRLinearly_of_qLinear_phi {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} {xBar : X} {Φ : ℕ → ℝ} {qBar B : ℝ} {N : ℕ}
    (hB : 0 < B) (hq : ConvergesQLinearly Φ qBar) (hnn : ∀ k ≥ N, 0 ≤ Φ k - qBar)
    (htail : ∀ k ≥ N, ‖x k - xBar‖ ≤ B * Real.sqrt (Φ k - qBar)) :
    Optimization.ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyRoot x xBar := by
  obtain ⟨μ, hμ, C₀, hC₀, k₀, hk₀⟩ :=
    Optimization.convergesRLinearlyTo_iff_exists_norm_le.1 hq.convergesRLinearlyTo
  let r : ℝ := Real.sqrt μ
  have hr_pos : 0 < r := Real.sqrt_pos.2 hμ.1
  have hr_lt : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hμ.1.le hμ.2
  have hsqrt_pow : ∀ k : ℕ, Real.sqrt (μ ^ k) = r ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hμ.1.le k), ih]
  have hrlin : Optimization.ConvergesRLinearlyTo x xBar := by
    refine Optimization.convergesRLinearlyTo_of_eventually_le hr_pos hr_lt
      (C := B * Real.sqrt C₀) ?_
    filter_upwards [eventually_ge_atTop (max N k₀)] with k hk
    have hkN : N ≤ k := (le_max_left N k₀).trans hk
    have hΦ_le : Φ k - qBar ≤ C₀ * μ ^ k := by
      have h1 := hk₀ k ((le_max_right N k₀).trans hk)
      rwa [Real.norm_of_nonneg (hnn k hkN)] at h1
    have hsqrt_le : Real.sqrt (Φ k - qBar) ≤ Real.sqrt C₀ * r ^ k := by
      have hs := Real.sqrt_le_sqrt hΦ_le; rwa [Real.sqrt_mul hC₀.le, hsqrt_pow k] at hs
    rw [dist_eq_norm]
    exact (htail k hkN).trans ((mul_le_mul_of_nonneg_left hsqrt_le hB.le).trans_eq (by ring))
  exact ⟨hrlin, convergesRLinearlyRoot_iff_convergesRLinearlyTo.2 hrlin⟩

section AvgKLRates

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

private lemma norm_sub_sq_le_phi_diff_rate (S : AvgNPGSeq f g) (k : ℕ) :
    (S.δ * (S.pMin * S.γMin / 2)) * ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ S.Φ k - S.Φ (k + 1) := by
  have hdesc := (S.phi_descent_sandwich k).2
  have hprod := mul_le_mul (S.hp k).1 (S.γMin_le_γ k) S.hγMin.le (S.p_pos k).le
  have hcoeff := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod zero_le_two) S.hδ.1.le
  linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖S.x (k + 1) - S.x k‖)]

private lemma phi_sub_qBar_succ_le_pMin (S : AvgNPGSeq f g) (qBar : ℝ) (k : ℕ) :
    S.Φ (k + 1) - qBar ≤
      (1 - S.pMin) * (S.Φ k - qBar) +
        S.pMin * ((compositeObj f g (S.x (k + 1))).toReal - qBar) := by
  have hacc := S.accept_le k
  have hpen : 0 ≤ S.δ * (S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 := by
    have hδ := S.hδ.1; have hγ := S.γ_pos k; positivity
  have hmul := mul_le_mul_of_nonneg_right (S.hp k).1
    (show 0 ≤ S.Φ k - (compositeObj f g (S.x (k + 1))).toReal by linarith)
  linarith [S.hΦ_succ k]

private lemma powerKL_tail_setup [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ θ : ℝ} {U : Set X} (hθ : 0 < θ)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ θ)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      Tendsto (fun k ↦ S.Φ k - (compositeObj f g xBar).toReal) atTop (𝓝 0) ∧
      (∀ k, (compositeObj f g xBar).toReal ≤ S.Φ k) ∧
      ∃ (C₁ C₂ M : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < M ∧
        ∀ k ≥ N₀,
          S.Φ k - (compositeObj f g xBar).toReal ≤ 1 ∧
          ‖S.x k - xBar‖ ≤ C₁ * Real.sqrt (S.Φ k - (compositeObj f g xBar).toReal) +
            C₂ * κ * (S.Φ k - (compositeObj f g xBar).toReal) ^ θ ∧
          ((compositeObj f g xBar).toReal < (compositeObj f g (S.x (k + 1))).toReal →
            1 ≤ κ * θ *
              ((compositeObj f g (S.x (k + 1))).toReal - (compositeObj f g xBar).toReal) ^
                (θ - 1) * (M * ‖S.x (k + 1) - S.x k‖)) := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  have hΦ_lim : Tendsto S.Φ atTop (𝓝 qBar) :=
    (S.isMStationaryPoint_and_limit_of_subseq hAss hφ hlim).2.2
  have hΔ_lim : Tendsto (fun k ↦ S.Φ k - qBar) atTop (𝓝 0) := by
    simpa [sub_self] using hΦ_lim.sub (tendsto_const_nhds (x := qBar))
  have hΦ_ge : ∀ k, qBar ≤ S.Φ k := fun k ↦
    le_of_tendsto hΦ_lim (eventually_atTop.2 ⟨k, fun _ hkm ↦ S.phi_antitone hkm⟩)
  obtain ⟨C₁, C₂, K₀, hC₁, hC₂, _, hx_lim, htail⟩ :=
    S.finite_length_and_tail_bound_of_KL hAss hφ hlim hKL
  obtain ⟨Lρ, hLρ, hlip⟩ := lipschitzOnWith_gradient_closedBall hAss.locallyLipschitz_grad xBar 1
  obtain ⟨γBar, hγBar_pos, hγBar⟩ := S.exists_gamma_bound_on_ball hAss xBar zero_lt_one
  obtain ⟨K₁, hK₁⟩ := S.extInfDist_subdiff_le hAss xBar (α := 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hLρ hlip hγBar
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
    (hx_lim.eventually (Metric.closedBall_mem_nhds xBar (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.1 (hΔ_lim.eventually (Iic_mem_nhds zero_lt_one))
  let N₀ : ℕ := max (max K₀ K₁) (max K₂ K₃)
  refine ⟨hx_lim, hΔ_lim, hΦ_ge, C₁, C₂, γBar + Lρ, N₀, hC₁, hC₂, add_pos hγBar_pos hLρ,
    fun k hk ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := ((le_max_left K₀ K₁).trans (le_max_left _ _)).trans hk
  have hkK₁ : K₁ ≤ k := ((le_max_right K₀ K₁).trans (le_max_left _ _)).trans hk
  have hkK₂ : K₂ ≤ k := ((le_max_left K₂ K₃).trans (le_max_right _ _)).trans hk
  have hkK₃ : K₃ ≤ k := ((le_max_right K₂ K₃).trans (le_max_right _ _)).trans hk
  obtain ⟨_, hΔ_nn, hΔ_η, hnorm_le⟩ := htail k hkK₀
  rw [powerDesingularizer_of_nonneg hθ hΔ_nn, ← mul_assoc] at hnorm_le
  refine ⟨hK₃ k hkK₃, hnorm_le, fun hq_gt ↦ ?_⟩
  have hx1_U : S.x (k + 1) ∈ U := (htail (k + 1) (hkK₀.trans (Nat.le_succ k))).1
  have hq1_lt_η : (compositeObj f g (S.x (k + 1))).toReal < qBar + η := by
    linarith [(S.q_le_phi (k + 1)).trans (S.phi_antitone (Nat.le_succ k))]
  have htop : compositeObj f g (S.x (k + 1)) ≠ ⊤ :=
    mem_effDom_iff_ne_top.1 (mem_effDom_compositeObj_iff.2 (S.x_mem_effDom_g (k + 1)))
  obtain ⟨hne_sub, hinf_le⟩ :=
    nonempty_and_infDist_le_of_extInfDist_le_coe (hK₁ k hkK₁ (hK₂ k hkK₂))
  have hkl1 := hKL.one_le_deriv_mul_infDist hx1_U (hAss.q_ne_bot _) htop hq_gt hq1_lt_η hne_sub
  have hd_pos := (hasKLPropertyWith_iff.1 hKL).2.2.1.deriv_pos ⟨sub_pos.2 hq_gt, by linarith⟩
  have hkl2 := hkl1.trans (mul_le_mul_of_nonneg_left hinf_le hd_pos.le)
  rwa [deriv_powerDesingularizer (sub_pos.2 hq_gt)] at hkl2

private lemma phi_sub_succ_rpow_bound (S : AvgNPGSeq f g) {qBar κ θ M : ℝ} {k : ℕ}
    (hκ : 0 < κ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hM : 0 < M)
    (hkl_step : qBar < (compositeObj f g (S.x (k + 1))).toReal →
      1 ≤ κ * θ * ((compositeObj f g (S.x (k + 1))).toReal - qBar) ^ (θ - 1) *
        (M * ‖S.x (k + 1) - S.x k‖)) :
    S.Φ (k + 1) - qBar ≤
      (1 - S.pMin) * (S.Φ k - qBar) +
        S.pMin * ((κ * θ * M) ^ 2 / (S.δ * (S.pMin * S.γMin / 2))) ^ (1 / (2 * (1 - θ))) *
          (S.Φ k - S.Φ (k + 1)) ^ (1 / (2 * (1 - θ))) := by
  let cDesc : ℝ := S.δ * (S.pMin * S.γMin / 2)
  have hcDesc : 0 < cDesc := mul_pos S.hδ.1 (div_pos (mul_pos S.pMin_pos S.hγMin) two_pos)
  let A : ℝ := (κ * θ * M) ^ 2 / cDesc
  have hA_pos : 0 < A := div_pos (sq_pos_of_pos (mul_pos (mul_pos hκ hθ.1) hM)) hcDesc
  let β : ℝ := 1 / (2 * (1 - θ))
  have h21θ : 0 < 2 * (1 - θ) := mul_pos two_pos (sub_pos.2 hθ.2)
  have hβ_pos : 0 < β := div_pos one_pos h21θ
  have hdiff_nn : 0 ≤ S.Φ k - S.Φ (k + 1) := sub_nonneg.2 (S.phi_antitone (Nat.le_succ k))
  let qNext : ℝ := (compositeObj f g (S.x (k + 1))).toReal
  have hq_bound : qNext - qBar ≤ A ^ β * (S.Φ k - S.Φ (k + 1)) ^ β := by
    by_cases hgt : qBar < qNext
    · have hd_pos : 0 < qNext - qBar := sub_pos.2 hgt
      have hpow_pos : 0 < (qNext - qBar) ^ (1 - θ) := Real.rpow_pos_of_pos hd_pos _
      have hmul1 := mul_le_mul_of_nonneg_left (hkl_step hgt) hpow_pos.le
      have hexp : (qNext - qBar) ^ (1 - θ) * (qNext - qBar) ^ (θ - 1) = 1 := by
        rw [← Real.rpow_add hd_pos, show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero]
      have hcancel : (qNext - qBar) ^ (1 - θ) *
          (κ * θ * (qNext - qBar) ^ (θ - 1) * (M * ‖S.x (k + 1) - S.x k‖)) =
          (κ * θ * M) * ‖S.x (k + 1) - S.x k‖ := by
        calc (qNext - qBar) ^ (1 - θ) *
              (κ * θ * (qNext - qBar) ^ (θ - 1) * (M * ‖S.x (k + 1) - S.x k‖))
            = (κ * θ * M) * (((qNext - qBar) ^ (1 - θ) * (qNext - qBar) ^ (θ - 1)) *
                ‖S.x (k + 1) - S.x k‖) := by ring
          _ = (κ * θ * M) * ‖S.x (k + 1) - S.x k‖ := by rw [hexp, one_mul]
      rw [mul_one, hcancel] at hmul1
      have hsq : ((qNext - qBar) ^ (1 - θ)) ^ 2 ≤ (κ * θ * M) ^ 2 * ‖S.x (k + 1) - S.x k‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ hpow_pos.le hmul1 2; rwa [mul_pow] at h1
      have hlhs : ((qNext - qBar) ^ (1 - θ)) ^ 2 = (qNext - qBar) ^ (2 * (1 - θ)) := by
        rw [← Real.rpow_natCast ((qNext - qBar) ^ (1 - θ)) 2, ← Real.rpow_mul hd_pos.le]
        congr 1; ring
      have hdesc : ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ (S.Φ k - S.Φ (k + 1)) / cDesc :=
        (le_div_iff₀ hcDesc).2 (by dsimp [cDesc]; linarith [norm_sub_sq_le_phi_diff_rate S k])
      rw [hlhs] at hsq
      have hrpow2 : (qNext - qBar) ^ (2 * (1 - θ)) ≤ A * (S.Φ k - S.Φ (k + 1)) :=
        hsq.trans ((mul_le_mul_of_nonneg_left hdesc (sq_nonneg _)).trans_eq (by dsimp [A]; ring))
      have hrpow_β := Real.rpow_le_rpow (Real.rpow_pos_of_pos hd_pos _).le hrpow2 hβ_pos.le
      have hlhs_β : ((qNext - qBar) ^ (2 * (1 - θ))) ^ β = qNext - qBar := by
        dsimp [β]; rw [← Real.rpow_mul hd_pos.le, mul_one_div_cancel h21θ.ne', Real.rpow_one]
      rwa [hlhs_β, Real.mul_rpow hA_pos.le hdiff_nn] at hrpow_β
    · exact (sub_nonpos.2 (not_lt.1 hgt)).trans
        (mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hdiff_nn _))
  have hp_mul := mul_le_mul_of_nonneg_left hq_bound S.pMin_pos.le
  have hbase := phi_sub_qBar_succ_le_pMin S qBar k
  dsimp [A, cDesc, β, qNext] at hp_mul ⊢; linarith

private lemma eventually_qNext_le_qBar_theta_eq_one [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ : ℝ} {U : Set X} (hκ : 0 < κ)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ 1)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      (∀ k, (compositeObj f g xBar).toReal ≤ S.Φ k) ∧
      ∃ (B : ℝ) (K : ℕ), 0 < B ∧
        ∀ k ≥ K,
          ‖S.x k - xBar‖ ≤ B * Real.sqrt (S.Φ k - (compositeObj f g xBar).toReal) ∧
          (compositeObj f g (S.x (k + 1))).toReal ≤ (compositeObj f g xBar).toReal := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  obtain ⟨hx_lim, hΔ_lim, hΦ_ge, C₁, C₂, M, N₀, hC₁, hC₂, hM, hN₀⟩ :=
    powerKL_tail_setup S hAss hφ hlim zero_lt_one hKL
  let cDesc : ℝ := S.δ * (S.pMin * S.γMin / 2)
  have hcDesc : 0 < cDesc := mul_pos S.hδ.1 (div_pos (mul_pos S.pMin_pos S.hγMin) two_pos)
  let ε : ℝ := cDesc / (κ * M) ^ 2
  have hε : 0 < ε := div_pos hcDesc (sq_pos_of_pos (mul_pos hκ hM))
  have hdiff_lim : Tendsto (fun k ↦ S.Φ k - S.Φ (k + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_sub_sub_cancel_right, sub_self] using
      hΔ_lim.sub (hΔ_lim.comp (tendsto_add_atTop_nat 1))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hdiff_lim.eventually (Iio_mem_nhds hε))
  let B : ℝ := C₁ + C₂ * κ
  have hB : 0 < B := add_pos hC₁ (mul_pos hC₂ hκ)
  refine ⟨hx_lim, hΦ_ge, B, max N₀ K₁, hB, fun k hk ↦ ?_⟩
  obtain ⟨hΔ_le1, hnorm_le, hkl_step⟩ := hN₀ k ((le_max_left N₀ K₁).trans hk)
  have hrpow_le : (S.Φ k - qBar) ^ (1 : ℝ) ≤ Real.sqrt (S.Φ k - qBar) := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_le_one (sub_nonneg.2 (hΦ_ge k)) hΔ_le1 (by norm_num) (by norm_num)
  have hB_bound : ‖S.x k - xBar‖ ≤ B * Real.sqrt (S.Φ k - qBar) :=
    hnorm_le.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hrpow_le (mul_pos hC₂ hκ).le)).trans_eq (by dsimp [B]; ring))
  refine ⟨hB_bound, ?_⟩
  by_contra hgt; push Not at hgt
  have hkl := hkl_step hgt
  rw [mul_one, sub_self, Real.rpow_zero, mul_one, ← mul_assoc] at hkl
  have hκM_pos : 0 < κ * M := mul_pos hκ hM
  have hsq_lb := pow_le_pow_left₀ (div_pos one_pos hκM_pos).le ((div_le_iff₀' hκM_pos).2 hkl) 2
  have hdrop : ε ≤ S.Φ k - S.Φ (k + 1) :=
    (by dsimp [ε]; ring : ε = cDesc * (1 / (κ * M)) ^ 2).trans_le
      ((mul_le_mul_of_nonneg_left hsq_lb hcDesc.le).trans (norm_sub_sq_le_phi_diff_rate S k))
  linarith [hK₁ k ((le_max_right N₀ K₁).trans hk)]

namespace AvgNPGSeq

/-- Convergence rates in the `θ = 1` regime: in a finite-dimensional real Hilbert space under
`ProxGradAssumptions f g`, if an average-line-search sequence `S : AvgNPGSeq f g` (with any
`pMin ∈ [4 / 5, 1]`) has an accumulation point `xBar` at which `compositeObj f g` satisfies the
Kurdyka–Łojasiewicz property with `powerDesingularizer κ 1` (`κ > 0`), then `S.x` converges to
`xBar`, the merit sequence eventually contracts by `(1 - S.pMin)` (hence converges Q-linearly to
`(compositeObj f g xBar).toReal`), and `S.x` converges R-linearly to `xBar`. -/
theorem rates_theta_eq_one [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ : ℝ} {U : Set X} (hκ : 0 < κ)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ 1)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      (∃ K : ℕ, ∀ k ≥ K,
        S.Φ (k + 1) - (compositeObj f g xBar).toReal ≤
          (1 - S.pMin) * (S.Φ k - (compositeObj f g xBar).toReal)) ∧
      ConvergesQLinearly S.Φ (compositeObj f g xBar).toReal ∧
      Optimization.ConvergesRLinearlyTo S.x xBar ∧
      ConvergesRLinearlyRoot S.x xBar := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  obtain ⟨hx_lim, hΦ_ge, B, K, hB, hK⟩ :=
    eventually_qNext_le_qBar_theta_eq_one S hAss hφ hlim hκ hKL
  have hcontract : ∀ k ≥ K, S.Φ (k + 1) - qBar ≤ (1 - S.pMin) * (S.Φ k - qBar) := fun k hk ↦ by
    have hp_mul := mul_nonpos_of_nonneg_of_nonpos S.pMin_pos.le (sub_nonpos.2 (hK k hk).2)
    linarith [phi_sub_qBar_succ_le_pMin S qBar k]
  have hqlin : ConvergesQLinearly S.Φ qBar := by
    refine convergesQLinearly_iff_exists_norm_le.2
      ⟨1 / 5, ⟨by norm_num, by norm_num⟩, eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩⟩
    have hnn0 : 0 ≤ S.Φ k - qBar := sub_nonneg.2 (hΦ_ge k)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hΦ_ge (k + 1))), Real.norm_of_nonneg hnn0]
    exact (hcontract k hk).trans
      (mul_le_mul_of_nonneg_right (by linarith [S.hpMin.1] : 1 - S.pMin ≤ 1 / 5) hnn0)
  obtain ⟨hrlin, hroot⟩ := convergesRLinearly_of_qLinear_phi hB hqlin
    (fun k _ ↦ sub_nonneg.2 (hΦ_ge k)) (fun k hk ↦ (hK k hk).1)
  exact ⟨hx_lim, ⟨K, hcontract⟩, hqlin, hrlin, hroot⟩

/-- Finite-step termination in the `θ = 1` regime when an average-line-search sequence
`S : AvgNPGSeq f g` eventually uses monotone averaging weights `S.p k = 1`: under the hypotheses of
`AvgNPGSeq.rates_theta_eq_one` together with `∃ N₀, ∀ k ≥ N₀, S.p k = 1`, both `S.Φ` and `S.x`
reach their limits in finitely many steps. -/
theorem finite_termination_theta_eq_one_of_monotone [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ : ℝ} {U : Set X} (hκ : 0 < κ)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ 1))
    (hmono : ∃ N₀ : ℕ, ∀ k ≥ N₀, S.p k = 1) :
    ∃ N : ℕ, ∀ k ≥ N, S.Φ k = (compositeObj f g xBar).toReal ∧ S.x k = xBar := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  obtain ⟨hx_lim, hΦ_ge, _, K, _, hK⟩ :=
    eventually_qNext_le_qBar_theta_eq_one S hAss hφ hlim hκ hKL
  rcases hmono with ⟨N₀, hN₀⟩
  let k₀ : ℕ := max K N₀
  have hΦ_k₀1 : S.Φ (k₀ + 1) = qBar := by
    have h1 := S.hΦ_succ k₀
    rw [hN₀ k₀ (le_max_right K N₀)] at h1
    exact le_antisymm (by linarith [(hK k₀ (le_max_left K N₀)).2]) (hΦ_ge (k₀ + 1))
  have hΦ_eq : ∀ k ≥ k₀ + 1, S.Φ k = qBar := fun k hk ↦
    le_antisymm ((S.phi_antitone hk).trans_eq hΦ_k₀1) (hΦ_ge k)
  have hcDesc : 0 < S.δ * (S.pMin * S.γMin / 2) :=
    mul_pos S.hδ.1 (div_pos (mul_pos S.pMin_pos S.hγMin) two_pos)
  have hx_step : ∀ k ≥ k₀ + 1, S.x (k + 1) = S.x k := fun k hk ↦ by
    have hsq := norm_sub_sq_le_phi_diff_rate S k
    rw [hΦ_eq k hk, hΦ_eq (k + 1) (hk.trans (Nat.le_succ k)), sub_self] at hsq
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (nonpos_of_mul_nonpos_right hsq hcDesc) (sq_nonneg _))))
  have hx_const : ∀ k ≥ k₀ + 1, S.x k = S.x (k₀ + 1) := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, hx_step (k₀ + 1 + d) (Nat.le_add_right _ _), ih (Nat.le_add_right _ _)]
  have hxBar_eq : S.x (k₀ + 1) = xBar := tendsto_nhds_unique tendsto_const_nhds
    (hx_lim.congr' ((eventually_ge_atTop (k₀ + 1)).mono hx_const))
  exact ⟨k₀ + 1, fun k hk ↦ ⟨hΦ_eq k hk, (hx_const k hk).trans hxBar_eq⟩⟩

/-- Linear convergence rates in the `θ ∈ [1 / 2, 1)` regime: in a finite-dimensional real Hilbert
space under `ProxGradAssumptions f g`, if an average-line-search sequence `S : AvgNPGSeq f g` (with
any `pMin ∈ [4 / 5, 1]`) has an accumulation point `xBar` at which `compositeObj f g` satisfies the
Kurdyka–Łojasiewicz property with `powerDesingularizer κ θ` (`κ > 0`, `θ ∈ Set.Ico (1 / 2) 1`),
then `S.x` converges to `xBar`, `S.Φ` converges Q-linearly to `(compositeObj f g xBar).toReal`,
and `S.x` converges R-linearly to `xBar`. -/
theorem rates_theta_ge_half [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ θ : ℝ} {U : Set X} (hκ : 0 < κ) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ θ)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      ConvergesQLinearly S.Φ (compositeObj f g xBar).toReal ∧
      Optimization.ConvergesRLinearlyTo S.x xBar ∧
      ConvergesRLinearlyRoot S.x xBar := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  obtain ⟨hx_lim, _, hΦ_ge, C₁, C₂, M, N₀, hC₁, hC₂, hM, hN₀⟩ :=
    powerKL_tail_setup S hAss hφ hlim hθ_pos hKL
  let cDesc : ℝ := S.δ * (S.pMin * S.γMin / 2)
  have hcDesc : 0 < cDesc := mul_pos S.hδ.1 (div_pos (mul_pos S.pMin_pos S.hγMin) two_pos)
  let β : ℝ := 1 / (2 * (1 - θ))
  have hβ_ge1 : 1 ≤ β :=
    (one_le_div (mul_pos two_pos (sub_pos.2 hθ.2))).2 (by linarith [hθ.1])
  let A : ℝ := (κ * θ * M) ^ 2 / cDesc
  have hA_pos : 0 < A := div_pos (sq_pos_of_pos (mul_pos (mul_pos hκ hθ_pos) hM)) hcDesc
  let D : ℝ := S.pMin * A ^ β
  have hD_pos : 0 < D := mul_pos S.pMin_pos (Real.rpow_pos_of_pos hA_pos _)
  let c : ℝ := (1 - S.pMin + D) / (1 + D)
  have hc_pos : 0 < c :=
    div_pos (add_pos_of_nonneg_of_pos (sub_nonneg.2 S.hpMin.2) hD_pos) (by linarith)
  have hc_lt1 : c < 1 := (div_lt_one (by linarith)).2 (by linarith [S.pMin_pos])
  have hqlin : ConvergesQLinearly S.Φ qBar := by
    refine convergesQLinearly_iff_exists_norm_le.2
      ⟨c, ⟨hc_pos, hc_lt1⟩, eventually_atTop.2 ⟨N₀, fun k hk ↦ ?_⟩⟩
    obtain ⟨hΔ_le1, _, hkl_step⟩ := hN₀ k hk
    have hnn0 : 0 ≤ S.Φ k - qBar := sub_nonneg.2 (hΦ_ge k)
    have hnn1 : 0 ≤ S.Φ (k + 1) - qBar := sub_nonneg.2 (hΦ_ge (k + 1))
    have hdiff_nn : 0 ≤ S.Φ k - S.Φ (k + 1) := sub_nonneg.2 (S.phi_antitone (Nat.le_succ k))
    have hrpow_step := phi_sub_succ_rpow_bound S hκ ⟨hθ_pos, hθ.2⟩ hM hkl_step
    have hrpow_le : (S.Φ k - S.Φ (k + 1)) ^ β ≤ S.Φ k - S.Φ (k + 1) := by
      simpa only [Real.rpow_one] using
        rpow_le_rpow_of_le_one hdiff_nn (by linarith) zero_lt_one hβ_ge1
    have hmul := mul_le_mul_of_nonneg_left hrpow_le hD_pos.le
    dsimp [D, A, cDesc, β] at hmul
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn0]
    dsimp [c]; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + D)]; linarith
  let B : ℝ := C₁ + C₂ * κ
  have hB : 0 < B := add_pos hC₁ (mul_pos hC₂ hκ)
  have htail_B : ∀ k ≥ N₀, ‖S.x k - xBar‖ ≤ B * Real.sqrt (S.Φ k - qBar) := fun k hk ↦ by
    obtain ⟨hΔ_le1, hnorm_le, _⟩ := hN₀ k hk
    have hrpow_le : (S.Φ k - qBar) ^ θ ≤ Real.sqrt (S.Φ k - qBar) := by
      rw [Real.sqrt_eq_rpow]
      exact rpow_le_rpow_of_le_one (sub_nonneg.2 (hΦ_ge k)) hΔ_le1 (by norm_num) hθ.1
    exact hnorm_le.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hrpow_le (mul_pos hC₂ hκ).le)).trans_eq (by dsimp [B]; ring))
  obtain ⟨hrlin, hroot⟩ := convergesRLinearly_of_qLinear_phi hB hqlin
    (fun k _ ↦ sub_nonneg.2 (hΦ_ge k)) htail_B
  exact ⟨hx_lim, hqlin, hrlin, hroot⟩

/-- Sublinear polynomial convergence rates in the `θ ∈ (0, 1 / 2)` regime: in a finite-dimensional
real Hilbert space under `ProxGradAssumptions f g`, if an average-line-search sequence
`S : AvgNPGSeq f g` (with any `pMin ∈ [4 / 5, 1]`) has an accumulation point `xBar` at which
`compositeObj f g` satisfies the Kurdyka–Łojasiewicz property with `powerDesingularizer κ θ`
(`κ > 0`, `θ ∈ Set.Ioo 0 (1 / 2)`), then `S.x` converges to `xBar` and there exist `η₁, η₂ > 0`
and `K : ℕ` such that `S.Φ k - (compositeObj f g xBar).toReal ≤ η₁ * k ^ (-(1 / (1 - 2 * θ)))`
and `‖S.x k - xBar‖ ≤ η₂ * k ^ (-(θ / (1 - 2 * θ)))` for all `k ≥ K`. -/
theorem rates_theta_lt_half [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η κ θ : ℝ} {U : Set X} (hκ : 0 < κ) (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U (powerDesingularizer κ θ)) :
    Tendsto S.x atTop (𝓝 xBar) ∧
      ∃ (η₁ η₂ : ℝ) (K : ℕ), 0 < η₁ ∧ 0 < η₂ ∧
        ∀ k ≥ K,
          S.Φ k - (compositeObj f g xBar).toReal ≤ η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * θ))) ∧
          ‖S.x k - xBar‖ ≤ η₂ * (k : ℝ) ^ (-(θ / (1 - 2 * θ))) := by
  let qBar : ℝ := (compositeObj f g xBar).toReal
  have hθ_lt1 : θ < 1 := hθ.2.trans (by norm_num)
  obtain ⟨hx_lim, _, hΦ_ge, C₁, C₂, M, N₀, hC₁, hC₂, hM, hN₀⟩ :=
    powerKL_tail_setup S hAss hφ hlim hθ.1 hKL
  let cDesc : ℝ := S.δ * (S.pMin * S.γMin / 2)
  have hcDesc : 0 < cDesc := mul_pos S.hδ.1 (div_pos (mul_pos S.pMin_pos S.hγMin) two_pos)
  let α : ℝ := 2 * (1 - θ)
  have hα_gt1 : 1 < α := by dsimp [α]; linarith [hθ.2]
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  let β : ℝ := 1 / α
  let A : ℝ := (κ * θ * M) ^ 2 / cDesc
  have hA_pos : 0 < A := div_pos (sq_pos_of_pos (mul_pos (mul_pos hκ hθ.1) hM)) hcDesc
  let C₀ : ℝ := 1 / S.pMin + A ^ β
  have hC₀_pos : 0 < C₀ := add_pos (one_div_pos.2 S.pMin_pos) (Real.rpow_pos_of_pos hA_pos _)
  let C : ℝ := C₀ ^ α
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC₀_pos _
  let Δ : ℕ → ℝ := fun k ↦ S.Φ k - qBar
  have hΔ_nn : ∀ k ≥ N₀, 0 ≤ Δ k := fun k _ ↦ sub_nonneg.2 (hΦ_ge k)
  have hΔ_anti : ∀ k ≥ N₀, Δ (k + 1) ≤ Δ k := fun k _ ↦
    sub_le_sub_right (S.phi_antitone (Nat.le_succ k)) qBar
  have hstep : ∀ k ≥ N₀, 0 < Δ k → Δ k ^ α ≤ C * (Δ k - Δ (k + 1)) := fun k hk hΔ_pos ↦ by
    obtain ⟨hΔ_le1, _, hkl_step⟩ := hN₀ k hk
    have hdiff_eq : Δ k - Δ (k + 1) = S.Φ k - S.Φ (k + 1) := by dsimp [Δ]; ring
    have hdiff_nn : 0 ≤ S.Φ k - S.Φ (k + 1) := sub_nonneg.2 (S.phi_antitone (Nat.le_succ k))
    have hdiff_le1 : S.Φ k - S.Φ (k + 1) ≤ 1 := by
      have h1 : 0 ≤ Δ (k + 1) := sub_nonneg.2 (hΦ_ge (k + 1))
      dsimp [Δ] at h1 hΔ_le1; linarith
    have hrpow_step := phi_sub_succ_rpow_bound S hκ ⟨hθ.1, hθ_lt1⟩ hM hkl_step
    have hp_Δ : S.pMin * Δ k ≤
        (S.Φ k - S.Φ (k + 1)) + S.pMin * A ^ β * (S.Φ k - S.Φ (k + 1)) ^ β := by
      dsimp [Δ, A, cDesc, β, α] at hrpow_step ⊢; linarith
    have hmul1 := mul_le_mul_of_nonneg_left hp_Δ (one_div_pos.2 S.pMin_pos).le
    have hc1 : (1 / S.pMin) * (S.pMin * Δ k) = Δ k := by field_simp [S.pMin_pos.ne']
    have hc2 : (1 / S.pMin) * (S.pMin * A ^ β * (S.Φ k - S.Φ (k + 1)) ^ β) =
        A ^ β * (S.Φ k - S.Φ (k + 1)) ^ β := by field_simp [S.pMin_pos.ne']
    have hlin_le_rpow : S.Φ k - S.Φ (k + 1) ≤ (S.Φ k - S.Φ (k + 1)) ^ β := by
      simpa only [Real.rpow_one] using rpow_le_rpow_of_le_one hdiff_nn hdiff_le1
        (one_div_pos.2 hα_pos) ((div_le_one hα_pos).2 hα_gt1.le)
    have hmul2 := mul_le_mul_of_nonneg_left hlin_le_rpow (one_div_pos.2 S.pMin_pos).le
    have hΔ_le_rpow : Δ k ≤ C₀ * (S.Φ k - S.Φ (k + 1)) ^ β := by dsimp [C₀]; linarith
    have hrpow_α := Real.rpow_le_rpow hΔ_pos.le hΔ_le_rpow hα_pos.le
    rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hdiff_nn _), ← Real.rpow_mul hdiff_nn,
      show β * α = 1 from one_div_mul_cancel hα_pos.ne', Real.rpow_one, ← hdiff_eq] at hrpow_α
    exact hrpow_α
  have hpoly := Optimization.rpow_tail_le_of_rpow_le_sub_succ_gt_one hα_gt1 hC_pos hΔ_nn hΔ_anti
    hstep
  have hα_sub : α - 1 = 1 - 2 * θ := by dsimp [α]; ring
  let η₁ : ℝ := ((1 - 2 * θ) / (2 * C)) ^ (-(1 / (1 - 2 * θ)))
  have hη₁ : 0 < η₁ :=
    Real.rpow_pos_of_pos (div_pos (by linarith [hθ.2]) (mul_pos two_pos hC_pos)) _
  let B : ℝ := C₁ + C₂ * κ
  have hB : 0 < B := add_pos hC₁ (mul_pos hC₂ hκ)
  let η₂ : ℝ := B * η₁ ^ θ
  have hη₂ : 0 < η₂ := mul_pos hB (Real.rpow_pos_of_pos hη₁ _)
  let K : ℕ := max N₀ (max (2 * N₀) 1)
  refine ⟨hx_lim, η₁, η₂, K, hη₁, hη₂, fun k hk ↦ ?_⟩
  have hkN₀ : N₀ ≤ k := (le_max_left N₀ _).trans hk
  have hΔ_rate : Δ k ≤ η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * θ))) := by
    have h1 := hpoly k ((le_max_right N₀ _).trans hk); rwa [hα_sub] at h1
  obtain ⟨hΔ_le1, hnorm_le, _⟩ := hN₀ k hkN₀
  have hsqrt_le : Real.sqrt (Δ k) ≤ (Δ k) ^ θ := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_le_one (hΔ_nn k hkN₀) hΔ_le1 hθ.1 hθ.2.le
  have hnorm_B : ‖S.x k - xBar‖ ≤ B * (Δ k) ^ θ :=
    hnorm_le.trans ((add_le_add (mul_le_mul_of_nonneg_left hsqrt_le hC₁.le) le_rfl).trans_eq
      (by dsimp [B]; ring))
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrpow_θ := Real.rpow_le_rpow (hΔ_nn k hkN₀) hΔ_rate hθ.1.le
  rw [Real.mul_rpow hη₁.le (Real.rpow_nonneg hk_nn _), ← Real.rpow_mul hk_nn,
    show -(1 / (1 - 2 * θ)) * θ = -(θ / (1 - 2 * θ)) by ring] at hrpow_θ
  exact ⟨hΔ_rate, hnorm_B.trans
    ((mul_le_mul_of_nonneg_left hrpow_θ hB.le).trans_eq (by dsimp [η₂]; ring))⟩

end AvgNPGSeq

end AvgKLRates

/-! ### 3. Non-Globally-Lipschitz `Fin 2` Non-Vacuity Witness -/

private noncomputable def witF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 ^ 4 + x 1 ^ 4) / 4

private def witG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((|x 0| + |x 1| : ℝ) : EReal)

private noncomputable def witGradVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 ^ 3) • EuclideanSpace.single 0 (1 : ℝ) + (x 1 ^ 3) • EuclideanSpace.single 1 (1 : ℝ)

private lemma contDiff_witF : ContDiff ℝ 1 witF := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((hp0.pow 4).add (hp1.pow 4)).div_const 4

private lemma gradient_witF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witF x = witGradVec x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hdf0 : HasFDerivAt witF
      ((1 / 4 : ℝ) •
        ((4 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ (4 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (4 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) ^ (4 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    (((hp0.pow 4).add (hp1.pow 4)).const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp [witF, Pi.add_apply]; ring)
  have hder : (1 / 4 : ℝ) •
      ((4 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ (4 - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (4 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) ^ (4 - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (witGradVec x) := by
    ext v
    simp only [witGradVec, InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul, smul_apply, add_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hder] at hdf0
  exact HasGradientAt.gradient hdf0

private lemma locallyLipschitz_gradient_witF : LocallyLipschitz (gradient witF) := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hcd : ContDiff ℝ 1 witGradVec :=
    ((hp0.pow 3).smul contDiff_const).add ((hp1.pow 3).smul contDiff_const)
  rw [funext gradient_witF]; exact hcd.locallyLipschitz

private lemma not_lipschitzWith_gradient_witF :
    ¬ ∃ L : ℝ≥0, LipschitzWith L (gradient witF) := by
  rintro ⟨L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let t : ℝ := (L : ℝ) + 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let x : EuclideanSpace ℝ (Fin 2) := t • e₀
  have hgx : gradient witF x = (t ^ 3) • e₀ := by rw [gradient_witF]; simp [witGradVec, x, e₀]
  have hg0 : gradient witF 0 = 0 := by rw [gradient_witF]; simp [witGradVec]
  have hlip := hL.dist_le_mul x 0
  rw [hgx, hg0, dist_zero_right, dist_zero_right, norm_smul, norm_smul, he₀_norm, mul_one,
    mul_one, Real.norm_of_nonneg (pow_nonneg ht_pos.le 3), Real.norm_of_nonneg ht_pos.le] at hlip
  have ht2 : (L : ℝ) < t ^ 2 := by dsimp [t]; nlinarith [NNReal.coe_nonneg L]
  have ht3 := mul_lt_mul_of_pos_right ht2 ht_pos
  linarith [show t ^ 2 * t = t ^ 3 by ring]

private lemma proxGradAssumptions_wit : ProxGradAssumptions witF witG := by
  have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + |x 1|) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)
  rw [proxGradAssumptions_iff]
  refine ⟨contDiff_witF, lsc_coe_of_continuous hcont_g, ⟨0, ?_⟩,
    ⟨0, 0, fun x ↦ by
      rw [inner_zero_left, zero_add]
      exact EReal.coe_le_coe_iff.2 (add_nonneg (abs_nonneg _) (abs_nonneg _))⟩,
    locallyLipschitz_gradient_witF⟩
  rintro _ ⟨x, _, rfl⟩; dsimp only
  rw [compositeObj_apply, witG, ← EReal.coe_add, EReal.toReal_coe]
  have hf_nn : 0 ≤ witF x := by dsimp [witF]; positivity
  positivity

private lemma norm_le_l1_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_abs (x 0), sq_abs (x 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x),
    Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hs

private lemma subgrad_and_kl_wit :
    (∀ {x v : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj witF witG) x → 1 ≤ ‖v‖) ∧
      HasKLPropertyAt (compositeObj witF witG) 0 := by
  have hboth := norm_subgrad_ge_one_and_kl_of_norm_minorant contDiff_witF
    (by rw [gradient_witF]; simp [witGradVec])
    (fun y ↦ by
      simp only [gradient_witF, witGradVec, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      rw [show y 0 ^ 3 * y 0 = y 0 ^ 4 by ring, show y 1 ^ 3 * y 1 = y 1 ^ 4 by ring]
      positivity)
    (by simp) norm_le_l1_fin2
    (fun x y a b ha hb ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      linarith)
  exact ⟨hboth.1, hasKLPropertyAt_iff.2 ⟨1, Set.univ, powerDesingularizer 1 1, hboth.2⟩⟩

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the quartic-`ℓ₁`
composite objective `f(x) = (x 0 ^ 4 + x 1 ^ 4) / 4` and `g(x) = |x 0| + |x 1|`,
`ProxGradAssumptions f g` holds while `gradient f` is not globally Lipschitz, `compositeObj f g`
satisfies `HasKLPropertyAt` at `0`, and there exists an average-line-search sequence
`S : AvgNPGSeq f g` starting from `S.x 0 ≠ 0` that converges to `0` with summable step lengths. -/
theorem witness_avgNPG_nonGloballyLipschitz :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (S : AvgNPGSeq f g),
      ProxGradAssumptions f g ∧
      (¬ ∃ L : ℝ≥0, LipschitzWith L (gradient f)) ∧
      HasKLPropertyAt (compositeObj f g) 0 ∧
      S.x 0 ≠ 0 ∧
      Tendsto S.x atTop (𝓝 0) ∧
      Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) := by
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hx0_ne : x0 ≠ 0 := by intro h; have h0 : x0 0 = 0 := by rw [h]; simp
                             simp [x0] at h0
  have hx0_dom : x0 ∈ effDom (compositeObj witF witG) := by
    rw [mem_effDom_compositeObj_iff, mem_effDom_iff]; exact EReal.coe_lt_top _
  obtain ⟨S, _, _, _, _, _, _, _, hx0_eq⟩ := exists_avgNPGSeq proxGradAssumptions_wit
    (τ := 2) (γMin := 1) (γMax := 1) (δ := 1 / 2) (pMin := 4 / 5)
    (p := fun _ ↦ 4 / 5) (γ0 := fun _ ↦ 1) (x0 := x0)
    (by norm_num) zero_lt_one le_rfl ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩
    (fun _ ↦ ⟨le_rfl, by norm_num⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩) hx0_dom
  have hball : ∀ k : ℕ, S.x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) := by
    intro k
    have hsub := (mem_sublevelSet_iff.1 (S.mem_sublevelSet k)).2
    rw [hx0_eq, compositeObj_apply, compositeObj_apply, witG, witG, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hqx0 : witF x0 + (|x0 0| + |x0 1|) = 5 / 4 := by simp [witF, x0]; norm_num
    have hf_nn : 0 ≤ witF (S.x k) := by dsimp [witF]; positivity
    rw [mem_closedBall_iff_norm_sub_le, sub_zero]
    exact (norm_le_l1_fin2 (S.x k)).trans (by linarith)
  obtain ⟨xBar, _, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4)).tendsto_subseq hball
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerLimitingSubdiff (compositeObj witF witG) xBar :=
    (isMStationaryPoint_iff_zero_mem_innerLimitingSubdiff contDiff_witF).1
      (S.isMStationaryPoint_and_limit_of_subseq proxGradAssumptions_wit hφ hlim).1
  have hxBar_eq : xBar = 0 := by
    by_contra hne; have hge1 := subgrad_and_kl_wit.1 hne h0_sub; rw [norm_zero] at hge1; linarith
  rw [hxBar_eq] at hlim
  obtain ⟨hx_lim, hsum⟩ :=
    S.tendsto_of_hasKLPropertyAt proxGradAssumptions_wit hφ hlim subgrad_and_kl_wit.2
  exact ⟨witF, witG, S, proxGradAssumptions_wit, not_lipschitzWith_gradient_witF,
    subgrad_and_kl_wit.2, hx0_eq ▸ hx0_ne, hx_lim, hsum⟩

end Papers.arxiv_2411_19256
