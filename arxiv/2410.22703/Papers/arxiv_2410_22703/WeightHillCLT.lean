module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_22703.Defs
public import Papers.arxiv_2410_22703.RenyiOrderStats

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.CentralLimitTheorem
import Papers.arxiv_2410_22703.SecondOrderRV
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Asymptotic Normality of the Weight-Based Hill Estimator and Shared Rényi CLT Helpers

Formalizes the i.i.d. weight-based Hill estimator asymptotic normality (`\eqref{eq:asympnormHP}`)
of Cirkovic, Wang, and Cline (`arXiv:2410.22703`, Section 4.1) under second-order regular
variation (`\eqref{eq:2rv}`) and `k(n) A(n / k(n)) → 0`, together with shared Rényi-representation
harmonic, concentration, and Lyapunov CLT helpers used across weight estimator CLT proofs.

## Main declarations

* `Papers.«arxiv-2410.22703».tendstoInDistribution_weightHill`: asymptotic normality of the
  weight-based Hill estimator `√(k n) * (hillEstimatorSeq n (k n) w - α⁻¹)` to
  `gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) _)`.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 4.1, equation `\eqref{eq:asympnormHP}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22703

/-! ### 1. Deterministic Order-Statistic, Harmonic, and Logarithm Helpers -/

section DeterministicHelpers

private lemma renyiExpOrderStat_antitone_of_nonneg {n : ℕ} {e : Fin n → ℝ}
    (he : ∀ j : Fin n, 0 ≤ e j) : Antitone (renyiExpOrderStat n e) := by
  intro a b hab; simp only [renyiExpOrderStat_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
    ⟨(Fin.le_def.mp hab).trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩)
    fun j _ _ ↦ by
      by_cases hjn : j < n <;>
        [exact div_nonneg (by simpa [hjn] using he ⟨j, hjn⟩) (by positivity); simp [hjn]]

/-- Splitting a Rényi exponential order statistic across an interval `[a, b)`. -/
theorem renyiExpOrderStat_ico_split {n a b : ℕ} (hab : a ≤ b) (hbn : b < n)
    (e : Fin n → ℝ) :
    renyiExpOrderStat n e ⟨a, by omega⟩ =
      (∑ j ∈ Finset.Ico a b, (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ)) +
        renyiExpOrderStat n e ⟨b, hbn⟩ := by
  simp only [renyiExpOrderStat_apply]
  rw [show Finset.Icc a (n - 1) = Finset.Ico a b ∪ Finset.Icc b (n - 1) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega)]

private lemma renyiExpOrderStat_split {m n : ℕ} (hmn : m < n) (e : Fin n → ℝ) (i : Fin m) :
    renyiExpOrderStat n e ⟨i.val, by omega⟩ =
      renyiExpOrderStat m (fun r : Fin m ↦ e ⟨r.val, by omega⟩) i +
        renyiExpOrderStat n e ⟨m, hmn⟩ := by
  rw [renyiExpOrderStat_ico_split (by omega : i.val ≤ m) hmn e]; congr 1
  simp only [renyiExpOrderStat_apply, show Finset.Icc i.val (m - 1) = Finset.Ico i.val m from by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := (Finset.mem_Ico.mp hj).2; simp [hjm, hjm.trans hmn]

/-- Telescoping sum over `Finset.Ico a b`. -/
theorem sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f (r + 1) - f r) = f b - f a := by
  induction hab with
  | refl => simp
  | step h ih => rw [Finset.sum_Ico_succ_top h, ih]; ring

private lemma sum_Icc_shift_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (a - 1) (b - 1), f (j + 1) = ∑ r ∈ Finset.Ico a (b + 1), f r :=
  Finset.sum_nbij' (· + 1) (· - 1)
    (fun _ hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp hr; omega))
    (fun _ _ ↦ rfl) (fun _ hr ↦ by have := Finset.mem_Ico.mp hr; omega) (fun _ _ ↦ rfl)

/-- Upper bound `log(r + 1) - log r ≤ 1 / r` for `1 ≤ r`. -/
theorem log_succ_sub_log_le {r : ℕ} (hr : 1 ≤ r) :
    Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) ≤ 1 / (r : ℝ) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [← Real.log_div (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0) hr0.ne',
    show ((r + 1 : ℕ) : ℝ) / (r : ℝ) = 1 + 1 / (r : ℝ) by push_cast; field_simp [hr0.ne']]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

private lemma sum_Icc_inv_bounds {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.log ((n : ℝ) / (m : ℝ)) ≤
        ∑ j ∈ Finset.Icc (m - 1) (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ∧
      ∑ j ∈ Finset.Icc (m - 1) (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ≤
        1 / (m : ℝ) + Real.log ((n : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  rw [sum_Icc_shift_one hm hmn (fun r ↦ (1 : ℝ) / (r : ℝ))]; constructor
  · have htel := sum_Ico_sub_succ (fun r ↦ Real.log (r : ℝ)) (Nat.le_succ_of_le hmn)
    rw [← Real.log_div (by positivity) hm_pos.ne'] at htel
    exact (Real.log_le_log (div_pos hn_pos hm_pos)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hm_pos.le)).trans
      (htel.symm.trans_le (Finset.sum_le_sum fun _ hr ↦
        log_succ_sub_log_le (hm.trans (Finset.mem_Ico.mp hr).1)))
  · rw [show Finset.Ico m (n + 1) = insert m (Finset.Ico (m + 1) (n + 1)) from by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have htel := sum_Ico_sub_succ (fun r ↦ Real.log ((r - 1 : ℕ) : ℝ)) (Nat.succ_le_succ hmn)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at htel
    rw [← Real.log_div hn_pos.ne' hm_pos.ne'] at htel
    have htail : ∑ r ∈ Finset.Ico (m + 1) (n + 1), (1 : ℝ) / (r : ℝ) ≤
        Real.log ((n : ℝ) / (m : ℝ)) := by
      refine (Finset.sum_le_sum fun r hr ↦ ?_).trans_eq htel
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
      have hrm : (0 : ℝ) < (r - 1 : ℕ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hr).1; omega)
      have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      rw [show (1 : ℝ) / (r : ℝ) = 1 - ((r : ℝ) / ((r - 1 : ℕ) : ℝ))⁻¹ by
        rw [inv_div, one_sub_div hr0.ne', Nat.cast_sub hr1, Nat.cast_one]; ring,
        ← Real.log_div hr0.ne' hrm.ne']
      exact Real.one_sub_inv_le_log_of_pos (div_pos hr0 hrm)
    linarith

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu0]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  · have hu_ge : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
    have hpos : 0 < 1 + u := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : 2 * u ≤ u / (1 + u) := (le_div_iff₀ hpos).mpr (by nlinarith)
    have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
    rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith)), abs_of_neg hu0]; linarith

end DeterministicHelpers

/-! ### 2. Exponential-Space Probability and Asymptotic Helpers -/

section ProbabilityHelpers

/-- From `k(n) / n → 0` and `0 < c`, `c * k(n) ≤ n` holds eventually. -/
theorem eventually_mul_le_of_div_tendsto_zero {c : ℕ} (hc : 0 < c) {k : ℕ → ℕ}
    (hkn : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, c * k n ≤ n := by
  filter_upwards [eventually_gt_atTop 0,
    hkn.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((c : ℝ) + 1)))] with n hn0 hlt
  have h1 : (k n : ℝ) * ((c : ℝ) + 1) < n := by
    have := (div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mp hlt
    rw [one_div, inv_mul_eq_div] at this; exact (lt_div_iff₀ (by positivity)).mp this
  exact_mod_cast (by nlinarith [(Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n)] :
    (c : ℝ) * (k n : ℝ) ≤ (k n : ℝ) * ((c : ℝ) + 1)).trans h1.le

/-- From `k(n) → ∞` and `k(n) / n → 0`, `n / k(n) → ∞`. -/
theorem tendsto_div_atTop_of_div_tendsto_zero {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hkn : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop := by
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ hkn ?_)).congr (fun n ↦ by dsimp [Function.comp_def]; rw [inv_div])
  filter_upwards [hk.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hk1 hn0
  exact div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hn0)

/-- From `k(n) → ∞` and `0 < p`, `(k n : ℝ) ^ (-p) → 0`. -/
theorem tendsto_natCast_rpow_neg {k : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hk : Tendsto k atTop atTop) : Tendsto (fun n ↦ (k n : ℝ) ^ (-p)) atTop (𝓝 0) := by
  have hcont := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at hcont
  refine (hcont.comp (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk))).congr'
    (hk.eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]

/-- From `(k n : ℝ) * f n → 0`, `(k n : ℝ) * |f n| → 0`. -/
theorem tendsto_natCast_mul_abs_zero {k : ℕ → ℕ} {f : ℕ → ℝ}
    (hf : Tendsto (fun n : ℕ ↦ (k n : ℝ) * f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * |f n|) atTop (𝓝 0) :=
  (by simpa using hf.abs : Tendsto (fun n ↦ |(k n : ℝ) * f n|) atTop (𝓝 0)).congr
    fun n ↦ by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Union bound under i.i.d. unit exponential measure discarding the null non-positive locus. -/
theorem measureReal_pi_exp_le_of_subset_bad (n : ℕ) {S B₁ B₂ : Set (Fin n → ℝ)}
    (hsub : S ⊆ {e | ¬ ∀ j : Fin n, 0 < e j} ∪ (B₁ ∪ B₂)) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real S ≤
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real B₁ +
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real B₂ := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hae : ∀ᵐ e : Fin n → ℝ ∂(Measure.pi fun _ ↦ ProbabilityTheory.expMeasure 1),
      ∀ j, 0 < e j := ae_all_iff.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (i := j)).eventually (ae_pos_expMeasure 1)
  have hnull : (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
      {e | ¬ ∀ j : Fin n, 0 < e j} = 0 := by
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  refine (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [hnull, zero_add]; exact measureReal_union_le _ _

private lemma measurePreserving_restrict_pi_expMeasure {m n : ℕ} (hmn : m ≤ n) :
    MeasurePreserving (fun (e : Fin n → ℝ) (r : Fin m) ↦ e ⟨r.val, by omega⟩)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let f : (Fin n → ℝ) → Fin m → ℝ := fun e r ↦ e ⟨r.val, by omega⟩
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  refine ⟨hf_meas, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi (fun _ ↦ by measurability))]
  let t : Fin n → Set ℝ := fun j ↦ if hj : j.val < m then s ⟨j.val, hj⟩ else Set.univ
  have hpre : f ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext e; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, f, t]
    exact ⟨fun h j ↦ by split_ifs with hj <;> [exact h ⟨j.val, hj⟩; trivial],
      fun h r ↦ by simpa [r.isLt] using h ⟨r.val, by omega⟩⟩
  rw [hpre, Measure.pi_pi]
  let incl : Fin m → Fin n := fun r ↦ ⟨r.val, by omega⟩
  have hinj : Function.Injective incl :=
    fun a b h ↦ Fin.ext (by simpa [incl] using congrArg Fin.val h)
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image incl)),
    Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
  · exact Finset.prod_congr rfl fun r _ ↦ by simp [incl, t, r.isLt]
  · intro j _ hj_not
    simp [t, show ¬ j.val < m from fun hlt ↦
      hj_not (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩), measure_univ]

/-- Measurability of the Rényi-transformed tail-quantile order-statistic vector. -/
theorem measurable_tailQuantile_exp_renyi (μ : Measure ℝ) (n : ℕ) :
    Measurable (fun e : Fin n → ℝ ↦ fun i : Fin n ↦
      tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) :=
  measurable_pi_iff.mpr fun i ↦ ((Measure.measurable_quantile μ).comp
    (measurable_const.sub (measurable_const.div Real.measurable_exp))).comp
    ((measurable_pi_apply i).comp (measurable_renyiExpOrderStat n))

/-- Transfer convergence in distribution from Rényi-represented exponential order statistics to
`μ`-order statistics. -/
theorem tendstoInDistribution_of_ordstat_exp
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {F : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hFm : ∀ n, Measurable (F n)) {v : ℝ≥0}
    (hexp : TendstoInDistribution
      (fun n (e : Fin n → ℝ) ↦
        F n fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (gaussianReal 0 v)) :
    TendstoInDistribution (fun n (w : Fin n → ℝ) ↦ F n (decreasingOrderStat n w))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (gaussianReal 0 v) := by
  let _ := h_exp
  have hdm (n : ℕ) : Measurable (decreasingOrderStat n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decreasingOrderStat n i
  refine ⟨fun n ↦ ((hFm n).comp (hdm n)).aemeasurable, hexp.aemeasurable_limit, ?_⟩
  have heq : (fun n ↦ (⟨(Measure.pi fun _ : Fin n ↦ μ).map
      (fun w ↦ F n (decreasingOrderStat n w)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).map
        (fun e ↦ F n fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))),
        inferInstance⟩ := funext fun n ↦ ProbabilityMeasure.toMeasure_injective <| by
    change (Measure.pi fun _ : Fin n ↦ μ).map (F n ∘ decreasingOrderStat n) =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).map
        (F n ∘ fun e i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i)))
    rw [← Measure.map_map (hFm n) (hdm n), eq_orddist_law hpos hcont n,
      Measure.map_map (hFm n) (measurable_tailQuantile_exp_renyi μ n)]
  rw [heq]; exact hexp.tendsto

/-- Lyapunov CLT for weighted sums `∑ j, c n j * (E_j - 1)` of i.i.d. unit exponentials. -/
theorem tendstoInDistribution_sum_mul_exp_sub_one
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {c : ℕ → ℕ → ℝ} {v : ℝ≥0}
    (hc_sq : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop (𝓝 (v : ℝ)))
    (hc_fourth : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 4) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) (e : Fin n → ℝ) ↦ ∑ j : Fin n, c n j.val * (e j - 1))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (gaussianReal 0 v) := by
  let _ := h_exp
  let P_exp : (n : ℕ) → Measure (Fin n → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  let X : (n : ℕ) → ℕ → (Fin n → ℝ) → ℝ :=
    fun n j e ↦ if hj : j < n then c n j * (e ⟨j, hj⟩ - 1) else 0
  have hint_eval {n : ℕ} (j : Fin n) {g : ℝ → ℝ} (hg : Continuous g) :
      ∫ e : Fin n → ℝ, g (e j) ∂P_exp n = ∫ x : ℝ, g x ∂ProbabilityTheory.expMeasure 1 := by
    rw [← (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) j).map_eq,
      integral_map (measurable_pi_apply j).aemeasurable hg.aestronglyMeasurable]
  have hx1 : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure 1) :=
    (integrable_pow_expMeasure one_pos 1).congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_exp4 : Integrable (fun x : ℝ ↦ (x - 1) ^ 4) (ProbabilityTheory.expMeasure 1) := by
    rw [show (fun x : ℝ ↦ (x - 1) ^ 4) =
        fun x ↦ x ^ 4 - 4 * x ^ 3 + 6 * x ^ 2 - 4 * x + 1 from funext fun _ ↦ by ring]
    exact ((((integrable_pow_expMeasure one_pos 4).sub
      ((integrable_pow_expMeasure one_pos 3).const_mul 4)).add
      ((integrable_pow_expMeasure one_pos 2).const_mul 6)).sub
      (hx1.const_mul 4)).add (integrable_const 1)
  have hmean_exp1 : ∫ x : ℝ, (x - 1) ∂(ProbabilityTheory.expMeasure 1) = 0 := by
    rw [integral_sub hx1 (integrable_const 1), integral_id_expMeasure one_pos, integral_const,
      probReal_univ, smul_eq_mul, one_mul, inv_one, sub_self]
  have hvar_exp1 : ∫ x : ℝ, (x - 1) ^ 2 ∂(ProbabilityTheory.expMeasure 1) = 1 := by
    have hx21 : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * x) (ProbabilityTheory.expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 2).sub (hx1.const_mul 2)
    have hsub : ∫ x : ℝ, (x ^ 2 - 2 * x) ∂(ProbabilityTheory.expMeasure 1) = 0 := by
      rw [integral_sub (integrable_pow_expMeasure one_pos 2) (hx1.const_mul 2),
        integral_const_mul, integral_sq_expMeasure one_pos, integral_id_expMeasure one_pos]
      norm_num
    rw [show (fun x : ℝ ↦ (x - 1) ^ 2) = fun x ↦ (x ^ 2 - 2 * x) + 1 from funext fun _ ↦ by ring,
      integral_add hx21 (integrable_const 1), hsub, zero_add, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  have hX_meas : ∀ n, ∀ j < n, AEStronglyMeasurable (X n j) (P_exp n) := fun n j hj ↦ by
    rw [show X n j = fun e : Fin n → ℝ ↦ c n j * (e ⟨j, hj⟩ - 1) from funext fun _ ↦ by
      simp [X, hj]]
    exact (measurable_const.mul
      ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).sub measurable_const)).aestronglyMeasurable
  have hX_pow4 (n j : ℕ) (hj : j < n) :
      (fun e : Fin n → ℝ ↦ |X n j e| ^ (2 + (2 : ℝ))) =
        fun e ↦ c n j ^ 4 * (e ⟨j, hj⟩ - 1) ^ 4 := funext fun _ ↦ by
    simp only [X, hj, ↓reduceDIte, show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      abs_mul, mul_pow]
    congr 1 <;> rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  have hX_int : ∀ n, ∀ j < n, Integrable (fun e ↦ |X n j e| ^ (2 + (2 : ℝ))) (P_exp n) :=
    fun n j hj ↦ (hX_pow4 n j hj).symm ▸ ((measurePreserving_eval
      (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) ⟨j, hj⟩).integrable_comp_of_integrable
      hint_exp4).const_mul (c n j ^ 4)
  have hX_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ e, |X n j e| ^ (2 + (2 : ℝ)) ∂P_exp n) atTop (𝓝 0) := by
    have hrew : (fun n ↦ ∑ j ∈ Finset.range n, ∫ e, |X n j e| ^ (2 + (2 : ℝ)) ∂P_exp n) =
        fun n ↦ (∫ x : ℝ, (x - 1) ^ 4 ∂ProbabilityTheory.expMeasure 1) *
          ∑ j ∈ Finset.range n, c n j ^ 4 := funext fun n ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn := Finset.mem_range.mp hj
      rw [hX_pow4 n j hjn, integral_const_mul,
        hint_eval ⟨j, hjn⟩ (by fun_prop : Continuous fun x : ℝ ↦ (x - 1) ^ 4), mul_comm]
    rw [hrew]; simpa using hc_fourth.const_mul _
  have hX_indep (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n)) (P_exp n) := by
    have hpi := iIndepFun_pi (μ := fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      fun _ ↦ measurable_id.aemeasurable
    let incl : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hinj : Function.Injective incl := fun _ _ h ↦ Subtype.ext (Fin.val_eq_of_eq h)
    exact ((hpi.precomp hinj).comp (fun j x ↦ c n j.1 * (x - 1)) (fun _ ↦ by fun_prop)).congr
      fun j ↦ Eventually.of_forall fun e ↦ by simp [X, incl, Finset.mem_range.mp j.2]
  have hX_mean (n : ℕ) {j : ℕ} (hj : j < n) : ∫ e, X n j e ∂P_exp n = 0 := by
    rw [show X n j = fun e : Fin n → ℝ ↦ c n j * (e ⟨j, hj⟩ - 1) from funext fun _ ↦ by
      simp [X, hj], integral_const_mul,
      hint_eval ⟨j, hj⟩ (by fun_prop : Continuous fun x : ℝ ↦ x - 1), hmean_exp1, mul_zero]
  have hX_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ e, X n j e ^ 2 ∂P_exp n)
      atTop (𝓝 (v : ℝ)) := hc_sq.congr fun n ↦ Finset.sum_congr rfl fun j hj ↦ by
    have hjn := Finset.mem_range.mp hj
    rw [show (fun e : Fin n → ℝ ↦ X n j e ^ 2) = fun e ↦ c n j ^ 2 * (e ⟨j, hjn⟩ - 1) ^ 2 from
      funext fun _ ↦ by simp [X, hjn, mul_pow], integral_const_mul,
      hint_eval ⟨j, hjn⟩ (by fun_prop : Continuous fun x : ℝ ↦ (x - 1) ^ 2), hvar_exp1, mul_one]
  refine (tendstoInDistribution_sum_of_lyapunov (P := P_exp) (k := id) (δ := 2) (by norm_num)
    hX_meas hX_int hX_lyap hX_indep (fun n _ hj ↦ hX_mean n hj) hX_var
    (HasLaw.id (μ := gaussianReal 0 v))).congr
    (fun n ↦ Eventually.of_forall fun e ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [X]

private lemma tendsto_prob_renyiExp_sub_log_div_zero
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {k' : ℕ → ℕ} (hk'_top : Tendsto k' atTop atTop)
    (hk'n_zero : Tendsto (fun n : ℕ ↦ (k' n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
      {e | ε ≤ if h : 0 < k' n ∧ k' n ≤ n then
        |renyiExpOrderStat n e ⟨k' n - 1, by omega⟩ - Real.log ((n : ℝ) / (k' n : ℝ))|
      else 0}) atTop (𝓝 0) := by
  let _ := h_exp
  have hk'_gt1 : ∀ᶠ n in atTop, 2 ≤ k' n := hk'_top.eventually_ge_atTop 2
  have hk'_le_n : ∀ᶠ n in atTop, k' n ≤ n := by
    simpa only [one_mul] using eventually_mul_le_of_div_tendsto_zero one_pos hk'n_zero
  let V : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.Icc (k' n - 1) (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2
  have hV_zero : Tendsto V atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop.comp hk'_top).atTop_add
          (tendsto_const_nhds (x := (-1 : ℝ)))))
    filter_upwards [hk'_gt1, hk'_le_n] with n hk2 hkn
    rw [show V n = ∑ r ∈ Finset.Ioc (k' n - 1) n, ((r : ℝ) ^ 2)⁻¹ from
      Finset.sum_nbij' (· + 1) (· - 1)
        (fun _ hj ↦ Finset.mem_Ioc.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun _ hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Ioc.mp hr; omega))
        (fun _ _ ↦ by simp) (fun _ hr ↦ by have := Finset.mem_Ioc.mp hr; omega)
        (fun _ _ ↦ by simp)]
    refine (sum_Ioc_inv_sq_le_sub (by omega : k' n - 1 ≠ 0) (by omega)).trans ?_
    dsimp only [Function.comp_apply]
    rw [Nat.cast_sub (by omega : 1 ≤ k' n), Nat.cast_one, one_div, ← sub_eq_add_neg]
    exact sub_le_self _ (by positivity)
  have hG_zero : Tendsto (fun n ↦ 2 * Real.exp (-(ε / 2) ^ 2 / (8 * V n))) atTop (𝓝 0) := by
    have hV_pos : ∀ᶠ n in atTop, 0 < V n := (hk'_gt1.and hk'_le_n).mono fun n ⟨hk2, hkn⟩ ↦
      Finset.sum_pos (fun _ _ ↦ by positivity) ⟨k' n - 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have h8V : Tendsto (fun n ↦ 8 * V n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hV_zero.const_mul 8
    have hinv := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ h8V (hV_pos.mono fun n hn ↦ by simp only [Set.mem_Ioi]; positivity))
    have h_arg : Tendsto (fun n ↦ -(ε / 2) ^ 2 / (8 * V n)) atTop atBot :=
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos (half_pos hε))) hinv).congr
        fun _ ↦ by dsimp only [Function.comp_apply]; ring
    have h2 := (tendsto_exp_atBot.comp h_arg).const_mul 2
    rw [mul_zero] at h2; exact h2.congr fun _ ↦ rfl
  have hE_zero : Tendsto (fun n ↦ 2 * Real.exp (-((k' n : ℝ) / 4) * (ε / 2))) atTop (𝓝 0) := by
    have h_arg : Tendsto (fun n ↦ -((k' n : ℝ) / 4) * (ε / 2)) atTop atBot :=
      (Tendsto.const_mul_atTop_of_neg (by linarith : -(ε / 8) < 0)
        (tendsto_natCast_atTop_atTop.comp hk'_top)).congr fun _ ↦ by
          dsimp only [Function.comp_apply]; ring
    have h2 := (tendsto_exp_atBot.comp h_arg).const_mul 2
    rw [mul_zero] at h2; exact h2.congr fun _ ↦ rfl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hG_zero.add hE_zero)
  have hk'_inv_lt : ∀ᶠ n in atTop, 1 / (k' n : ℝ) ≤ ε / 2 :=
    (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      (tendsto_natCast_atTop_atTop.comp hk'_top)).eventually_le_const (half_pos hε)
  filter_upwards [hk'_gt1, hk'_le_n, hk'_inv_lt] with n hk2 hkn hdet
  have hk0 : 0 < k' n := by omega
  let i : Fin n := ⟨k' n - 1, by omega⟩
  let S_n : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)
  have hS_bd := sum_Icc_inv_bounds hk0 hkn
  have hS_abs : |S_n - Real.log ((n : ℝ) / (k' n : ℝ))| ≤ ε / 2 := by
    dsimp only [S_n, i]; rw [abs_of_nonneg (sub_nonneg.mpr hS_bd.1)]; linarith [hS_bd.2]
  have hsub : {e : Fin n → ℝ | ε ≤ if h : 0 < k' n ∧ k' n ≤ n then
        |renyiExpOrderStat n e ⟨k' n - 1, by omega⟩ - Real.log ((n : ℝ) / (k' n : ℝ))| else 0} ⊆
      {e : Fin n → ℝ | ε / 2 ≤ |∑ j ∈ Finset.Icc i.val (n - 1),
        ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|} := fun e he ↦ by
    simp only [mem_ofPred_eq, dite_eq_left (⟨hk0, hkn⟩ : 0 < k' n ∧ k' n ≤ n)] at he ⊢
    have hdiff_eq : renyiExpOrderStat n e i - S_n = ∑ j ∈ Finset.Icc i.val (n - 1),
        ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ) := by
      simp only [renyiExpOrderStat_apply, S_n, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hdiff_eq]; linarith [abs_sub_le (renyiExpOrderStat n e i) S_n (Real.log ((n : ℝ) / k' n))]
  refine (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    ((lem_conc_exp n i (half_pos hε)).trans ?_)
  split_ifs with hle
  · exact le_add_of_le_of_nonneg le_rfl (by positivity)
  · rw [show ((i.val + 1 : ℕ) : ℝ) = (k' n : ℝ) by dsimp only [i]; rw [Nat.sub_add_cancel hk0]]
    exact le_add_of_nonneg_of_le (by positivity) le_rfl

/-- High-probability localization `exp (Y_{(k')}) / (n / k') ∈ [1/2, 2]`. -/
theorem tendsto_prob_renyiExp_div_mem_Icc
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {k' : ℕ → ℕ} (hk'_top : Tendsto k' atTop atTop)
    (hk'n_zero : Tendsto (fun n : ℕ ↦ (k' n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
      {e | ¬ (0 < k' n ∧ k' n ≤ n ∧
        (if h : 0 < k' n ∧ k' n ≤ n then
          Real.exp (renyiExpOrderStat n e ⟨k' n - 1, by omega⟩) / ((n : ℝ) / (k' n : ℝ))
        else 0) ∈ Icc (1 / 2 : ℝ) 2)}) atTop (𝓝 0) := by
  let _ := h_exp
  have hk'_gt1 : ∀ᶠ n in atTop, 1 ≤ k' n := hk'_top.eventually_ge_atTop 1
  have hk'_le_n : ∀ᶠ n in atTop, k' n ≤ n := by
    simpa only [one_mul] using eventually_mul_le_of_div_tendsto_zero one_pos hk'n_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_renyiExp_sub_log_div_zero h_exp hk'_top hk'n_zero (Real.log_pos one_lt_two))
  filter_upwards [hk'_gt1, hk'_le_n] with n hk1 hkn
  refine measureReal_mono (h₂ := measure_ne_top _ _) fun e he ↦ ?_
  have hpair : 0 < k' n ∧ k' n ≤ n := ⟨hk1, hkn⟩
  simp only [mem_ofPred_eq, not_and, dite_eq_left hpair] at he ⊢
  by_contra! hlt
  have htn_pos : 0 < (n : ℝ) / (k' n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hk1 hkn)) (Nat.cast_pos.mpr hk1)
  have h_abs := abs_lt.mp hlt
  have h_lo : (1 / 2 : ℝ) ≤
      Real.exp (renyiExpOrderStat n e ⟨k' n - 1, by omega⟩) / ((n : ℝ) / (k' n : ℝ)) := by
    rw [le_div_iff₀ htn_pos, one_div_mul_eq_div, ← Real.exp_log htn_pos,
      ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub, Real.exp_le_exp]; linarith
  have h_hi : Real.exp (renyiExpOrderStat n e ⟨k' n - 1, by omega⟩) /
      ((n : ℝ) / (k' n : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ htn_pos, ← Real.exp_log htn_pos,
      ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]; linarith
  exact he hk1 hkn ⟨h_lo, h_hi⟩

/-- Uniform local multiplicative bound `|A (y * t)| ≤ (2 ^ (-ρ) + 1) * |A t|` for `y ∈ [1/2, 2]`
under second-order regular variation. -/
theorem exists_abs_A_mul_factor_of_2rv {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) :
    ∃ T_A > 1, (∀ t ≥ T_A, 0 < tailQuantile μ t ∧ A t ≠ 0) ∧
      ∀ t ≥ T_A, ∀ y ∈ Icc (1 / 2 : ℝ) 2, |A (y * t)| ≤ (2 ^ (-ρ) + 1) * |A t| := by
  have hρ : ρ ≤ 0 := (hasSecondOrderRegularVariation_def _ _ _ _ ▸ h2rv).2.1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (h2rv.tendstoUniformlyOn_abs_div hrv (a := 1 / 2) (b := 2) (by norm_num)) 1 zero_lt_one)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((hasRegularlyVaryingTailQuantile_iff.mp hrv).2.eventually_pos)
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
    ((hasSecondOrderRegularVariation_def _ _ _ _ ▸ h2rv).2.2.1.elim
      (·.mono fun _ h ↦ h.ne') (·.mono fun _ h ↦ h.ne))
  refine ⟨max 2 (max T₁ (max T₂ T₃)), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun t ht ↦ ?_,
    fun t ht y hy ↦ ?_⟩
  · have ht' := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    exact ⟨hT₂ t ((le_max_left _ _).trans ht'), hT₃ t ((le_max_right _ _).trans ht')⟩
  · have hdist : |A (y * t) / A t - y ^ ρ| < 1 := by
      simpa [Real.dist_eq, abs_sub_comm] using
        hT₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) y hy
    have hy_rpow : |y ^ ρ| ≤ 2 ^ (-ρ) := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith [hy.1]) ρ)]
      have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hy.1 hρ
      rwa [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num)] at h1
    have hquot : |A (y * t) / A t| ≤ 2 ^ (-ρ) + 1 := by
      linarith [abs_sub_abs_le_abs_sub (A (y * t) / A t) (y ^ ρ)]
    rw [abs_div] at hquot
    exact (div_le_iff₀ (abs_pos.mpr (hT₃ t ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))))).mp hquot

end ProbabilityHelpers

/-! ### 3. Asymptotic Normality of the Weight-Based Hill Estimator -/

section HillEstimator

private noncomputable def hillOfOrderStat (n k : ℕ) (y : Fin n → ℝ) : ℝ :=
  if hk : 1 < k ∧ k ≤ n then
    ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
      Real.log (y ⟨i.val, by omega⟩ / y ⟨k - 1, by omega⟩)
  else 0

private lemma measurable_hillOfOrderStat (n k : ℕ) : Measurable (hillOfOrderStat n k) := by
  unfold hillOfOrderStat; split_ifs
  · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦
      Real.measurable_log.comp ((measurable_pi_apply _).div (measurable_pi_apply _)))
  · exact measurable_const

private noncomputable def hillMain (α : ℝ) (k : ℕ → ℕ) (n : ℕ) (e : Fin n → ℝ) : ℝ :=
  if hk : 1 < k n ∧ k n ≤ n then
    Real.sqrt ((k n : ℝ) / ((k n - 1 : ℕ) : ℝ)) *
      ((Real.sqrt ((k n - 1 : ℕ) : ℝ))⁻¹ *
        ∑ j : Fin (k n - 1), α⁻¹ * (e ⟨j.val, by omega⟩ - 1))
  else 0

private lemma tendstoInDistribution_hillMain
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {α : ℝ} (k : ℕ → ℕ) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution (hillMain α k) atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) := by
  let _ := h_exp
  have hk_gt1 : ∀ᶠ n in atTop, 2 ≤ k n := hk_top.eventually_ge_atTop 2
  have hk_le_n : ∀ᶠ n in atTop, k n ≤ n := by
    simpa only [one_mul] using eventually_mul_le_of_div_tendsto_zero one_pos hkn_zero
  let c : ℕ → ℕ → ℝ := fun n j ↦
    if 1 < k n ∧ k n ≤ n ∧ j < k n - 1 then α⁻¹ / Real.sqrt ((k n - 1 : ℕ) : ℝ) else 0
  have hc_sq : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop
      (𝓝 ((NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹) : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ((hk_gt1.and hk_le_n).mono fun n ⟨hk2, hkn⟩ ↦ Eq.symm ?_)
    dsimp only; have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k n - 1 ≤ n)) (fun j _ hj2 ↦ by
      simp only [Finset.mem_range] at hj2; simp [c, hj2])]
    have heq : ∑ j ∈ Finset.range (k n - 1), c n j ^ 2 =
        ∑ _ ∈ Finset.range (k n - 1), (α⁻¹) ^ 2 / ((k n - 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [Finset.mem_range] at hj
        simp only [c, ite_eq_left (⟨by omega, hkn, hj⟩ : 1 < k n ∧ k n ≤ n ∧ j < k n - 1),
          div_pow, Real.sq_sqrt hm_pos.le]
    rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']; rfl
  have hc_fourth : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 4) atTop (𝓝 0) := by
    have hk_r : Tendsto (fun n ↦ ((k n - 1 : ℕ) : ℝ)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hk_top).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
        |>.congr' (hk_gt1.mono fun n hk2 ↦ by
          dsimp only [Function.comp_apply]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring)
    refine ((tendsto_const_nhds (x := (α⁻¹) ^ 4)).div_atTop hk_r).congr'
      ((hk_gt1.and hk_le_n).mono fun n ⟨hk2, hkn⟩ ↦ Eq.symm ?_)
    dsimp only; have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k n - 1 ≤ n)) (fun j _ hj2 ↦ by
      simp only [Finset.mem_range] at hj2; simp [c, hj2])]
    have heq : ∑ j ∈ Finset.range (k n - 1), c n j ^ 4 =
        ∑ _ ∈ Finset.range (k n - 1), (α⁻¹) ^ 4 / ((k n - 1 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [Finset.mem_range] at hj
        simp only [c, ite_eq_left (⟨by omega, hkn, hj⟩ : 1 < k n ∧ k n ≤ n ∧ j < k n - 1),
          div_pow, show Real.sqrt ((k n - 1 : ℕ) : ℝ) ^ 4 = ((k n - 1 : ℕ) : ℝ) ^ 2 by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hm_pos.le]]
    rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm_pos.ne']
  have hS := tendstoInDistribution_sum_mul_exp_sub_one h_exp hc_sq hc_fourth
  let w : ℕ → ℝ := fun n ↦
    if 1 < k n ∧ k n ≤ n then Real.sqrt ((k n : ℝ) / ((k n - 1 : ℕ) : ℝ)) else 0
  have hw_lim : Tendsto w atTop (𝓝 1) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hk_top))).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, inv_one] at hlim
    have h_ratio : Tendsto (fun n ↦ (k n : ℝ) / ((k n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      refine hlim.congr' (hk_gt1.mono fun n hk2 ↦ ?_)
      have hk_pos : (0 : ℝ) < k n := by positivity
      have hsub : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
      have hkm1_ne : (k n : ℝ) - 1 ≠ 0 := by linarith [(show (2 : ℝ) ≤ k n by exact_mod_cast hk2)]
      dsimp only [Function.comp_apply]; rw [hsub]; field_simp [hk_pos.ne', hkm1_ne]
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp h_ratio
    rw [Real.sqrt_one] at hsqrt
    exact (hsqrt.congr fun _ ↦ rfl).congr'
      ((hk_gt1.and hk_le_n).mono fun n ⟨hk2, hkn⟩ ↦ by simp [w, (by omega : 1 < k n), hkn])
  have hprod := hS.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n (_ : Fin n → ℝ) ↦ w n) (c := (1 : ℝ)) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ((hw_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono
        fun n hn ↦ Eq.symm ?_)
      dsimp only
      rw [show {e : Fin n → ℝ | ε ≤ dist (w n) 1} = ∅ from Set.eq_empty_of_forall_notMem
        fun _ h ↦ not_lt_of_ge h hn, measureReal_empty]
  have heq : (fun n (e : Fin n → ℝ) ↦ w n * ∑ j : Fin n, c n j.val * (e j - 1)) =
      hillMain α k := by
    ext n e; dsimp only [w, hillMain]; split_ifs with h
    · congr 1
      have h_lhs : ∑ j : Fin n, c n j.val * (e j - 1) =
          ∑ j ∈ Finset.range n, (if hj : j < n then c n j * (e ⟨j, hj⟩ - 1) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
      rw [h_lhs, ← Finset.sum_subset (Finset.range_mono (by omega : k n - 1 ≤ n))
          (fun j hj1 hj2 ↦ by simp only [Finset.mem_range] at hj1 hj2; simp [c, hj2]),
        ← Fin.sum_univ_eq_sum_range (f := fun j ↦ if hj : j < n then c n j * (e ⟨j, hj⟩ - 1)
          else 0), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c, ite_eq_left (⟨h.1, h.2, j.isLt⟩ : 1 < k n ∧ k n ≤ n ∧ j.val < k n - 1),
        show j.val < n by omega, ↓reduceDIte, div_eq_inv_mul]; ring
    · simp [c]
  simpa only [one_mul, heq] using hprod

private lemma tendsto_prob_weightHill_rem
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkA : Tendsto (fun n : ℕ ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
      {e | ε ≤ dist (Real.sqrt (k n : ℝ) * (hillOfOrderStat n (k n)
        (fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) - α⁻¹))
        (hillMain α k n e)}) atTop (𝓝 0) := by
  let _ := h_exp
  let P_exp : (n : ℕ) → Measure (Fin n → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  obtain ⟨C, hC_pos, T₂, hT₂_gt1, _, h_potter⟩ :=
    h2rv.exists_potter_bound_Ici_one hrv (δ := (1 / 8 : ℝ)) (by norm_num)
  obtain ⟨T_A, _, _, hA_mul⟩ := exists_abs_A_mul_factor_of_2rv hrv h2rv
  let C' : ℝ := C * (2 ^ (-ρ) + 1) * Real.exp (5 / 8)
  have hC'_pos : 0 < C' := by positivity
  have hk_gt1 : ∀ᶠ n in atTop, 2 ≤ k n := hk_top.eventually_ge_atTop 2
  have hk_le_n : ∀ᶠ n in atTop, k n ≤ n := by
    simpa only [one_mul] using eventually_mul_le_of_div_tendsto_zero one_pos hkn_zero
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  have hk_neg_q := tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 4) hk_top
  have hkA_abs := tendsto_natCast_mul_abs_zero hkA
  have hrem_det : Tendsto (fun n ↦ 2 * C' * (k n : ℝ) ^ (-(1 / 4 : ℝ)) *
      ((k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|)) atTop (𝓝 0) := by
    simpa using (hk_neg_q.const_mul (2 * C')).mul hkA_abs
  have h_small_det : Tendsto (fun n ↦ C' * ((k n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      |A ((n : ℝ) / (k n : ℝ))|) atTop (𝓝 0) := by
    have h_up : Tendsto (fun n ↦ C' * (k n : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|)) atTop (𝓝 0) := by
      simpa using (hk_neg_q.const_mul C').mul hkA_abs
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h_up
    filter_upwards [hk_gt1] with n hk2
    have hk_pos : (0 : ℝ) < k n := by positivity
    have hpow_le : ((k n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (k n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (k n) 1) (by norm_num)
    have h_eq : (k n : ℝ) ^ (1 / 4 : ℝ) = (k n : ℝ) ^ (-(1 / 4 : ℝ)) * (k n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have h_half : (k n : ℝ) ^ (1 / 2 : ℝ) ≤ (k n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k n))
        (by norm_num)).trans_eq (Real.rpow_one _)
    calc C' * ((k n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * |A ((n : ℝ) / (k n : ℝ))|
        ≤ C' * (k n : ℝ) ^ (1 / 4 : ℝ) * |A ((n : ℝ) / (k n : ℝ))| := by gcongr
      _ = C' * (k n : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((k n : ℝ) ^ (1 / 2 : ℝ) * |A ((n : ℝ) / (k n : ℝ))|) := by rw [h_eq]; ring
      _ ≤ C' * (k n : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|) := by gcongr
  let B₁ (n : ℕ) : Set (Fin n → ℝ) :=
    {e | ¬ (0 < k n ∧ k n ≤ n ∧
      (if h : 0 < k n ∧ k n ≤ n then
        Real.exp (renyiExpOrderStat n e ⟨k n - 1, by omega⟩) / ((n : ℝ) / (k n : ℝ))
      else 0) ∈ Icc (1 / 2 : ℝ) 2)}
  let B₂ (n : ℕ) : Set (Fin n → ℝ) :=
    {e | Real.log ((k n - 1 : ℕ) : ℝ) + 4 ≤
      |∑ j ∈ Finset.Icc 0 (k n - 2),
        ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|}
  have hB₁_zero := tendsto_prob_renyiExp_div_mem_Icc h_exp hk_top hkn_zero
  have hB₂_zero : Tendsto (fun n ↦ (P_exp n).real (B₂ n)) atTop (𝓝 0) := by
    have hk_r : Tendsto (fun n ↦ ((k n - 1 : ℕ) : ℝ)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hk_top).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
        |>.congr' (hk_gt1.mono fun n hk2 ↦ by
          dsimp only [Function.comp_apply]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring)
    have h_arg : Tendsto (fun n ↦ -(1 / 4 : ℝ) * (Real.log ((k n - 1 : ℕ) : ℝ) + 4))
        atTop atBot :=
      (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0)
        ((Real.tendsto_log_atTop.comp hk_r).atTop_add tendsto_const_nhds)).congr fun _ ↦ rfl
    have h_bd : Tendsto (fun n ↦ 2 * Real.exp (-(1 / 4 : ℝ) *
        (Real.log ((k n - 1 : ℕ) : ℝ) + 4))) atTop (𝓝 0) := by
      have h2 := (tendsto_exp_atBot.comp h_arg).const_mul 2
      rw [mul_zero] at h2; exact h2.congr fun _ ↦ rfl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_bd
    filter_upwards [hk_gt1, hk_le_n] with n hk2 hkn
    have hm_pos : 0 < k n - 1 := by omega
    let m : ℕ := k n - 1
    let proj : (Fin n → ℝ) → Fin m → ℝ := fun e r ↦ e ⟨r.val, by omega⟩
    let E_m : Set (Fin m → ℝ) := {e' | Real.log (m : ℝ) + 4 ≤
      |∑ j ∈ Finset.Icc 0 (m - 1),
        ((if hj : j < m then e' ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|}
    have hE_m_meas : MeasurableSet E_m := measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦ by
        by_cases hj : j < m
        · simp only [hj, ↓reduceDIte]
          exact ((measurable_pi_apply _).sub measurable_const).div_const _
        · simp [hj]))
    have hB₂_eq : B₂ n = proj ⁻¹' E_m := by
      ext e; simp only [B₂, mem_ofPred_eq, Set.mem_preimage, E_m, m, proj]
      have hsum : ∑ j ∈ Finset.Icc 0 (k n - 2),
            ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.Icc 0 (k n - 1 - 1),
            ((if hj : j < k n - 1 then e ⟨j, by omega⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ) := by
        rw [show k n - 1 - 1 = k n - 2 by omega]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have hj_le := (Finset.mem_Icc.mp hj).2
          simp [show j < n by omega, show j < k n - 1 by omega]
      rw [hsum]
    rw [hB₂_eq, (measurePreserving_restrict_pi_expMeasure (m := m) (n := n)
      (by omega)).measureReal_preimage hE_m_meas.nullMeasurableSet]
    have hpi_lt : Real.pi ^ 2 / 3 < Real.log (m : ℝ) + 4 := by
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm_pos)
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    simpa [E_m] using lem_conc_exp_of_pi_sq_div_three_lt m ⟨0, hm_pos⟩ hpi_lt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hB₁_zero.add hB₂_zero)
  filter_upwards [hk_gt1, hk_le_n, htn_top.eventually_ge_atTop (2 * max T₂ T_A),
    h_small_det.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hrem_det.eventually (gt_mem_nhds hε)] with n hk2 hkn htn_ge h_half h_rem_lt
  refine measureReal_pi_exp_le_of_subset_bad n ?_
  intro e he; by_contra! hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  obtain ⟨hpos_not, hnot1, hnot2⟩ := hnot
  have he_pos : ∀ j : Fin n, 0 < e j := fun j ↦ lt_of_not_ge fun hle ↦ hpos_not ⟨j, hle⟩
  have hT_mem : Real.exp (renyiExpOrderStat n e ⟨k n - 1, by omega⟩) / ((n : ℝ) / (k n : ℝ)) ∈
      Icc (1 / 2 : ℝ) 2 := by
    by_contra h_bad
    exact hnot1 fun h1 h2 h3 ↦ h_bad (by rwa [dite_eq_left ⟨h1, h2⟩] at h3)
  let m : ℕ := k n - 1
  have hm_pos : 0 < m := by omega
  have hmn : m < n := by omega
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlog_lt : |∑ j ∈ Finset.Icc 0 (k n - 2),
      ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)| <
      Real.log (m : ℝ) + 4 := by
    by_contra! h_bad; exact hnot2 h_bad
  let t_n : ℝ := (n : ℝ) / (k n : ℝ)
  have htn_pos : 0 < t_n := div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  let T_n : ℝ := Real.exp (renyiExpOrderStat n e ⟨m, hmn⟩)
  have hT_ge_T₂ : T₂ ≤ T_n := by
    have h := hT_mem.1; rw [le_div_iff₀ htn_pos] at h
    exact (le_max_left _ _).trans (by linarith [htn_ge])
  have hAT_le : |A T_n| ≤ (2 ^ (-ρ) + 1) * |A t_n| := by
    have hTA_t : T_A ≤ t_n := by linarith [le_max_right T₂ T_A, htn_ge, hT₂_gt1]
    rw [show T_n = (T_n / t_n) * t_n by field_simp [htn_pos.ne']]
    exact hA_mul t_n hTA_t (T_n / t_n) hT_mem
  let e_sub : Fin m → ℝ := fun r ↦ e ⟨r.val, by omega⟩
  let X : Fin m → ℝ := fun i ↦ Real.exp (renyiExpOrderStat m e_sub i)
  have hX_ge1 (i : Fin m) : 1 ≤ X i := Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ by
    by_cases hj : j < m <;> [exact div_nonneg (by simpa [hj] using (he_pos ⟨j, by omega⟩).le)
      (by positivity); simp [hj]])
  have hX_le (i : Fin m) : X i ≤ Real.exp 5 * (m : ℝ) ^ 2 := by
    have h_le0 := renyiExpOrderStat_antitone_of_nonneg (e := e_sub)
      (fun r ↦ (he_pos ⟨r.val, by omega⟩).le) (show (⟨0, hm_pos⟩ : Fin m) ≤ i from Nat.zero_le _)
    let S'_m : ℝ := ∑ j ∈ Finset.Icc 0 (m - 1), 1 / ((j + 1 : ℕ) : ℝ)
    have hS'_le : S'_m ≤ 1 + Real.log (m : ℝ) := by
      simpa [S'_m] using (sum_Icc_inv_bounds le_rfl hm_pos).2
    have hdiff_eq : renyiExpOrderStat m e_sub ⟨0, hm_pos⟩ - S'_m =
        ∑ j ∈ Finset.Icc 0 (k n - 2),
          ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ) := by
      simp only [renyiExpOrderStat_apply, S'_m, ← Finset.sum_sub_distrib, m,
        show k n - 1 - 1 = k n - 2 by omega]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).2
        simp [e_sub, show j < k n - 1 by omega, show j < n by omega]; ring
    have h_ren0 : renyiExpOrderStat m e_sub ⟨0, hm_pos⟩ ≤ 2 * Real.log (m : ℝ) + 5 := by
      linarith [(le_abs_self _).trans_lt (hdiff_eq ▸ hlog_lt)]
    refine (Real.exp_le_exp.mpr (h_le0.trans h_ren0)).trans_eq ?_
    rw [Real.exp_add, show (2 : ℝ) * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hm_real 2)]; ring
  have hX_rpow_le (i : Fin m) :
      X i ^ (1 / 8 : ℝ) ≤ Real.exp (5 / 8) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    refine (Real.rpow_le_rpow (Real.exp_pos _).le (hX_le i) (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (Real.exp_pos _).le (pow_nonneg hm_real.le 2), ← Real.exp_mul,
      show (5 : ℝ) * (1 / 8 : ℝ) = 5 / 8 by ring, ← Real.rpow_natCast (m : ℝ) 2,
      ← Real.rpow_mul hm_real.le, Nat.cast_ofNat, show (2 : ℝ) * (1 / 8 : ℝ) = 1 / 4 by ring]
  have hlog_term (i : Fin m) :
      Real.log (tailQuantile μ (Real.exp (renyiExpOrderStat n e ⟨i.val, by omega⟩)) /
        tailQuantile μ T_n) =
      Real.log ((tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹) +
        α⁻¹ * renyiExpOrderStat m e_sub i ∧
      |Real.log ((tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹)| ≤
        2 * C' * (m : ℝ) ^ (1 / 4 : ℝ) * |A t_n| := by
    have harg_eq : Real.exp (renyiExpOrderStat n e ⟨i.val, by omega⟩) = T_n * X i := by
      dsimp only [T_n, X, e_sub]; rw [renyiExpOrderStat_split hmn e i, Real.exp_add, mul_comm]
    have hXi_pos : 0 < X i := Real.exp_pos _
    have hXr_pos : 0 < X i ^ α⁻¹ := Real.rpow_pos_of_pos hXi_pos _
    have hu_bd : |(tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹ - 1| ≤
        C' * (m : ℝ) ^ (1 / 4 : ℝ) * |A t_n| := by
      rw [show (tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹ - 1 =
          (tailQuantile μ (T_n * X i) / tailQuantile μ T_n - X i ^ α⁻¹) / X i ^ α⁻¹ by
        field_simp [hXr_pos.ne'], abs_div, abs_of_pos hXr_pos]
      refine (div_le_div_of_nonneg_right (h_potter T_n hT_ge_T₂ (X i) (hX_ge1 i))
        hXr_pos.le).trans ?_
      calc (C * |A T_n| * X i ^ (α⁻¹ + 1 / 8)) / X i ^ α⁻¹
          = C * |A T_n| * X i ^ (1 / 8 : ℝ) := by
            rw [Real.rpow_add hXi_pos]; field_simp [hXr_pos.ne']
        _ ≤ C * ((2 ^ (-ρ) + 1) * |A t_n|) * (Real.exp (5 / 8) * (m : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAT_le hC_pos.le) (hX_rpow_le i)
              (Real.rpow_nonneg hXi_pos.le _) (by positivity)
        _ = C' * (m : ℝ) ^ (1 / 4 : ℝ) * |A t_n| := by dsimp only [C']; ring
    have hu_half := hu_bd.trans h_half
    have hq_pos : 0 < (tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹ := by
      linarith [(abs_le.mp hu_half).1]
    have h_log_pow : Real.log (X i ^ α⁻¹) = α⁻¹ * renyiExpOrderStat m e_sub i := by
      rw [Real.rpow_def_of_pos hXi_pos]
      dsimp only [X]
      simp only [Real.log_exp]; ring
    constructor
    · conv_lhs =>
        rw [harg_eq,
          ← div_mul_cancel₀ (tailQuantile μ (T_n * X i) / tailQuantile μ T_n) hXr_pos.ne',
          Real.log_mul hq_pos.ne' hXr_pos.ne', h_log_pow]
    · have hlog_bd := abs_log_one_add_le_two_mul hu_half
      rw [add_sub_cancel] at hlog_bd; exact hlog_bd.trans (by linarith)
  have hpair_pos : 1 < k n ∧ k n ≤ n := ⟨hk2, hkn⟩
  have hdiff_eq : Real.sqrt (k n : ℝ) * (hillOfOrderStat n (k n)
      (fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) - α⁻¹) -
      hillMain α k n e =
      Real.sqrt (k n : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        Real.log ((tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹)) := by
    rw [hillOfOrderStat, dite_eq_left hpair_pos, hillMain, dite_eq_left hpair_pos]
    change Real.sqrt (k n : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        Real.log (tailQuantile μ (Real.exp (renyiExpOrderStat n e ⟨i.val, _⟩)) /
          tailQuantile μ T_n) - α⁻¹) -
      Real.sqrt ((k n : ℝ) / (m : ℝ)) * ((Real.sqrt (m : ℝ))⁻¹ *
        ∑ j : Fin m, α⁻¹ * (e ⟨j.val, _⟩ - 1)) = _
    have hsum_eq : ∑ i : Fin m,
        Real.log (tailQuantile μ (Real.exp (renyiExpOrderStat n e ⟨i.val, by omega⟩)) /
          tailQuantile μ T_n) =
        (∑ i : Fin m, Real.log ((tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹)) +
          α⁻¹ * ∑ j : Fin m, e_sub j := by
      simp_rw [(hlog_term _).1, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_renyiExpOrderStat m e_sub]
    have hsqrt_id : Real.sqrt ((k n : ℝ) / (m : ℝ)) * ((Real.sqrt (m : ℝ))⁻¹ *
        ∑ j : Fin m, α⁻¹ * (e ⟨j.val, by omega⟩ - 1)) =
        Real.sqrt (k n : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, α⁻¹ * (e ⟨j.val, by omega⟩ - 1)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [(Real.sqrt_pos.mpr hm_real).ne', hm_real.ne']; rw [Real.sq_sqrt hm_real.le]; ring
    have hmain_id : (m : ℝ)⁻¹ * ∑ j : Fin m, α⁻¹ * (e ⟨j.val, by omega⟩ - 1) =
        (m : ℝ)⁻¹ * (α⁻¹ * ∑ j : Fin m, e_sub j) - α⁻¹ := by
      calc (m : ℝ)⁻¹ * ∑ j : Fin m, α⁻¹ * (e ⟨j.val, by omega⟩ - 1)
          = (m : ℝ)⁻¹ * (α⁻¹ * ∑ j : Fin m, e_sub j - (m : ℝ) * α⁻¹) := by
            simp only [e_sub, Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (m : ℝ)⁻¹ * (α⁻¹ * ∑ j : Fin m, e_sub j) - α⁻¹ := by
            rw [mul_sub, inv_mul_cancel_left₀ hm_real.ne']
    rw [hsum_eq, hsqrt_id, hmain_id]; ring
  have hdist_le : dist (Real.sqrt (k n : ℝ) * (hillOfOrderStat n (k n)
      (fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) - α⁻¹))
      (hillMain α k n e) ≤ 2 * C' * (k n : ℝ) ^ (-(1 / 4 : ℝ)) * ((k n : ℝ) * |A t_n|) := by
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hm_real.le)]
    have hsum_le : |∑ i : Fin m,
        Real.log ((tailQuantile μ (T_n * X i) / tailQuantile μ T_n) / X i ^ α⁻¹)| ≤
        (m : ℝ) * (2 * C' * (m : ℝ) ^ (1 / 4 : ℝ) * |A t_n|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        (hlog_term i).2).trans_eq (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
    have hm_le_k : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (k n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hm_real.le (by exact_mod_cast Nat.sub_le (k n) 1) (by norm_num)
    have hk_pos : (0 : ℝ) < k n := by positivity
    have hpow : Real.sqrt (k n : ℝ) * (k n : ℝ) ^ (1 / 4 : ℝ) =
        (k n : ℝ) ^ (-(1 / 4 : ℝ)) * (k n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk_pos,
        show (1 / 2 : ℝ) + 1 / 4 = -(1 / 4 : ℝ) + 1 by norm_num,
        Real.rpow_add hk_pos, Real.rpow_one]
    calc Real.sqrt (k n : ℝ) * ((m : ℝ)⁻¹ * |∑ i : Fin m, _|)
        ≤ Real.sqrt (k n : ℝ) * ((m : ℝ)⁻¹ *
            ((m : ℝ) * (2 * C' * (m : ℝ) ^ (1 / 4 : ℝ) * |A t_n|))) := by gcongr
      _ ≤ Real.sqrt (k n : ℝ) * (2 * C' * (k n : ℝ) ^ (1 / 4 : ℝ) * |A t_n|) := by
          rw [inv_mul_cancel_left₀ hm_real.ne']; gcongr
      _ = 2 * C' * (Real.sqrt (k n : ℝ) * (k n : ℝ) ^ (1 / 4 : ℝ)) * |A t_n| := by ring
      _ = 2 * C' * (k n : ℝ) ^ (-(1 / 4 : ℝ)) * ((k n : ℝ) * |A t_n|) := by rw [hpow]; ring
  exact not_lt_of_ge (he.trans hdist_le) h_rem_lt

/-- **Asymptotic normality of the weight-based Hill estimator (`\eqref{eq:asympnormHP}`)**:
under second-order regular variation (`\eqref{eq:2rv}`) of the tail quantile function `U`,
`k(n) → ∞`, `k(n) / n → 0`, and `k(n) A(n / k(n)) → 0`, the centered and scaled Hill
estimator `√(k n) (hillEstimatorSeq n (k n) w - α⁻¹)` converges in distribution to
`gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))`. -/
theorem tendstoInDistribution_weightHill {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkA : Tendsto (fun n : ℕ ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (w : Fin n → ℝ) ↦ Real.sqrt (k n : ℝ) * (hillEstimatorSeq n (k n) w - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) := by
  let h_exp := isProbabilityMeasure_expMeasure one_pos
  let F : (n : ℕ) → (Fin n → ℝ) → ℝ :=
    fun n y ↦ Real.sqrt (k n : ℝ) * (hillOfOrderStat n (k n) y - α⁻¹)
  have hFm (n : ℕ) : Measurable (F n) :=
    measurable_const.mul ((measurable_hillOfOrderStat n (k n)).sub measurable_const)
  exact tendstoInDistribution_of_ordstat_exp h_exp hpos hcont hFm
    (tendstoInDistribution_of_tendsto_measure_dist_ge
      (tendstoInDistribution_hillMain h_exp k hk_top hkn_zero)
      (fun n ↦ ((hFm n).comp (measurable_tailQuantile_exp_renyi μ n)).aemeasurable)
      fun _ hε ↦ tendsto_prob_weightHill_rem h_exp hrv h2rv hk_top hkn_zero hkA hε)

end HillEstimator

end Papers.arxiv_2410_22703
