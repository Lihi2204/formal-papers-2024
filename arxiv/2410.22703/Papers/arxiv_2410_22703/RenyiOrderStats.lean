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

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2410_22703.Defs

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Moments.Pi

/-!
# Rényi Representation, Order-Statistic Concentration, and Growth Bounds

Formalizes Section 6.2 (`\label{sec:proof}`) and `\eqref{eq:orddist}` of Cirkovic, Wang, and
Cline (`arXiv:2410.22703`), plus intermediate order-statistic convergence (`lem:log`):
`renyiExpOrderStat`, `thm_renyi`, `eq_orddist_law`, `lem_conc_exp*`, repaired `lem_bounds_*`,
`lem_bounds_erratum_counterexample`, `tendsto_prob_decreasingOrderStat_div_tailQuantile_one`,
and `lem_log`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

/-! ### 1. Rényi Representation for Exponential and General Order Statistics -/

section RenyiRepresentation

/-- Rényi harmonic sum `∑_{j=i+1}^n E_j / j` for the `(i + 1)`-st largest order statistic. -/
@[expose] noncomputable def renyiExpOrderStat (n : ℕ) (e : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.Icc i.val (n - 1), (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ)

/-- Function-level unfolding of `renyiExpOrderStat`. -/
theorem renyiExpOrderStat_def (n : ℕ) (e : Fin n → ℝ) : renyiExpOrderStat n e = fun i : Fin n ↦
    ∑ j ∈ Finset.Icc i.val (n - 1), (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ) :=
  rfl

/-- Pointwise evaluation of `renyiExpOrderStat`. -/
@[simp, grind =]
theorem renyiExpOrderStat_apply (n : ℕ) (e : Fin n → ℝ) (i : Fin n) : renyiExpOrderStat n e i =
    ∑ j ∈ Finset.Icc i.val (n - 1), (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ) :=
  rfl

/-- Measurability of `renyiExpOrderStat n`. -/
@[fun_prop]
theorem measurable_renyiExpOrderStat (n : ℕ) : Measurable (renyiExpOrderStat n) :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum _ fun j _ ↦ by
    by_cases hj : j < n <;> [simpa [hj] using (measurable_pi_apply _).div_const _; simp [hj]]

private lemma sum_Icc_dite_eq_sum_fin {n : ℕ} (i : Fin n) (F : ℕ → ℝ → ℝ) (e : Fin n → ℝ) :
    (∑ j ∈ Finset.Icc i.val (n - 1), F j (if hj : j < n then e ⟨j, hj⟩ else 0)) =
      ∑ j : Fin n, if i.val ≤ j.val then F j.val (e j) else 0 := by
  have hlt j (hj : j ∈ Finset.Icc i.val (n - 1)) : j < n :=
    Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (Nat.sub_lt i.pos one_pos)
  rw [← Finset.sum_filter]; exact Finset.sum_nbij' (fun j ↦ if hj : j < n then ⟨j, hj⟩ else i)
    (·.val)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt j hj, ↓reduceDIte]
      exact (Finset.mem_Icc.mp hj).1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, Nat.le_sub_one_of_lt j.isLt⟩)
    (fun j hj ↦ by simp [hlt j hj]) (fun _ _ ↦ by simp) (fun j hj ↦ by simp [hlt j hj])

/-- Total sum identity `∑_{i=1}^n Y_{(i)}(n) = ∑_{j=1}^n E_j` for the Rényi representation. -/
theorem sum_renyiExpOrderStat (n : ℕ) (e : Fin n → ℝ) :
    ∑ i : Fin n, renyiExpOrderStat n e i = ∑ j : Fin n, e j := by
  simp_rw [renyiExpOrderStat_apply, sum_Icc_dite_eq_sum_fin _ (fun j x ↦ x / ((j + 1 : ℕ) : ℝ))]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, show Finset.univ.filter (fun k : Fin n ↦ k.val ≤ j.val) = Finset.Iic j
    from by ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
      Fin.le_def], Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [(by positivity : ((j.val : ℝ) + 1) ≠ 0)]

private lemma renyiExpOrderStat_mem_posChamber_iff (n : ℕ) (e : Fin n → ℝ) :
    (StrictAnti (renyiExpOrderStat n e) ∧ ∀ i : Fin n, 0 < renyiExpOrderStat n e i) ↔
      ∀ j : Fin n, 0 < e j := by
  refine ⟨fun ⟨hanti, hpos⟩ j ↦ ?_, fun he ↦ ⟨fun a b hab ↦ ?_, fun i ↦ Finset.sum_pos
    (fun k hk ↦ by
      have hkn : k < n := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.sub_lt i.pos one_pos)
      simpa [hkn] using div_pos (he ⟨k, hkn⟩) (by positivity))
    ⟨i.val, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt i.isLt⟩⟩⟩⟩
  · have hd : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
    by_cases hj : j.val + 1 < n
    · have hlt := hanti (show j < ⟨j.val + 1, hj⟩ by simp [Fin.lt_def])
      have hdiff : renyiExpOrderStat n e j - renyiExpOrderStat n e ⟨j.val + 1, hj⟩ =
          e j / ((j.val + 1 : ℕ) : ℝ) := by
        simp only [renyiExpOrderStat_apply]; rw [show Finset.Icc j.val (n - 1) = insert j.val
          (Finset.Icc (j.val + 1) (n - 1)) by ext; simp [Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp)]; simp [j.isLt]
      exact (div_pos_iff_of_pos_right hd).mp (by linarith)
    · have hl : j.val = n - 1 := by omega
      exact (div_pos_iff_of_pos_right hd).mp (by
        simpa [renyiExpOrderStat_apply, hl, show n - 1 < n by omega,
          (Fin.ext hl.symm : (⟨n - 1, by omega⟩ : Fin n) = j)] using hpos j)
  · simp only [renyiExpOrderStat_apply]
    rw [show Finset.Icc a.val (n - 1) = Finset.Ico a.val b.val ∪ Finset.Icc b.val (n - 1) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega)]
    have hico : 0 < ∑ k ∈ Finset.Ico a.val b.val, (if hj : k < n then e ⟨k, hj⟩ else 0) /
        ((k + 1 : ℕ) : ℝ) := Finset.sum_pos (fun k hk ↦ by
      have hkn : k < n := lt_trans (Finset.mem_Ico.mp hk).2 b.isLt
      simpa [hkn] using div_pos (he ⟨k, hkn⟩) (by positivity))
      ⟨a.val, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩; linarith

private lemma pi_expMeasure_eq_withDensity (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) =
      (volume : Measure (Fin n → ℝ)).withDensity ({x : Fin n → ℝ | ∀ i : Fin n, 0 < x i}.indicator
        fun x ↦ ENNReal.ofReal (Real.exp (-∑ i : Fin n, x i))) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [show (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) =
      (volume : Measure (Fin n → ℝ)).withDensity fun x ↦ ∏ i : Fin n, exponentialPDF 1 (x i) by
    rw [show (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) = fun _ : Fin n ↦
        (volume : Measure ℝ).withDensity (exponentialPDF 1) from
      funext fun _ ↦ expMeasure_eq_withDensity 1]
    exact @TauCeti.pi_withDensity (Fin n) _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _ (fun _ ↦
      exponentialPDF 1) (fun _ ↦ (measurable_exponentialPDFReal 1).ennreal_ofReal)
      fun _ ↦ by rw [← expMeasure_eq_withDensity 1]; infer_instance]
  refine withDensity_congr_ae ?_
  have hzero : ∀ᵐ x : Fin n → ℝ ∂(volume : Measure (Fin n → ℝ)), ∀ i : Fin n, x i ≠ 0 :=
    volume_pi (α := fun _ : Fin n ↦ ℝ) ▸ ae_all_iff.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure ℝ)) i).ae
        (ae_iff.mpr ((show {a : ℝ | ¬a ≠ 0} = {(0 : ℝ)} by ext; simp) ▸ Real.volume_singleton))
  filter_upwards [hzero] with x hx0; by_cases hx : ∀ i : Fin n, 0 < x i
  · simp only [indicator_of_mem (show x ∈ {x : Fin n → ℝ | ∀ i, 0 < x i} from hx),
      exponentialPDF_of_nonneg (hx _).le, one_mul, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  · rw [indicator_of_notMem (show x ∉ {x : Fin n → ℝ | ∀ i, 0 < x i} from hx)]
    push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (exponentialPDF_of_neg (lt_of_le_of_ne hi₀ (hx0 i₀)))

/-- **Theorem 4 (`\label{thm:renyi}`)**: decreasing order statistics `(Y_{(1)}(n), …, Y_{(n)}(n))`
of `n` i.i.d. unit-rate exponential variables equal in law `(∑_{j=1}^n E_j/j, …, E_n/n)`. -/
theorem thm_renyi (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).map (decreasingOrderStat n) =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).map (renyiExpOrderStat n) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  let revFn : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ x i.rev
  have hrev_eq : revFn = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm) := by
    ext; simp [revFn, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hrev_mp : MeasurePreserving revFn P_exp P_exp :=
    hrev_eq ▸ measurePreserving_piCongrLeft (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) _
  have hpre : revFn ⁻¹' {y : Fin n → ℝ | StrictAnti y} = {x : Fin n → ℝ | StrictMono x} := by
    ext x; exact ⟨fun h _ _ hab ↦ by simpa [revFn] using h (Fin.rev_lt_rev.mpr hab),
      fun h _ _ hab ↦ h (Fin.rev_lt_rev.mpr hab)⟩
  have hanti_meas : MeasurableSet {y : Fin n → ℝ | StrictAnti y} :=
    (show revFn ⁻¹' {x : Fin n → ℝ | StrictMono x} = {y : Fin n → ℝ | StrictAnti y} from by
      ext y; exact ⟨fun h _ _ hab ↦ by simpa [revFn] using h (Fin.rev_lt_rev.mpr hab),
        fun h _ _ hab ↦ h (Fin.rev_lt_rev.mpr hab)⟩) ▸
      TauCeti.measurableSet_setOf_strictMono.preimage (by fun_prop)
  let g : (Fin n → ℝ) → ℝ≥0∞ := ({y : Fin n → ℝ | StrictAnti y} ∩
    {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i}).indicator
      fun y ↦ ENNReal.ofReal (Real.exp (-∑ i : Fin n, y i))
  have hg_m : Measurable g := (Real.measurable_exp.comp (Finset.measurable_sum Finset.univ
      fun i _ ↦ measurable_pi_apply i).neg).ennreal_ofReal.indicator (hanti_meas.inter
    ((show {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} = univ.pi fun _ ↦ Ioi 0 by ext; simp) ▸
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi))
  have hleft : P_exp.map (decreasingOrderStat n) =
      (n.factorial : ℝ≥0∞) • (volume : Measure (Fin n → ℝ)).withDensity g := by
    rw [show decreasingOrderStat n = revFn ∘ fun x i ↦ TauCeti.orderStatistic i x from rfl,
      ← Measure.map_map (by fun_prop)
        (measurable_pi_iff.mpr fun _ ↦ TauCeti.measurable_orderStatistic _),
      map_orderStatistics_pi, ← hpre, Measure.map_smul n.factorial (by fun_prop),
      (hrev_mp.restrict_preimage_emb (hrev_eq ▸ MeasurableEquiv.measurableEmbedding _)
        {y | StrictAnti y}).map_eq]
    dsimp only [P_exp]; rw [pi_expMeasure_eq_withDensity n, restrict_withDensity hanti_meas,
      ← withDensity_indicator hanti_meas, Set.indicator_indicator, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i.val ≤ j.val then 1 / ((j.val + 1 : ℕ) : ℝ) else 0
  have hlin : Matrix.toLin' A = renyiExpOrderStat n := by
    ext e i; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      renyiExpOrderStat_apply, sum_Icc_dite_eq_sum_fin i (fun j x ↦ x / ((j + 1 : ℕ) : ℝ)) e]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hdet : A.det = ((n.factorial : ℝ))⁻¹ := by
    rw [Matrix.det_of_isUpperTriangular (fun _ _ hij ↦ by
      simp only [A, Matrix.of_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le_of_gt hij))]
    simp only [A, Matrix.of_apply, le_refl, ↓reduceIte, one_div, Finset.prod_inv_distrib]
    congr 1; norm_cast
    rw [Fin.prod_univ_eq_prod_range (· + 1) n, Finset.prod_range_add_one_eq_factorial]
  have hcomp_g : g ∘ renyiExpOrderStat n = {e : Fin n → ℝ | ∀ j : Fin n, 0 < e j}.indicator
      fun e ↦ ENNReal.ofReal (Real.exp (-∑ j : Fin n, e j)) := funext fun e ↦ by
    simp only [Function.comp_apply, g, indicator_apply, mem_inter_iff, mem_ofPred_eq,
      renyiExpOrderStat_mem_posChamber_iff, sum_renyiExpOrderStat]
  rw [hleft, pi_expMeasure_eq_withDensity n, ← hcomp_g,
    MeasureTheory.Measure.map_withDensity_comp (measurable_renyiExpOrderStat n) hg_m,
    show (volume : Measure (Fin n → ℝ)).map (renyiExpOrderStat n) =
      (n.factorial : ℝ≥0∞) • (volume : Measure (Fin n → ℝ)) from by
      rw [← hlin, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; positivity), hdet,
        inv_inv, abs_of_pos (by positivity), ENNReal.ofReal_natCast], ← withDensity_smul_measure]

private lemma tailQuantile_exp_monotone {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) : Monotone (fun u : ℝ ↦ tailQuantile μ (Real.exp u)) := by
  intro u v huv; have hle0 (t : ℝ) (ht : t ≤ 0) : 1 - 1 / Real.exp t ≤ 0 := by
    have := one_le_one_div (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht); linarith
  by_cases hu : u ≤ 0
  · simp only [tailQuantile_apply]; rw [μ.quantile_of_nonpos (hle0 u hu)]
    by_cases hv : v ≤ 0
    · rw [μ.quantile_of_nonpos (hle0 v hv)]
    · have hv0 : 0 < 1 - 1 / Real.exp v := sub_pos.mpr ((div_lt_one (Real.exp_pos v)).mpr
        (Real.one_lt_exp_iff.mpr (lt_of_not_ge hv)))
      exact ((μ.lt_quantile_iff hv0 (sub_lt_self 1 (one_div_pos.mpr (Real.exp_pos v)))).mpr
        (by simpa [cdf_eq_real, measureReal_def, hpos] using hv0)).le
  · exact tailQuantile_monotoneOn μ (Real.one_lt_exp_iff.mpr (lt_of_not_ge hu))
      (Real.one_lt_exp_iff.mpr ((lt_of_not_ge hu).trans_le huv)) (Real.exp_le_exp.mpr huv)

/-- **Equation (`\eqref{eq:orddist}`)**: for a probability measure `μ` supported on `(0, ∞)` with
continuous CDF, `(W_{(1)}(n), …, W_{(n)}(n))` has the law of `U(exp(renyiExpOrderStat n E))`. -/
theorem eq_orddist_law {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).map (decreasingOrderStat n) =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).map
        (fun e i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let _ : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  let P_μ := Measure.pi fun _ : Fin n ↦ μ
  let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  let T : ℝ → ℝ := fun x ↦ -Real.log (1 - cdf μ x)
  let Q : ℝ → ℝ := fun u ↦ tailQuantile μ (Real.exp u)
  have hT_m : Measurable T :=
    (Real.measurable_log.comp (measurable_const.sub (monotone_cdf μ).measurable)).neg
  have hQ_m : Measurable Q := (Measure.measurable_quantile μ).comp
    (measurable_const.sub (measurable_const.div Real.measurable_exp))
  have hae_lt1 : ∀ᵐ x ∂μ, cdf μ x < 1 := ae_iff.mpr (measure_mono_null (fun x hx ↦
    Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (le_antisymm (cdf_le_one μ x) (not_lt.mp hx))))
    (by rw [← Measure.map_apply (monotone_cdf μ).measurable (measurableSet_singleton 1),
      Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_apply (measurableSet_singleton 1)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton 1)))
  have hae_inv : ∀ᵐ x ∂μ, Q (T x) = x := by
    filter_upwards [hae_lt1, Measure.quantile_cdf_ae μ] with x hx1 hqx
    simpa [Q, T, Real.exp_neg, Real.exp_log (sub_pos.mpr hx1)] using hqx
  have hae_pi_inv : (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Q (T (w i))) =ᵐ[P_μ] id :=
    (ae_all_iff.mpr fun i ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ μ)
      (i := i)).eventually hae_inv).mono fun _ hw ↦ funext hw
  have hcomm : (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ Q (decreasingOrderStat n y i)) ∘
      (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ T (w i)) =
      decreasingOrderStat n ∘ (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Q (T (w i))) := funext fun w ↦
    funext fun i ↦ (TauCeti.orderStatistic_comp_of_monotone Q (tailQuantile_exp_monotone hpos)
      i.rev (fun j ↦ T (w j))).symm
  have hpi_T : P_μ.map (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ T (w i)) = P_exp := by
    rw [Measure.pi_map_pi fun _ ↦ hT_m.aemeasurable]
    congr 1; funext _; exact map_neg_log_one_sub_cdf_eq_expMeasure hcont
  have hdm : Measurable (decreasingOrderStat n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decreasingOrderStat n i
  have hQm : Measurable (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ Q (y i)) :=
    measurable_pi_iff.mpr fun i ↦ hQ_m.comp (measurable_pi_apply i)
  calc P_μ.map (decreasingOrderStat n)
      = P_μ.map (decreasingOrderStat n ∘ fun w i ↦ Q (T (w i))) :=
        Measure.map_congr (hae_pi_inv.mono fun w hw ↦ by simp [hw])
    _ = ((P_μ.map (fun w i ↦ T (w i))).map (decreasingOrderStat n)).map (fun y i ↦ Q (y i)) := by
        rw [← hcomm]; symm
        exact (Measure.map_map hQm hdm).trans (Measure.map_map (hQm.comp hdm) (by fun_prop))
    _ = P_exp.map (fun e i ↦ Q (renyiExpOrderStat n e i)) := by
        rw [hpi_T, thm_renyi n, Measure.map_map hQm (measurable_renyiExpOrderStat n)]; rfl

end RenyiRepresentation

/-! ### 2. Concentration Inequality for Rényi Exponential Sums (`lem:conc_exp`) -/

section ExponentialConcentration

private lemma exp_mul_sub_one_eq (a x : ℝ) :
    Real.exp (a * (x - 1)) = Real.exp (-a) * Real.exp (a * x) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma integrable_exp_mul_sub_one_pi (h_exp : IsProbabilityMeasure (expMeasure 1))
    {n : ℕ} (s : ℝ) (c : Fin n → ℝ) (hs : ∀ j, s * c j < 1) (j : Fin n) :
    Integrable (fun e : Fin n → ℝ ↦ Real.exp (s * (c j * (e j - 1))))
      (Measure.pi fun _ ↦ expMeasure 1) := by
  let _ := h_exp; have h1 : Integrable (fun x ↦ Real.exp ((s * c j) * (x - 1))) (expMeasure 1) :=
    by simp_rw [exp_mul_sub_one_eq]; exact ((integrable_exp_mul_expMeasure_iff one_pos).mpr
      (hs j)).const_mul _
  exact ((measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j).integrable_comp_of_integrable
    h1).congr (Eventually.of_forall fun e ↦ by dsimp [Function.eval]; rw [mul_assoc])

private lemma integral_exp_mul_sub_one_expMeasure_le_of_le_half {t : ℝ} (ht1 : t ≤ 1 / 2) :
    ∫ x, Real.exp (t * (x - 1)) ∂(ProbabilityTheory.expMeasure 1) ≤ Real.exp (2 * t ^ 2) := by
  have hmgf := mgf_id_expMeasure one_pos (by linarith : t < 1)
  simp only [mgf, id_eq] at hmgf; simp_rw [exp_mul_sub_one_eq t]; rw [integral_const_mul, hmgf]
  have h1t : 0 < 1 - t := by linarith
  have hdiv : 1 / (1 - t) ≤ Real.exp (t + 2 * t ^ 2) := (div_le_iff₀ h1t).mpr <|
    ((by nlinarith [sq_nonneg t] : 1 ≤ (1 - t) * (1 + (t + 2 * t ^ 2))).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t + 2 * t ^ 2)])
        h1t.le)).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

/-- Centered unit-exponential MGF bound (`\label{lem:conc_exp}`):
`𝔼[exp(t(X - 1))] ≤ exp(2 t^2)` for `t ∈ (0, 1/2]`. -/
theorem integral_exp_mul_sub_one_expMeasure_le {t : ℝ} (_ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ∫ x, Real.exp (t * (x - 1)) ∂(ProbabilityTheory.expMeasure 1) ≤ Real.exp (2 * t ^ 2) :=
  integral_exp_mul_sub_one_expMeasure_le_of_le_half ht1

private lemma prob_abs_renyiCenteredSum_ge_le (n : ℕ) (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | ε ≤ |∑ j ∈ Finset.Icc i.val (n - 1),
          ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|} ≤
      2 * Real.exp (-(min (ε / (4 * ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2))
        (((i.val + 1 : ℕ) : ℝ) / 2)) * ε / 2) := by
  let h_exp := isProbabilityMeasure_expMeasure one_pos; let _ := h_exp
  let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  let _ := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
  let V : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2
  have hV_pos : 0 < V := Finset.sum_pos (fun _ _ ↦ by positivity)
    ⟨i.val, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt i.isLt⟩⟩
  let s : ℝ := min (ε / (4 * V)) (((i.val + 1 : ℕ) : ℝ) / 2)
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  let D (e : Fin n → ℝ) : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1),
    ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)
  have h_one (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      P_exp.real {e | ε ≤ sgn * D e} ≤ Real.exp (-s * ε / 2) := by
    let c : Fin n → ℝ := fun j ↦ if i.val ≤ j.val then sgn / ((j.val + 1 : ℕ) : ℝ) else 0
    have hsc (j : Fin n) : s * c j ≤ 1 / 2 := by
      dsimp only [c]; split_ifs with hj
      · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have hij : ((i.val + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hj
        rcases hsgn with rfl | rfl <;>
          nlinarith [min_le_right (ε / (4 * V)) (((i.val + 1 : ℕ) : ℝ) / 2)]
      · norm_num
    let f : Fin n → ℝ → ℝ := fun j x ↦ c j * (x - 1)
    have hsum_eq (e : Fin n → ℝ) : sgn * D e = ∑ j : Fin n, f j (e j) := by
      dsimp only [D]; rw [sum_Icc_dite_eq_sum_fin i (fun j x ↦ (x - 1) / ((j + 1 : ℕ) : ℝ)) e,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f, c]; split_ifs <;> ring
    have hind : iIndepFun (fun j e ↦ f j (e j)) P_exp :=
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp f (by fun_prop)
    have hint_sum : Integrable (fun e ↦ Real.exp (s * ∑ j : Fin n, f j (e j))) P_exp := by
      simpa only [Finset.sum_apply] using hind.integrable_exp_mul_sum (fun j ↦ by fun_prop)
        (fun j _ ↦ integrable_exp_mul_sub_one_pi h_exp s c (fun k ↦ by linarith [hsc k]) j)
    have hcher : P_exp.real {e | ε ≤ ∑ j : Fin n, f j (e j)} ≤
        Real.exp (-s * ε) * mgf (fun e ↦ ∑ j : Fin n, f j (e j)) P_exp s :=
      measure_ge_le_exp_mul_mgf ε hs_pos.le hint_sum
    dsimp only [P_exp] at hcher; rw [TauCeti.mgf_sum_pi f s] at hcher
    rw [show {e : Fin n → ℝ | ε ≤ sgn * D e} = {e : Fin n → ℝ | ε ≤ ∑ j : Fin n, f j (e j)} from
      Set.ext fun e ↦ by simp only [mem_ofPred_eq, hsum_eq]]
    have hprod_le : ∏ j : Fin n, mgf (f j) (expMeasure 1) s ≤ Real.exp (2 * s ^ 2 * V) := by
      refine (Finset.prod_le_prod₀ (g := fun j ↦ Real.exp (2 * (s * c j) ^ 2))
        (fun _ _ ↦ mgf_nonneg) fun j _ ↦ ?_).trans_eq ?_
      · rw [mgf, show (fun x : ℝ ↦ Real.exp (s * f j x)) =
          fun x ↦ Real.exp ((s * c j) * (x - 1)) from
            funext fun x ↦ by dsimp only [f]; rw [mul_assoc]]
        exact integral_exp_mul_sub_one_expMeasure_le_of_le_half (hsc j)
      · rw [← Real.exp_sum]; congr 1
        have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        rw [show (∑ j : Fin n, 2 * (s * c j) ^ 2) = 2 * s ^ 2 * ∑ j : Fin n, c j ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; congr 1
        dsimp only [V]; rw [sum_Icc_dite_eq_sum_fin i (fun j _ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) 0]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; split_ifs <;> simp [hsgn2, div_pow]
    refine hcher.trans ((mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
      have h4Vs : s * (4 * V) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _); nlinarith)
  have hsub : {e | ε ≤ |D e|} ⊆ {e | ε ≤ 1 * D e} ∪ {e | ε ≤ (-1) * D e} := fun e he ↦ by
    simp only [mem_ofPred_eq, mem_union, one_mul, neg_one_mul] at he ⊢
    rcases le_abs'.mp he with h | h <;> [exact Or.inr (by linarith); exact Or.inl h]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by linarith [h_one 1 (Or.inl rfl), h_one (-1) (Or.inr rfl)]))

/-- **Lemma 2 (`\label{lem:conc_exp}`, sub-threshold Gaussian regime)**. -/
theorem lem_conc_exp_le (n : ℕ) (i : Fin n) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 2 * ((i.val + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | ε ≤ |∑ j ∈ Finset.Icc i.val (n - 1),
          ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 /
        (8 * ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
  let V : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2
  have hV : 0 < V := Finset.sum_pos (fun _ _ ↦ by positivity)
    ⟨i.val, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt i.isLt⟩⟩
  have hbd := prob_abs_renyiCenteredSum_ge_le n i hε0
  rw [min_eq_left ((div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith))] at hbd
  refine hbd.trans_eq ?_; congr 2; change -(ε / (4 * V)) * ε / 2 = -ε ^ 2 / (8 * V)
  field_simp [hV.ne']; ring

/-- **Lemma 2 (`\label{lem:conc_exp}`, super-threshold exponential regime)**. -/
theorem lem_conc_exp_gt (n : ℕ) (i : Fin n) {ε : ℝ}
    (hε : 2 * ((i.val + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 < ε) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | ε ≤ |∑ j ∈ Finset.Icc i.val (n - 1),
          ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|} ≤
      2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) * ε) := by
  have hV : 0 < ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.sum_pos (fun _ _ ↦ by positivity)
      ⟨i.val, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt i.isLt⟩⟩
  have hbd := prob_abs_renyiCenteredSum_ge_le n i (lt_trans (by positivity) hε)
  rw [min_eq_right ((div_le_div_iff₀ two_pos (by positivity)).mpr (by linarith))] at hbd
  exact hbd.trans_eq (by congr 2; ring)

/-- **Lemma 2 (`\label{lem:conc_exp}`)**: piecewise two-sided concentration bound for Rényi sums. -/
theorem lem_conc_exp (n : ℕ) (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | ε ≤ |∑ j ∈ Finset.Icc i.val (n - 1),
          ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|} ≤
      if ε ≤ 2 * ((i.val + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 then
        2 * Real.exp (-ε ^ 2 /
          (8 * ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2))
      else 2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) * ε) := by
  split_ifs with hle <;>
    [exact lem_conc_exp_le n i hε hle; exact lem_conc_exp_gt n i (lt_of_not_ge hle)]

private lemma sum_Icc_inv_sq_eq_sum_Ioc {a b : ℕ} (hb : 0 < b) :
    (∑ j ∈ Finset.Icc a (b - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2) =
      ∑ m ∈ Finset.Ioc a b, 1 / (m : ℝ) ^ 2 :=
  Finset.sum_nbij' (· + 1) (· - 1)
    (fun _ hj ↦ Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
      by have := (Finset.mem_Icc.mp hj).2; omega⟩)
    (fun _ hm ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega,
      by have := (Finset.mem_Ioc.mp hm).2; omega⟩)
    (fun _ _ ↦ rfl) (fun _ hm ↦ by have := (Finset.mem_Ioc.mp hm).1; omega) (fun _ _ ↦ rfl)

/-- Uniform threshold bound `2 (i + 1) ∑_{j=i}^{n-1} (j + 1)^{-2} ≤ π^2 / 3`. -/
theorem two_mul_idx_mul_sum_inv_sq_le_pi_sq_div_three (n : ℕ) (i : Fin n) :
    2 * ((i.val + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 3 := by
  by_cases hi0 : i.val = 0
  · rw [hi0, zero_add, Nat.cast_one, mul_one, sum_Icc_inv_sq_eq_sum_Ioc i.pos]
    have hsub : ∑ m ∈ Finset.Ioc 0 n, (1 : ℝ) / m ^ 2 ≤
        ∑ m ∈ Finset.range (n + 1), (1 : ℝ) / m ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2)) (fun _ _ _ ↦ by positivity)
    linarith [hsub.trans (sum_le_hasSum (Finset.range (n + 1))
      (fun _ _ ↦ by positivity) hasSum_zeta_two)]
  · have hioc : ∑ j ∈ Finset.Icc (i.val + 1) (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((i.val + 1 : ℕ) : ℝ) := by
      rw [sum_Icc_inv_sq_eq_sum_Ioc i.pos]; simp_rw [one_div]
      by_cases hin : i.val + 1 ≤ n
      · refine (sum_Ioc_inv_sq_le_sub (Nat.succ_ne_zero _) hin).trans ?_
        rw [Nat.succ_eq_add_one]; exact sub_le_self _ (by positivity)
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hsum_le : ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((i.val + 1 : ℕ) : ℝ) ^ 2 + 1 / ((i.val + 1 : ℕ) : ℝ) := by
      rw [show Finset.Icc i.val (n - 1) = insert i.val (Finset.Icc (i.val + 1) (n - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      linarith
    have hidx_ge2 : (2 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := Nat.one_le_iff_ne_zero.mpr hi0; omega : 2 ≤ i.val + 1)
    have hmul_le : 2 * ((i.val + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 3 :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (by
        rw [show 2 * ((i.val + 1 : ℕ) : ℝ) * (1 / ((i.val + 1 : ℕ) : ℝ) ^ 2 +
            1 / ((i.val + 1 : ℕ) : ℝ)) = 2 + 2 / ((i.val + 1 : ℕ) : ℝ) from by field_simp; ring]
        linarith [div_le_div_of_nonneg_left zero_le_two zero_lt_two hidx_ge2])
    nlinarith [Real.pi_gt_three]

/-- Whenever `π^2 / 3 < ε`, every rank `i : Fin n` lies in the exponential regime of Lemma 2. -/
theorem lem_conc_exp_of_pi_sq_div_three_lt (n : ℕ) (i : Fin n) {ε : ℝ}
    (hε : Real.pi ^ 2 / 3 < ε) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | ε ≤ |∑ j ∈ Finset.Icc i.val (n - 1),
          ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|} ≤
      2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) * ε) :=
  lem_conc_exp_gt n i ((two_mul_idx_mul_sum_inv_sq_le_pi_sq_div_three n i).trans_lt hε)

end ExponentialConcentration

/-! ### 3. Repaired Order-Statistic Tail Bounds (`lem:bounds`) and Erratum Counterexample -/

section OrderStatTailBounds

private lemma measurable_tailQuantile_exp_renyi (μ : Measure ℝ) (n : ℕ) :
    Measurable (fun e : Fin n → ℝ ↦ fun j : Fin n ↦
      tailQuantile μ (Real.exp (renyiExpOrderStat n e j))) :=
  measurable_pi_iff.mpr fun j ↦ ((Measure.measurable_quantile μ).comp
    (measurable_const.sub (measurable_const.div Real.measurable_exp))).comp
    ((measurable_pi_apply j).comp (measurable_renyiExpOrderStat n))

private lemma prob_decreasingOrderStat_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (n : ℕ) (i : Fin n) (ε : ℝ)
    (upper : Bool) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {w | if upper then
            tailQuantile μ
              (Real.exp ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) + ε)) <
              decreasingOrderStat n w i
          else
            decreasingOrderStat n w i < tailQuantile μ
              (Real.exp ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - ε))} ≤
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | ε ≤ |∑ j ∈ Finset.Icc i.val (n - 1),
          ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)|} := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  let _ := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
  let S : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)
  let A : Set (Fin n → ℝ) := {y | if upper then tailQuantile μ (Real.exp (S + ε)) < y i
    else y i < tailQuantile μ (Real.exp (S - ε))}
  have hA : MeasurableSet A := by
    cases upper <;> [exact measurableSet_lt (measurable_pi_apply i) measurable_const;
      exact measurableSet_lt measurable_const (measurable_pi_apply i)]
  change (Measure.pi fun _ : Fin n ↦ μ).real (decreasingOrderStat n ⁻¹' A) ≤ _
  rw [← map_measureReal_apply (measurable_pi_iff.mpr fun j ↦ measurable_decreasingOrderStat n j) hA,
    eq_orddist_law hpos hcont n, map_measureReal_apply (measurable_tailQuantile_exp_renyi μ n) hA]
  refine measureReal_mono (h₂ := measure_ne_top P_exp _) fun e he ↦ ?_
  simp only [A, mem_preimage, mem_ofPred_eq] at he ⊢
  have hsub_eq : renyiExpOrderStat n e i - S = ∑ j ∈ Finset.Icc i.val (n - 1),
      ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ) := by
    simp only [renyiExpOrderStat_apply, S, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at he
  · have : renyiExpOrderStat n e i < S - ε := by
      by_contra! hle; exact not_lt_of_ge (tailQuantile_exp_monotone hpos hle) he
    rw [← hsub_eq]; exact (le_neg.mpr (by linarith)).trans (neg_le_abs _)
  · have : S + ε < renyiExpOrderStat n e i := by
      by_contra! hle; exact not_lt_of_ge (tailQuantile_exp_monotone hpos hle) he
    rw [← hsub_eq]; exact (by linarith : ε ≤ _).trans (le_abs_self _)

/-- **Repaired Lemma 3 (`\label{lem:bounds}`, upper tail, exponential regime)**. -/
theorem lem_bounds_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (n : ℕ) (i : Fin n) {ε : ℝ}
    (hε : 2 * ((i.val + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 < ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {w | tailQuantile μ
          (Real.exp ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) + ε)) <
          decreasingOrderStat n w i} ≤ 2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) * ε) := by
  simpa using
    (prob_decreasingOrderStat_tail_le hpos hcont n i ε true).trans (lem_conc_exp_gt n i hε)

/-- **Repaired Lemma 3 (`\label{lem:bounds}`, lower tail, exponential regime)**. -/
theorem lem_bounds_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (n : ℕ) (i : Fin n) {ε : ℝ}
    (hε : 2 * ((i.val + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 < ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {w | decreasingOrderStat n w i < tailQuantile μ
          (Real.exp ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - ε))} ≤
      2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) * ε) := by
  simpa using
    (prob_decreasingOrderStat_tail_le hpos hcont n i ε false).trans (lem_conc_exp_gt n i hε)

/-- **Sub-threshold counterpart of Lemma 3 (`\label{lem:bounds}`, upper tail)**. -/
theorem lem_bounds_upper_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (n : ℕ) (i : Fin n) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 2 * ((i.val + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {w | tailQuantile μ
          (Real.exp ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) + ε)) <
          decreasingOrderStat n w i} ≤
      2 * Real.exp (-ε ^ 2 /
        (8 * ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
  simpa using
    (prob_decreasingOrderStat_tail_le hpos hcont n i ε true).trans (lem_conc_exp_le n i hε0 hε)

/-- **Sub-threshold counterpart of Lemma 3 (`\label{lem:bounds}`, lower tail)**. -/
theorem lem_bounds_lower_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (n : ℕ) (i : Fin n) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 2 * ((i.val + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {w | decreasingOrderStat n w i < tailQuantile μ
          (Real.exp ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - ε))} ≤
      2 * Real.exp (-ε ^ 2 /
        (8 * ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
  simpa using
    (prob_decreasingOrderStat_tail_le hpos hcont n i ε false).trans (lem_conc_exp_le n i hε0 hε)

/-- **Erratum counterexample for Lemma 3 (`\label{lem:bounds}`)**:
on `μ = paretoMeasure 1 (10 ^ 10)`, `n = 200000`, `i = 99999`, `ε = 1 / 1000`, the paper's
threshold `(2 i / α) ∑_{j=i}^n j^{-2} < ε` holds, yet `ℙ(W_{(i)}(n) > ...) ≤ 2 exp(-(i/4)ε)` fails.
-/
theorem lem_bounds_erratum_counterexample :
    let μ : Measure ℝ := ProbabilityTheory.paretoMeasure 1 (10 ^ 10 : ℝ)
    let n : ℕ := 200000
    let i : Fin n := ⟨99999, by omega⟩
    let ε : ℝ := 1 / 1000
    IsProbabilityMeasure μ ∧ μ (Set.Iic 0) = 0 ∧ Continuous (cdf μ) ∧
    HasRegularlyVaryingTailQuantile μ (10 ^ 10 : ℝ) ∧
    (2 * ((i.val + 1 : ℕ) : ℝ) / (10 ^ 10 : ℝ)) *
      ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 < ε ∧
    2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) * ε) <
      (Measure.pi fun _ : Fin n ↦ μ).real
        {w | tailQuantile μ
          (Real.exp ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) + ε)) <
          decreasingOrderStat n w i} := by
  intro μ n i ε; have hα : (0 : ℝ) < (10 ^ 10 : ℝ) := by positivity
  let _ := isProbabilityMeasure_paretoMeasure one_pos hα
  let _ := isProbabilityMeasure_expMeasure one_pos
  let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  let _ := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
  have hpos : μ (Set.Iic 0) = 0 := measure_mono_null (fun _ hx ↦ not_le.mpr
    (by linarith [mem_Iic.mp hx])) (ae_iff.mp (ae_paretoMeasure_mem_Ici 1 (10 ^ 10 : ℝ)))
  have hcont : Continuous (cdf μ) := by
    rw [show cdf μ = fun x : ℝ ↦ if x < 1 then 0 else 1 - (1 / x) ^ (10 ^ 10 : ℝ) from
      funext (cdf_paretoMeasure_eq one_pos hα)]
    refine continuous_if (fun x hx ↦ by
      rw [show {x : ℝ | x < 1} = Iio 1 from rfl, frontier_Iio, mem_singleton_iff] at hx
      subst hx; norm_num) continuousOn_const (by
      rw [show closure {x : ℝ | ¬x < 1} = Ici (1 : ℝ) by
        rw [show {x : ℝ | ¬x < 1} = Ici 1 from ext fun _ ↦ by simp, closure_Ici]]
      exact continuousOn_const.sub ((continuousOn_const.div continuousOn_id fun x hx ↦
        (zero_lt_one.trans_le (mem_Ici.mp hx)).ne').rpow_const fun _ _ ↦ Or.inr hα.le))
  have hq (t : ℝ) (ht : 1 < t) : tailQuantile μ t = t ^ ((10 ^ 10 : ℝ)⁻¹) := by
    have ht0 := zero_lt_one.trans ht
    rw [tailQuantile_apply, quantile_paretoMeasure one_pos hα
      ⟨sub_pos.mpr ((div_lt_one ht0).mpr ht), sub_lt_self 1 (one_div_pos.mpr ht0)⟩]
    simp only [sub_sub_cancel, one_mul, one_div, Real.inv_rpow ht0.le,
      ← Real.rpow_neg ht0.le]
    congr 1; field_simp
  have hrv : HasRegularlyVaryingTailQuantile μ (10 ^ 10 : ℝ) := ⟨hα, ⟨(eventually_gt_atTop 1).mono
    fun t ht ↦ hq t ht ▸ Real.rpow_pos_of_pos (zero_lt_one.trans ht) _, fun c hc ↦
    tendsto_const_nhds.congr' ((eventually_gt_atTop (max 1 (1 / c))).mono fun t ht ↦ by
      have ht1 : 1 < t := (le_max_left _ _).trans_lt ht; dsimp only
      rw [hq (c * t) ((div_lt_iff₀' hc).mp ((le_max_right _ _).trans_lt ht)), hq t ht1,
        Real.mul_rpow hc.le (zero_lt_one.trans ht1).le]
      field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans ht1) ((10 ^ 10 : ℝ)⁻¹)).ne'])⟩⟩
  let V : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2
  have hV_re : V = ∑ m ∈ Finset.Ioc (99999 : ℕ) 200000, 1 / (m : ℝ) ^ 2 :=
    sum_Icc_inv_sq_eq_sum_Ioc (show (0 : ℕ) < 200000 by norm_num)
  have hV_lower : 49 / 10000000 ≤ V := by
    have htel : ∑ m ∈ Finset.Ioc (99999 : ℕ) 200000, ((1 : ℝ) / m - 1 / ((m + 1 : ℕ) : ℝ)) ≤ V := by
      rw [hV_re]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hm).1; omega)
      rw [show (1 : ℝ) / m - 1 / ((m + 1 : ℕ) : ℝ) = ((m : ℝ) * (m + 1))⁻¹ by
        push_cast; field_simp [hm0.ne']; ring, one_div]
      exact inv_anti₀ (sq_pos_of_pos hm0) (by nlinarith)
    rw [show Finset.Ioc (99999 : ℕ) 200000 = Finset.Ico 100000 200001 by ext; simp; omega,
      Finset.sum_Ico_eq_sum_range] at htel
    simp_rw [Nat.add_assoc, Finset.sum_range_sub' (fun k ↦ (1 : ℝ) / ((100000 + k : ℕ) : ℝ))
      100001] at htel
    exact le_trans (by norm_num) htel
  have hV_upper : V ≤ 51 / 10000000 := by
    rw [hV_re]; simp_rw [one_div]; exact (sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 99999)
      (n := 200000) (by norm_num) (by norm_num)).trans (by norm_num)
  have hthresh : (2 * ((i.val + 1 : ℕ) : ℝ) / (10 ^ 10 : ℝ)) * V < ε := by
    rw [show ((i.val + 1 : ℕ) : ℝ) = 100000 by norm_num [i],
      show (10 ^ 10 : ℝ) = 10000000000 by norm_num]
    exact (mul_le_mul_of_nonneg_left hV_upper (by norm_num)).trans_lt (by norm_num [ε])
  let S_mean : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)
  let c : Fin n → ℝ := fun j ↦ if i.val ≤ j.val then 1 / ((j.val + 1 : ℕ) : ℝ) else 0
  let S_diff : (Fin n → ℝ) → ℝ := fun e ↦ ∑ j : Fin n, c j * (e j - 1)
  have hc_sum_sq : ∑ j : Fin n, c j ^ 2 = V := by
    dsimp only [V]; rw [sum_Icc_dite_eq_sum_fin i (fun j _ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; split_ifs <;> simp
  have hsum_c (r t : ℝ) : r * t ^ 2 * V = ∑ j : Fin n, r * (t * c j) ^ 2 := by
    rw [← hc_sum_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_diff_eq (e : Fin n → ℝ) : renyiExpOrderStat n e i - S_mean = S_diff e := by
    simp only [renyiExpOrderStat_apply, S_mean, ← Finset.sum_sub_distrib]
    rw [sum_Icc_dite_eq_sum_fin i (fun j x ↦ x / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) e]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; split_ifs <;> ring
  have hmgf_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 2000) :
      Real.exp (9 / 20 * t ^ 2 * V) ≤ mgf S_diff P_exp t ∧
      mgf S_diff P_exp t ≤ Real.exp (3 / 5 * t ^ 2 * V) ∧ ∀ j : Fin n, t * c j < 1 := by
    have hbd (j : Fin n) : 0 ≤ t * c j ∧ t * c j ≤ 1 / 50 := by
      dsimp only [c]; split_ifs with hj
      · have hge : (100000 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
          dsimp [i] at hj; exact_mod_cast (by omega : 100000 ≤ j.val + 1)
        exact ⟨mul_nonneg ht0 (by positivity),
          by rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith⟩
      · exact ⟨by simp, by norm_num⟩
    have hmgf_eq : mgf S_diff P_exp t = ∏ j : Fin n, Real.exp (-(t * c j)) / (1 - t * c j) := by
      change mgf (fun e : Fin n → ℝ ↦ ∑ j : Fin n, c j * (e j - 1)) P_exp t = _
      rw [TauCeti.mgf_sum_pi (fun j x ↦ c j * (x - 1)) t]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h1 := mgf_id_expMeasure one_pos (by linarith [(hbd j).2] : t * c j < 1)
      simp only [mgf, id_eq] at h1 ⊢; simp_rw [← mul_assoc, exp_mul_sub_one_eq (t * c j)]
      rw [integral_const_mul, h1, one_div, ← div_eq_mul_inv]
    refine ⟨?_, ?_, fun j ↦ by linarith [(hbd j).2]⟩
    · rw [hmgf_eq, hsum_c (9 / 20) t, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
      obtain ⟨hu0, hu⟩ := hbd j; set w := t * c j; have h1u : 0 < 1 - w := by linarith
      have h_exp3' : Real.exp w ≤ 1 + w + w ^ 2 / 2 + w ^ 3 * (2 / 9) := by
        have hb := Real.exp_bound' hu0 (by linarith) (n := 3) (by positivity)
        norm_num [Finset.sum_range_succ] at hb; linarith
      have hpoly : (1 - w) * (1 + w + w ^ 2 / 2 + w ^ 3 * (2 / 9)) ≤ 1 - 9 / 20 * w ^ 2 := by
        have : (1 - 9 / 20 * w ^ 2) - (1 - w) * (1 + w + w ^ 2 / 2 + w ^ 3 * (2 / 9)) =
            w ^ 2 / 20 + w ^ 3 * (5 / 18) + w ^ 4 * (2 / 9) := by ring
        linarith [sq_nonneg w, pow_nonneg hu0 3, pow_nonneg hu0 4]
      rw [le_div_iff₀ h1u, Real.exp_neg, ← one_div]
      calc Real.exp (9 / 20 * w ^ 2) * (1 - w)
          ≤ (1 / (1 - 9 / 20 * w ^ 2)) * (1 - w) := mul_le_mul_of_nonneg_right
              (Real.exp_bound_div_one_sub_of_interval (by positivity) (by nlinarith)) h1u.le
        _ ≤ 1 / (1 + w + w ^ 2 / 2 + w ^ 3 * (2 / 9)) := by
            rw [div_mul_eq_mul_div, one_mul]
            exact (div_le_div_iff₀ (by nlinarith) (by positivity)).mpr (by linarith)
        _ ≤ 1 / Real.exp w := one_div_le_one_div_of_le (Real.exp_pos w) h_exp3'
    · rw [hmgf_eq, hsum_c (3 / 5) t, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (Real.exp_nonneg _)
        (by linarith [(hbd j).2])) fun j _ ↦ ?_
      obtain ⟨hw0, hw⟩ := hbd j; set w := t * c j; have h1w : 0 < 1 - w := by linarith
      have h_exp3 : 1 + w + w ^ 2 / 2 ≤ Real.exp w := by
        simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hw0 3
      have hw2 : w ^ 2 ≤ 1 / 2500 := by nlinarith
      have hw3 : w ^ 3 ≤ 1 / 125000 := by nlinarith
      have hpoly : 1 ≤ (1 - w) * (1 + w + w ^ 2 / 2) * (1 + 3 / 5 * w ^ 2) := by
        have : (1 - w) * (1 + w + w ^ 2 / 2) * (1 + 3 / 5 * w ^ 2) - 1 =
            w ^ 2 * (1 / 10 - w / 2 - 3 / 10 * w ^ 2 - 3 / 10 * w ^ 3) := by ring
        linarith [mul_nonneg (sq_nonneg w)
          (by linarith : 0 ≤ 1 / 10 - w / 2 - 3 / 10 * w ^ 2 - 3 / 10 * w ^ 3)]
      have hexp2 : 1 + 3 / 5 * w ^ 2 ≤ Real.exp (3 / 5 * w ^ 2) := by
        linarith [Real.add_one_le_exp (3 / 5 * w ^ 2)]
      rw [div_le_iff₀ h1w, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos w)]
      exact hpoly.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h_exp3 h1w.le) hexp2
        (by positivity) (by positivity)).trans_eq (by ring))
  obtain ⟨hmgf1_lo, _, htc1⟩ := hmgf_bounds 1000 (by norm_num) (by norm_num)
  obtain ⟨_, hmgf2_up, htc2⟩ := hmgf_bounds 2000 (by norm_num) (by norm_num)
  have hsplit_prob : mgf S_diff P_exp 1000 ≤ Real.exp (1000 * ε) +
      mgf S_diff P_exp 2000 / 900000 + 225000 * P_exp.real {e | ε < S_diff e} := by
    have hind : iIndepFun (fun j (e : Fin n → ℝ) ↦ c j * (e j - 1)) P_exp :=
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun j x ↦ c j * (x - 1))
        fun _ ↦ by fun_prop
    have hintS (t : ℝ) (ht : ∀ j, t * c j < 1) :
        Integrable (fun e ↦ Real.exp (t * S_diff e)) P_exp := by
      simpa only [S_diff, Finset.sum_apply] using hind.integrable_exp_mul_sum
        (fun j ↦ by fun_prop) fun j _ ↦ integrable_exp_mul_sub_one_pi inferInstance t c ht j
    have hev : MeasurableSet {e : Fin n → ℝ | ε < S_diff e} :=
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun _ _ ↦ by fun_prop)
    let f₁₂ : (Fin n → ℝ) → ℝ := fun e ↦ Real.exp (1000 * ε) + Real.exp (2000 * S_diff e) / 900000
    let f₃ : (Fin n → ℝ) → ℝ := fun e ↦ 225000 * {e | ε < S_diff e}.indicator (fun _ ↦ (1 : ℝ)) e
    have hf12 : Integrable f₁₂ P_exp := (integrable_const _).add ((hintS 2000 htc2).div_const _)
    have hf3 : Integrable f₃ P_exp := ((integrable_const (1 : ℝ)).indicator hev).const_mul _
    have hi := integral_mono (hintS 1000 htc1) (hf12.add hf3) fun e ↦ by
      change Real.exp (1000 * S_diff e) ≤ f₁₂ e + f₃ e; dsimp only [f₁₂, f₃]
      by_cases he : ε < S_diff e
      · have h1000 : Real.exp (1000 * S_diff e) ≤ Real.exp (2000 * S_diff e) / 900000 + 225000 :=
          sub_nonneg.mp ((by rw [show (2000 : ℝ) * S_diff e = 1000 * S_diff e + 1000 * S_diff e
            by ring, Real.exp_add]; field_simp; ring : Real.exp (2000 * S_diff e) / 900000 +
            225000 - Real.exp (1000 * S_diff e) =
            (Real.exp (1000 * S_diff e) - 450000) ^ 2 / 900000) ▸ by positivity)
        rw [indicator_of_mem (show e ∈ {e | ε < S_diff e} from he), mul_one]
        exact (le_add_of_nonneg_of_le (Real.exp_pos (1000 * ε)).le h1000).trans_eq (by ring)
      · rw [indicator_of_notMem (show e ∉ {e | ε < S_diff e} from he), mul_zero, add_zero]
        exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith [not_lt.mp he]))
          (by positivity)
    change ∫ e, Real.exp (1000 * S_diff e) ∂P_exp ≤ ∫ e, f₁₂ e + f₃ e ∂P_exp at hi
    rw [integral_add hf12 hf3, integral_add (integrable_const _) ((hintS 2000 htc2).div_const _),
      integral_const, integral_div, integral_const_mul, integral_indicator_const (1 : ℝ) hev] at hi
    simpa [Measure.real, mgf] using hi
  have hexp_nat (k : ℕ) : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    simp [← Real.exp_nsmul]
  have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h272 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he1_lt : Real.exp (1000 * ε) < 272 / 100 := by
    rwa [show (1000 : ℝ) * ε = 1 by dsimp [ε]; norm_num]
  have he2_lt : 729 / 100 ≤ Real.exp (9 / 20 * 1000 ^ 2 * V) :=
    (by norm_num : (729 / 100 : ℝ) ≤ (27 / 10 : ℝ) ^ 2).trans ((pow_le_pow_left₀ (by norm_num)
      h27.le 2).trans ((hexp_nat 2).symm ▸ Real.exp_le_exp.mpr (by linarith)))
  have he13_lt : Real.exp (3 / 5 * 2000 ^ 2 * V) < 450000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans ((hexp_nat 13).symm ▸ pow_le_pow_left₀
      (Real.exp_pos 1).le h272.le 13)).trans_lt (by norm_num)
  have hprob_gt : 1 / 1000000 < P_exp.real {e | ε < S_diff e} := by linarith
  have hexp_bound : 2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) * ε) < 1 / 1000000 := by
    rw [show -(((i.val + 1 : ℕ) : ℝ) / 4) * ε = -(25 : ℝ) by dsimp only [i, ε]; norm_num,
      Real.exp_neg, ← div_eq_mul_inv]
    have he25 : (10000000 : ℝ) < Real.exp 25 :=
      (by norm_num : (10000000 : ℝ) < (27 / 10 : ℝ) ^ 25).trans
        ((pow_lt_pow_left₀ h27 (by positivity) (by norm_num)).trans_eq
          (by simp [(hexp_nat 25).symm]))
    linarith [div_lt_div_of_pos_left two_pos (by positivity) he25]
  have hae_pos : ∀ᵐ e ∂P_exp, ∀ j : Fin n, 0 < e j := ae_all_iff.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (i := j)).eventually (ae_pos_expMeasure 1)
  have hae_ev : ({e : Fin n → ℝ | ε < S_diff e} : Set (Fin n → ℝ)) =ᵐ[P_exp]
      {e : Fin n → ℝ | tailQuantile μ (Real.exp (S_mean + ε)) <
        tailQuantile μ (Real.exp (renyiExpOrderStat n e i))} := by
    filter_upwards [hae_pos] with e he_pos
    have hren_pos : 0 < renyiExpOrderStat n e i :=
      ((renyiExpOrderStat_mem_posChamber_iff n e).mpr he_pos).2 i
    have hS_pos : 0 < S_mean := Finset.sum_pos (fun _ _ ↦ by positivity)
      ⟨i.val, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    rw [hq _ (Real.one_lt_exp_iff.mpr (by dsimp only [ε] at *; linarith)),
      hq _ (Real.one_lt_exp_iff.mpr hren_pos)]
    refine ⟨fun hlt ↦ Real.rpow_lt_rpow (Real.exp_nonneg _)
        (Real.exp_lt_exp.mpr (by rw [← hS_diff_eq e] at hlt; linarith)) (inv_pos.mpr hα),
      fun hlt ↦ ?_⟩
    have hexp_lt : Real.exp (S_mean + ε) < Real.exp (renyiExpOrderStat n e i) := by
      by_contra! hle
      exact not_lt_of_ge (Real.rpow_le_rpow (Real.exp_nonneg _) hle (inv_pos.mpr hα).le) hlt
    rw [← hS_diff_eq e]; linarith [Real.exp_lt_exp.mp hexp_lt]
  refine ⟨inferInstance, hpos, hcont, hrv, hthresh, ?_⟩
  change _ < (Measure.pi fun _ : Fin n ↦ μ).real (decreasingOrderStat n ⁻¹'
    {y : Fin n → ℝ | tailQuantile μ (Real.exp (S_mean + ε)) < y i})
  rw [← map_measureReal_apply (measurable_pi_iff.mpr fun j ↦ measurable_decreasingOrderStat n j)
      (measurableSet_lt measurable_const (measurable_pi_apply i)), eq_orddist_law hpos hcont n,
    map_measureReal_apply (measurable_tailQuantile_exp_renyi μ n)
      (measurableSet_lt measurable_const (measurable_pi_apply i))]
  change _ < P_exp.real {e : Fin n → ℝ | tailQuantile μ (Real.exp (S_mean + ε)) <
    tailQuantile μ (Real.exp (renyiExpOrderStat n e i))}
  rw [← measureReal_congr hae_ev]; exact hexp_bound.trans hprob_gt

end OrderStatTailBounds

/-! ### 4. Intermediate Order-Statistic Convergence and Lemma 4 (`lem:log`) -/

section IntermediateGrowth

private lemma hasLaw_one_sub_cdf_decreasingOrderStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    HasLaw (fun w : Fin n → ℝ ↦ 1 - cdf μ (decreasingOrderStat n w ⟨k - 1, by omega⟩))
      (betaMeasure (k : ℝ) ((n : ℝ) - k + 1)) (Measure.pi fun _ : Fin n ↦ μ) := by
  let _ : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  let _ := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ μ)
  have hunif : μ.map (cdf μ) = uniformMeasure 0 1 := by
    rw [Measure.cdf_map_eq_volume_restrict μ, uniformMeasure_eq_smul]; norm_num
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hord := (hasLaw_orderStatistic_iid_uniformMeasure ((iIndepFun_pi fun _ ↦
      measurable_id.aemeasurable).comp (fun _ ↦ cdf μ) fun _ ↦ (monotone_cdf μ).measurable)
    (fun j ↦ (⟨(monotone_cdf μ).measurable.aemeasurable, hunif⟩ : HasLaw (cdf μ)
      (uniformMeasure 0 1) μ).comp ⟨(measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval (fun _ ↦ μ) j).map_eq⟩)
    (⟨n - k, by omega⟩ : Fin n)).one_sub_betaMeasure
  rw [show (n : ℝ) - ((n - k : ℕ) : ℝ) = (k : ℝ) by rw [Nat.cast_sub hkn.le]; ring,
    show ((n - k : ℕ) : ℝ) + 1 = (n : ℝ) - (k : ℝ) + 1 by rw [Nat.cast_sub hkn.le]] at hord
  rwa [show (fun w : Fin n → ℝ ↦ 1 - cdf μ (decreasingOrderStat n w ⟨k - 1, by omega⟩)) =
      fun w ↦ 1 - TauCeti.orderStatistic ⟨n - k, by omega⟩ (fun j ↦ cdf μ (w j)) from
    funext fun w ↦ by
      rw [decreasingOrderStat_apply, show (⟨k - 1, by omega⟩ : Fin n).rev = ⟨n - k, by omega⟩
        from Fin.ext (by simp; omega)]
      exact congrArg (1 - ·) (TauCeti.orderStatistic_comp_of_monotone (cdf μ) (monotone_cdf μ)
        ⟨n - k, by omega⟩ w).symm]

private lemma tendsto_prob_abs_survival_decreasingOrderStat_ge_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {n k : ℕ → ℕ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun m ↦ (Measure.pi fun _ : Fin (n m) ↦ μ).real
      {w | ∀ (hk : k m - 1 < n m), c * ((k m : ℝ) / (n m : ℝ)) ≤
        |(1 - cdf μ (decreasingOrderStat (n m) w ⟨k m - 1, hk⟩)) -
          (k m : ℝ) / (n m : ℝ)|}) atTop (𝓝 0) := by
  have hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have h1 := tendsto_const_nhds.div_atTop hk_real_top (a := (1 : ℝ))
  have hbd_zero : Tendsto (fun m ↦ (4 / c ^ 2) * (((k m : ℝ) + 1) / (k m : ℝ) ^ 2)) atTop (𝓝 0) :=
    by simpa only [one_div, inv_pow, zero_pow two_ne_zero, add_zero, mul_zero] using
      ((h1.add (h1.pow 2)).congr' (hkn.mono fun m hm ↦ by
        field_simp [Nat.cast_ne_zero.mpr hm.1.ne'])).const_mul (4 / c ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd_zero
  filter_upwards [hkn, hk_real_top.eventually_ge_atTop (2 / c)] with m hm hk_big
  have hk_pos : (0 : ℝ) < k m := by exact_mod_cast hm.1
  have hn_pos : (0 : ℝ) < n m := by exact_mod_cast hm.1.trans hm.2
  have hk_lt : k m - 1 < n m := by omega
  have hkn_le : (k m : ℝ) ≤ n m := by exact_mod_cast hm.2.le
  have hb : (0 : ℝ) < (n m : ℝ) - k m + 1 := by linarith
  let β := betaMeasure (k m : ℝ) ((n m : ℝ) - k m + 1); let _ := isProbabilityMeasureBeta hk_pos hb
  have hcheb := meas_ge_le_variance_div_sq (X := id) (μ := β) (memLp_of_bounded
    (ae_mem_Icc_betaMeasure _ _) measurable_id.aestronglyMeasurable 2)
    (by positivity : 0 < (c / 2) * ((k m : ℝ) / (n m : ℝ)))
  have hmean : β[id] = (k m : ℝ) / ((n m : ℝ) + 1) := by
    change ∫ x, x ∂β = _; rw [integral_id_betaMeasure hk_pos hb]; congr 1; ring
  have hvar : Var[id; β] = (k m : ℝ) * ((n m : ℝ) - k m + 1) /
      (((n m : ℝ) + 1) ^ 2 * ((n m : ℝ) + 2)) := by
    rw [variance_id_betaMeasure hk_pos hb]; congr 2 <;> ring
  have hmean_diff : |(k m : ℝ) / ((n m : ℝ) + 1) - (k m : ℝ) / (n m : ℝ)| ≤ 1 / (n m : ℝ) := by
    rw [show (k m : ℝ) / ((n m : ℝ) + 1) - (k m : ℝ) / (n m : ℝ) = -((k m : ℝ) / ((n m : ℝ) *
      ((n m : ℝ) + 1))) by field_simp [hn_pos.ne', (by positivity : (n m : ℝ) + 1 ≠ 0)]; ring,
      abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  have h1n_le : (1 : ℝ) / (n m : ℝ) ≤ (c / 2) * ((k m : ℝ) / (n m : ℝ)) := by
    have := (div_le_iff₀ hc).mp hk_big
    rw [show (c / 2) * ((k m : ℝ) / (n m : ℝ)) = (c * k m / 2) / n m by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hsub : {w : Fin (n m) → ℝ | ∀ (hk : k m - 1 < n m), c * ((k m : ℝ) / (n m : ℝ)) ≤
        |(1 - cdf μ (decreasingOrderStat (n m) w ⟨k m - 1, hk⟩)) - (k m : ℝ) / (n m : ℝ)|} ⊆
      {w : Fin (n m) → ℝ | (c / 2) * ((k m : ℝ) / (n m : ℝ)) ≤
        |(1 - cdf μ (decreasingOrderStat (n m) w ⟨k m - 1, hk_lt⟩)) - β[id]|} := fun w hw ↦ by
    have hw' := hw hk_lt; simp only [mem_ofPred_eq] at hw' ⊢; rw [hmean]
    let u := 1 - cdf μ (decreasingOrderStat (n m) w ⟨k m - 1, hk_lt⟩)
    linarith [(show u - (k m : ℝ) / (n m : ℝ) - ((k m : ℝ) / ((n m : ℝ) + 1) - (k m : ℝ) /
      (n m : ℝ)) = u - (k m : ℝ) / ((n m : ℝ) + 1) by ring) ▸ abs_sub_abs_le_abs_sub
      (u - (k m : ℝ) / (n m : ℝ)) ((k m : ℝ) / ((n m : ℝ) + 1) - (k m : ℝ) / (n m : ℝ))]
  have hprob_eq : (Measure.pi fun _ : Fin (n m) ↦ μ).real {w | (c / 2) * ((k m : ℝ) / (n m : ℝ)) ≤
      |(1 - cdf μ (decreasingOrderStat (n m) w ⟨k m - 1, hk_lt⟩)) - β[id]|} =
      β.real {x | (c / 2) * ((k m : ℝ) / (n m : ℝ)) ≤ |x - β[id]|} :=
    (hasLaw_one_sub_cdf_decreasingOrderStat hcont hm.1 hm.2).measureReal_eq (measurableSet_le
      measurable_const (continuous_abs.measurable.comp (measurable_id.sub measurable_const)))
  refine (measureReal_mono hsub).trans ?_; rw [hprob_eq, measureReal_def]
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))).trans ?_
  rw [hvar, div_div, show (4 / c ^ 2) * (((k m : ℝ) + 1) / (k m : ℝ) ^ 2) =
    (4 * ((k m : ℝ) + 1)) / (c ^ 2 * (k m : ℝ) ^ 2) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : (k m : ℝ) * ((n m : ℝ) - k m + 1) ≤ ((k m : ℝ) + 1) * ((n m : ℝ) + 2) *
      (((n m : ℝ) + 1) ^ 2 / (n m : ℝ) ^ 2) := (by nlinarith : (k m : ℝ) * ((n m : ℝ) - k m + 1) ≤
    ((k m : ℝ) + 1) * ((n m : ℝ) + 2)).trans (le_mul_of_one_le_right (by positivity)
      ((one_le_div (sq_pos_of_pos hn_pos)).mpr (by nlinarith)))
  exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq
    (by field_simp [hn_pos.ne']; ring)

/-- **Intermediate order-statistic ratio convergence** (Resnick 2007, Theorem 4.2, used in Lemma 4
`\label{lem:log}`): `W_{(k(m))}(n(m)) / U(n(m) / k(m)) → 1` in probability. -/
theorem tendsto_prob_decreasingOrderStat_div_tailQuantile_one
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {α : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    {n k : ℕ → ℕ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (Measure.pi fun _ : Fin (n m) ↦ μ).real
        {w | ∀ (hk : k m - 1 < n m), ε ≤ |decreasingOrderStat (n m) w ⟨k m - 1, hk⟩ /
          tailQuantile μ ((n m : ℝ) / (k m : ℝ)) - 1|}) atTop (𝓝 0) := by
  obtain ⟨_, hrvU⟩ := hrv
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 1 α⁻¹ (Or.inl one_ne_zero)) (ε / 2) (half_pos hε)
  let δ : ℝ := min (1 / 2) (δ₀ / 4); have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have h2d : 2 * δ < δ₀ := by linarith [min_le_right (1 / 2) (δ₀ / 4)]
  have hhi_lim : ((1 - δ)⁻¹) ^ α⁻¹ < 1 + ε := by
    have hinv_le : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith
    have hr := hδ₀ (show dist ((1 - δ)⁻¹) 1 < δ₀ by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ((one_lt_inv₀ (by linarith)).mpr (by linarith)))]
      linarith)
    rw [Real.one_rpow, Real.dist_eq] at hr; linarith [(le_abs_self _).trans_lt hr]
  have hlo_lim : 1 - ε < ((1 + δ)⁻¹) ^ α⁻¹ := by
    have hinv_ge : 1 - δ ≤ (1 + δ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith
    have hr := hδ₀ (show dist ((1 + δ)⁻¹) 1 < δ₀ by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (inv_lt_one_of_one_lt₀ (by linarith)))]; linarith)
    rw [Real.one_rpow, Real.dist_eq] at hr; linarith [(neg_le_abs _).trans_lt hr]
  let t : ℕ → ℝ := fun m ↦ (n m : ℝ) / (k m : ℝ)
  have ht_top : Tendsto t atTop atTop := (show t = fun m ↦ ((k m : ℝ) / (n m : ℝ))⁻¹ from
    funext fun m ↦ by simp [t, inv_div]) ▸ tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hkn_zero
        (hkn.mono fun m hm ↦ div_pos (by exact_mod_cast hm.1) (by exact_mod_cast hm.1.trans hm.2)))
  have hU_hi := (hrvU.tendsto_div (inv_pos.mpr (by linarith : 0 < 1 - δ))).comp ht_top
  have hU_lo := (hrvU.tendsto_div (inv_pos.mpr (by linarith : 0 < 1 + δ))).comp ht_top
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_abs_survival_decreasingOrderStat_ge_zero hcont hkn hk_top (half_pos hδ_pos))
  filter_upwards [hkn, ht_top.eventually hrvU.eventually_pos, ht_top.eventually_gt_atTop (4 : ℝ),
    hU_hi.eventually (gt_mem_nhds hhi_lim), hU_lo.eventually (lt_mem_nhds hlo_lim)] with
    m hm hU_pos ht4 hU_hi_m hU_lo_m
  have hk_lt : k m - 1 < n m := by omega
  have ht_pos : 0 < t m := zero_lt_one.trans (by linarith)
  refine measureReal_mono fun w hw _ ↦ ?_; have hw' := hw hk_lt; by_contra! h_small
  let W := decreasingOrderStat (n m) w ⟨k m - 1, hk_lt⟩; let p := (k m : ℝ) / (n m : ℝ)
  have hp_inv : 1 / t m = p := by dsimp only [t, p]; rw [one_div_div]
  have hp_pos_m : 0 < p := hp_inv ▸ one_div_pos.mpr ht_pos
  have hp_lt_quarter : p < 1 / 4 := by rw [← hp_inv, div_lt_div_iff₀ ht_pos (by norm_num)]; linarith
  have hsurv_lo : (1 - δ / 2) * p < 1 - cdf μ W :=
    by linarith [(neg_le_abs ((1 - cdf μ W) - p)).trans_lt h_small]
  have hsurv_hi : 1 - cdf μ W < (1 + δ / 2) * p :=
    by linarith [(le_abs_self ((1 - cdf μ W) - p)).trans_lt h_small]
  have hW_ge_q1 : μ.quantile (1 - (1 + δ / 2) * p) ≤ W := by
    by_contra! hlt; linarith [(μ.lt_quantile_iff (by nlinarith) (by nlinarith)).mp hlt]
  have hW_lt_q2 : W < μ.quantile (1 - (1 - δ / 2) * p) :=
    (μ.lt_quantile_iff (by nlinarith) (by nlinarith)).mpr (by linarith)
  have hq_eq (c : ℝ) (hc : c ≠ 0) : μ.quantile (1 - c * p) = tailQuantile μ (c⁻¹ * t m) := by
    simp only [tailQuantile_apply, ← hp_inv]; congr 1; field_simp [ht_pos.ne', hc]
  have hq_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb2 : b ≤ 2) :
      tailQuantile μ (b⁻¹ * t m) ≤ tailQuantile μ (a⁻¹ * t m) := tailQuantile_monotoneOn μ
    (by rw [mem_Ioi, ← div_eq_inv_mul, lt_div_iff₀ (ha.trans_le hab)]; linarith)
    (by rw [mem_Ioi, ← div_eq_inv_mul, lt_div_iff₀ ha]; linarith)
    (mul_le_mul_of_nonneg_right (inv_anti₀ ha hab) ht_pos.le)
  have hW_lo : 1 - ε < W / tailQuantile μ (t m) := (hU_lo_m : 1 - ε < _).trans_le
    (div_le_div_of_nonneg_right ((hq_mono (by linarith) (by linarith) (by linarith)).trans
      (hq_eq (1 + δ / 2) (by linarith) ▸ hW_ge_q1)) hU_pos.le)
  have hW_hi : W / tailQuantile μ (t m) < 1 + ε := (div_le_div_of_nonneg_right
    ((hW_lt_q2.le.trans_eq (hq_eq (1 - δ / 2) (by linarith))).trans
      (hq_mono (by linarith) (by linarith) (by linarith))) hU_pos.le).trans_lt hU_hi_m
  exact not_lt_of_ge hw' (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- **Lemma 4 (`\label{lem:log}`)**: under regular variation (`\eqref{eq:rv}`) and lower quantile
spacing (`\eqref{eq:Ulower}`), `k(n) → ∞` and `k(n) (log n)^α / n → 0` imply
`ℙ(W_{(k(n))}(n) > L log n) → 1` for every `L > 0`. -/
theorem lem_log {μ : Measure ℝ} [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {L : ℝ} (hL : 0 < L) {k : ℕ → ℕ}
    (hkn : ∀ᶠ n in atTop, 0 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hk_log : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (n : ℝ)) ^ α / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real {w | ∀ (hk : k n - 1 < n),
      L * Real.log (n : ℝ) < decreasingOrderStat n w ⟨k n - 1, hk⟩}) atTop (𝓝 1) := by
  obtain ⟨hα, hrvU⟩ := hrv; obtain ⟨_, _, hη1, ht₀_pos, hU_low⟩ := hlow
  have hUt₀_pos : 0 < tailQuantile μ t₀ := by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hrvU.eventually_pos
    have hUtx := hT₁ (t₀ * max 1 (T₁ / t₀)) ((div_le_iff₀' ht₀_pos).mp (le_max_right _ _))
    have hpos_lhs : 0 < (1 - η) * (max 1 (T₁ / t₀)) ^ α⁻¹ + η := by
      linarith [mul_pos (sub_pos.mpr hη1) (Real.rpow_pos_of_pos (zero_lt_one.trans_le
        (le_max_left 1 (T₁ / t₀))) α⁻¹)]
    by_contra! hle0; exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hUtx.le hle0)
      (hpos_lhs.trans_le (hU_low t₀ le_rfl (max 1 (T₁ / t₀)) (le_max_left _ _)))
  have hlog_ge1_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := (eventually_ge_atTop 3).mono
    fun n hn3 ↦ by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := squeeze_zero'
    (hkn.mono fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (hlog_ge1_ev.mono fun n hlog1 ↦ div_le_div_of_nonneg_right (by
      nlinarith [Real.one_le_rpow hlog1 hα.le, (Nat.cast_nonneg (k n) : 0 ≤ k n)])
      (Nat.cast_nonneg _)) hk_log
  let r : ℕ → ℝ := fun n ↦ (k n : ℝ) * (Real.log (n : ℝ)) ^ α / (n : ℝ)
  have hr_inv_top : Tendsto (fun n : ℕ ↦ (r n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_log
      ((hkn.and hlog_ge1_ev).mono fun n ⟨hm, hlog1⟩ ↦ by
        rw [mem_Ioi]; dsimp only [r]
        exact div_pos (mul_pos (by exact_mod_cast hm.1) (Real.rpow_pos_of_pos
          (zero_lt_one.trans_le hlog1) α)) (by exact_mod_cast hm.1.trans hm.2)))
  have hU_div_log_top :
      Tendsto (fun n : ℕ ↦ tailQuantile μ ((n : ℝ) / (k n : ℝ)) / Real.log (n : ℝ))
        atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (mul_pos (mul_pos (sub_pos.mpr hη1)
      hUt₀_pos) (Real.rpow_pos_of_pos ht₀_pos (-α⁻¹)))
      ((tendsto_rpow_atTop (inv_pos.mpr hα)).comp hr_inv_top))
    filter_upwards [hkn, hlog_ge1_ev, hr_inv_top.eventually_ge_atTop t₀] with n hm hlog1 hinv_t₀
    have hk_pos : (0 : ℝ) < k n := by exact_mod_cast hm.1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hm.1.trans hm.2
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have hnk_ge_t₀ : t₀ ≤ (n : ℝ) / (k n : ℝ) := hinv_t₀.trans (by
      dsimp only [r]; rw [inv_div]; exact div_le_div_of_nonneg_left hn_pos.le hk_pos
        (by nlinarith [Real.one_le_rpow hlog1 hα.le]))
    let x : ℝ := ((n : ℝ) / (k n : ℝ)) / t₀
    have hU_ge : ((1 - η) * x ^ α⁻¹) * tailQuantile μ t₀ ≤ tailQuantile μ ((n : ℝ) / (k n : ℝ)) :=
      (le_div_iff₀ hUt₀_pos).mp (by
        have := hU_low t₀ le_rfl x ((one_le_div ht₀_pos).mpr hnk_ge_t₀)
        rw [mul_div_cancel₀ _ ht₀_pos.ne'] at this; linarith)
    have hr_inv_rpow : ((r n)⁻¹) ^ α⁻¹ = ((n : ℝ) / (k n : ℝ)) ^ α⁻¹ / Real.log (n : ℝ) := by
      dsimp only [r]; rw [inv_div, ← div_div, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hlog_pos.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
    have hx_rpow : x ^ α⁻¹ = ((n : ℝ) / (k n : ℝ)) ^ α⁻¹ * t₀ ^ (-α⁻¹) := by
      dsimp only [x]
      rw [Real.div_rpow (by positivity) ht₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht₀_pos.le]
    dsimp only [Function.comp_apply]; rw [hr_inv_rpow]
    exact (le_of_eq (by rw [hx_rpow]; ring)).trans (div_le_div_of_nonneg_right hU_ge hlog_pos.le)
  have hcomp_zero : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      ({w | ∀ (hk : k n - 1 < n), L * Real.log (n : ℝ) <
        decreasingOrderStat n w ⟨k n - 1, hk⟩}ᶜ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_prob_decreasingOrderStat_div_tailQuantile_one hcont ⟨hα, hrvU⟩ hkn hk_top hkn_zero
        (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hkn, hlog_ge1_ev, hU_div_log_top.eventually_ge_atTop (2 * L)] with
      n hm hlog1 hU_big
    have hk_lt : k n - 1 < n := by omega
    have hU_gt : 2 * (L * Real.log (n : ℝ)) ≤ tailQuantile μ ((n : ℝ) / (k n : ℝ)) := by
      have := (le_div_iff₀ (zero_lt_one.trans_le hlog1)).mp hU_big; linarith
    have hU_pos : 0 < tailQuantile μ ((n : ℝ) / (k n : ℝ)) :=
      (by positivity : 0 < 2 * (L * Real.log (n : ℝ))).trans_le hU_gt
    refine measureReal_mono fun w hw _ ↦ ?_
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hw ⊢; obtain ⟨_, hW_le⟩ := hw
    have hdiv_le : decreasingOrderStat n w ⟨k n - 1, hk_lt⟩ /
        tailQuantile μ ((n : ℝ) / (k n : ℝ)) ≤ 1 / 2 := (div_le_iff₀ hU_pos).mpr (by linarith)
    exact (by linarith : (1 : ℝ) / 2 ≤ -(decreasingOrderStat n w ⟨k n - 1, hk_lt⟩ /
      tailQuantile μ ((n : ℝ) / (k n : ℝ)) - 1)).trans (neg_le_abs _)
  have hprob_eq (n : ℕ) : (Measure.pi fun _ : Fin n ↦ μ).real {w | ∀ (hk : k n - 1 < n),
      L * Real.log (n : ℝ) < decreasingOrderStat n w ⟨k n - 1, hk⟩} = 1 -
      (Measure.pi fun _ : Fin n ↦ μ).real ({w | ∀ (hk : k n - 1 < n),
        L * Real.log (n : ℝ) < decreasingOrderStat n w ⟨k n - 1, hk⟩}ᶜ) := by
    let P_n := Measure.pi fun _ : Fin n ↦ μ
    let _ := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ μ)
    have hS_meas : MeasurableSet {w : Fin n → ℝ | ∀ (hk : k n - 1 < n),
        L * Real.log (n : ℝ) < decreasingOrderStat n w ⟨k n - 1, hk⟩} :=
      (Set.ofPred_forall _).symm ▸ MeasurableSet.iInter fun hk ↦
        measurableSet_lt measurable_const (measurable_decreasingOrderStat n ⟨k n - 1, hk⟩)
    rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hS_meas (μ := P_n),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; ring
  simp_rw [hprob_eq]; simpa using tendsto_const_nhds.sub hcomp_zero

end IntermediateGrowth

end Papers.arxiv_2410_22703
