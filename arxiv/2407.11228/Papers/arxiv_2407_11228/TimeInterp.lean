module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.TimePartition
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Backward Differences and Piecewise-Linear Rothe Interpolation

Discrete backward time differences `discreteBackwardDiff` and continuous piecewise-linear Rothe
interpolation `piecewiseLinearInterp` / `piecewiseLinearLp` in `L²(0, T; X)`, together with
grid-node evaluation, affine cell formulas, `O(τ)` comparison against `piecewiseConstLp`, and weak
time derivative `HasWeakLineDerivOn` on `(0, T)` for `arXiv:2407.11228`.

## Main declarations

* Discrete backward differences and piecewise-linear Rothe interpolation:
  `Papers.«arxiv-2407.11228».discreteBackwardDiff`,
  `Papers.«arxiv-2407.11228».discreteBackwardDiff_def`,
  `Papers.«arxiv-2407.11228».discreteBackwardDiff_succ`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp_def`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp_continuous`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp_zero`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp_memLp`,
  `Papers.«arxiv-2407.11228».piecewiseLinearLp`,
  `Papers.«arxiv-2407.11228».piecewiseLinearLp_def`,
  `Papers.«arxiv-2407.11228».coeFn_piecewiseLinearLp`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp_eq_add_intervalIntegral`,
  `Papers.«arxiv-2407.11228».piecewiseLinearLp_ae_eq_add_intervalIntegral`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp_node`,
  `Papers.«arxiv-2407.11228».piecewiseLinearInterp_on_timeCell`,
  `Papers.«arxiv-2407.11228».norm_piecewiseLinearLp_sub_piecewiseConstLp_sq`,
  `Papers.«arxiv-2407.11228».norm_piecewiseLinearLp_sub_piecewiseConstLp_sq_le`,
  `Papers.«arxiv-2407.11228».norm_piecewiseLinearLp_sq_le`,
  `Papers.«arxiv-2407.11228».hasWeakLineDerivOn_piecewiseLinearInterp`,
  `Papers.«arxiv-2407.11228».hasWeakLineDerivOn_piecewiseLinearLp`,
  `Papers.«arxiv-2407.11228».compLp_piecewiseLinearLp`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Section 2.2 (discrete time derivative `d_τ v_τ` and Rothe interpolation for Section 2.3
    time-derivative limit identification): `discreteBackwardDiff`, `piecewiseLinearInterp`,
    `piecewiseLinearLp`, `norm_piecewiseLinearLp_sub_piecewiseConstLp_sq`,
    `hasWeakLineDerivOn_piecewiseLinearLp`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_11228

section PiecewiseLinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Discrete backward time difference `(T / N)⁻¹ • (v k - v (k - 1))`. -/
def discreteBackwardDiff (T : ℝ) (N : ℕ) (v : ℕ → X) (k : ℕ) : X :=
  (T / N)⁻¹ • (v k - v (k - 1))

/-- Unfolding identity for `discreteBackwardDiff`. -/
theorem discreteBackwardDiff_def (T : ℝ) (N : ℕ) (v : ℕ → X) (k : ℕ) :
    discreteBackwardDiff T N v k = (T / N)⁻¹ • (v k - v (k - 1)) := by
  rfl

/-- Evaluation of `discreteBackwardDiff` at `k + 1`. -/
@[simp]
theorem discreteBackwardDiff_succ (T : ℝ) (N : ℕ) (v : ℕ → X) (k : ℕ) :
    discreteBackwardDiff T N v (k + 1) = (T / N)⁻¹ • (v (k + 1) - v k) := by
  simp [discreteBackwardDiff]

private def piecewiseLinearSlope (T : ℝ) (N : ℕ) (v : ℕ → X) (s : ℝ) : X :=
  ∑ k ∈ Finset.range N,
    (timeCell T N k).indicator (fun _ ↦ discreteBackwardDiff T N v (k + 1)) s

private lemma integrable_piecewiseLinearSlope (T : ℝ) (N : ℕ) (v : ℕ → X) :
    Integrable (piecewiseLinearSlope T N v) volume :=
  integrable_finsetSum (Finset.range N) fun k _ ↦
    (integrableOn_const (C := discreteBackwardDiff T N v (k + 1))
      (hs := (volume_timeCell_lt_top T N k).ne) (hC := eNorm_ne_top)).integrable_indicator
      (measurableSet_timeCell T N k)

/-- Piecewise-linear time interpolation connecting the discrete values `v 0, v 1, ..., v N` at
the nodes `k * (T / N)`. -/
def piecewiseLinearInterp (T : ℝ) (N : ℕ) (v : ℕ → X) (t : ℝ) : X :=
  v 0 + ∫ s in (0 : ℝ)..t, piecewiseLinearSlope T N v s

/-- Unfolding identity for `piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_def (T : ℝ) (N : ℕ) (v : ℕ → X) (t : ℝ) :
    piecewiseLinearInterp T N v t =
      v 0 + ∫ s in (0 : ℝ)..t,
        ∑ k ∈ Finset.range N,
          (timeCell T N k).indicator (fun _ ↦ discreteBackwardDiff T N v (k + 1)) s := by
  rfl

/-- `piecewiseLinearInterp T N v` is continuous on `ℝ`. -/
theorem piecewiseLinearInterp_continuous (T : ℝ) (N : ℕ) (v : ℕ → X) :
    Continuous (piecewiseLinearInterp T N v) :=
  continuous_const.add
    (intervalIntegral.continuous_primitive
      (fun _ _ ↦ (integrable_piecewiseLinearSlope T N v).intervalIntegrable) 0)

/-- At `t = 0`, `piecewiseLinearInterp T N v 0 = v 0`. -/
@[simp]
theorem piecewiseLinearInterp_zero (T : ℝ) (N : ℕ) (v : ℕ → X) :
    piecewiseLinearInterp T N v 0 = v 0 := by
  simp [piecewiseLinearInterp]

/-- `piecewiseLinearInterp T N v` lies in `L²(0, T; X)`. -/
theorem piecewiseLinearInterp_memLp (T : ℝ) (N : ℕ) (v : ℕ → X) :
    MemLp (piecewiseLinearInterp T N v) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (piecewiseLinearInterp_continuous T N v).continuousOn
  refine MemLp.of_bound
    ((piecewiseLinearInterp_continuous T N v).aestronglyMeasurable) C ?_
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun t ht ↦ hC t (Set.Ioo_subset_Icc_self ht))

/-- `piecewiseLinearInterp T N v` packaged as an element of `L²(0, T; X)`. -/
def piecewiseLinearLp {T : ℝ} (_hT : 0 < T) {N : ℕ} (_hN : 0 < N) (v : ℕ → X) :
    Lp X 2 (volume.restrict (Set.Ioo 0 T)) :=
  (piecewiseLinearInterp_memLp T N v).toLp (piecewiseLinearInterp T N v)

/-- Unfolding identity for `piecewiseLinearLp`. -/
theorem piecewiseLinearLp_def {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    piecewiseLinearLp hT hN v =
      (piecewiseLinearInterp_memLp T N v).toLp (piecewiseLinearInterp T N v) := by
  rfl

/-- `piecewiseLinearLp hT hN v` agrees almost everywhere on `(0, T)` with
`piecewiseLinearInterp T N v`. -/
theorem coeFn_piecewiseLinearLp {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    (piecewiseLinearLp hT hN v : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      piecewiseLinearInterp T N v :=
  (piecewiseLinearInterp_memLp T N v).coeFn_toLp

/-- On `[0, T]`, `piecewiseLinearInterp T N v t` equals `v 0` plus the Bochner integral from `0` to
`t` of `piecewiseConstLp hT hN (discreteBackwardDiff T N v)`. -/
theorem piecewiseLinearInterp_eq_add_intervalIntegral {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (v : ℕ → X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    piecewiseLinearInterp T N v t =
      v 0 + ∫ s in (0 : ℝ)..t, piecewiseConstLp hT hN (discreteBackwardDiff T N v) s := by
  rw [piecewiseLinearInterp]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : Set.uIoc 0 t ⊆ Set.Ioc 0 T := by
    rw [Set.uIoc_of_le ht.1]
    exact Set.Ioc_subset_Ioc_right ht.2
  have hae : (piecewiseLinearSlope T N v) =ᵐ[volume.restrict (Set.Ioc 0 T)]
      (piecewiseConstLp hT hN (discreteBackwardDiff T N v) : ℝ → X) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (coeFn_piecewiseConstLp hT hN (discreteBackwardDiff T N v)).symm
  have hae_sub := hae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  exact (ae_restrict_iff' measurableSet_uIoc).mp hae_sub

/-- `piecewiseLinearLp hT hN v` satisfies the Bochner-antiderivative representation on `(0, T)`. -/
theorem piecewiseLinearLp_ae_eq_add_intervalIntegral {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (v : ℕ → X) :
    (piecewiseLinearLp hT hN v : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦
      v 0 + ∫ s in (0 : ℝ)..t, piecewiseConstLp hT hN (discreteBackwardDiff T N v) s := by
  filter_upwards [coeFn_piecewiseLinearLp hT hN v, ae_restrict_mem measurableSet_Ioo]
    with t ht hmem
  rw [ht]
  exact piecewiseLinearInterp_eq_add_intervalIntegral hT hN v (Set.Ioo_subset_Icc_self hmem)

private lemma integral_sq_zero_to (h : ℝ) : ∫ s in (0 : ℝ)..h, s ^ 2 = h ^ 3 / 3 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (s ^ 2) s := fun s _ ↦ by
    have hs1 : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    have hs2 : HasDerivAt (fun x : ℝ ↦ x * x) (1 * s + s * 1) s := hs1.mul hs1
    have hs3 : HasDerivAt (fun x : ℝ ↦ (x * x) * x) ((1 * s + s * 1) * s + (s * s) * 1) s :=
      hs2.mul hs1
    have hpow : (fun x : ℝ ↦ x ^ 3 / 3) = fun x : ℝ ↦ ((x * x) * x) / 3 := by ext x; ring
    rw [hpow]
    exact (hs3.div_const 3).congr_deriv (by ring)
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 h)]
  ring

private lemma integral_id_zero_to (h : ℝ) : ∫ s in (0 : ℝ)..h, s = h ^ 2 / 2 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦ by
    have hs1 : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    have hs2 : HasDerivAt (fun x : ℝ ↦ x * x) (1 * s + s * 1) s := hs1.mul hs1
    have hpow : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ (x * x) / 2 := by ext x; ring
    rw [hpow]
    exact (hs2.div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 h)]
  ring

section Complete

variable [CompleteSpace X]

private lemma integral_slope_node {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X)
    {m : ℕ} (hm : m ≤ N) :
    ∫ s in (0 : ℝ)..((m : ℝ) * (T / N)), piecewiseLinearSlope T N v s = v m - v 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < T / N := div_pos hT hNpos
  have hm0 : 0 ≤ (m : ℝ) * (T / N) := mul_nonneg (Nat.cast_nonneg m) hstep.le
  rw [intervalIntegral.integral_of_le hm0]
  let f : ℕ → ℝ → X := fun k s ↦
    (timeCell T N k).indicator (fun _ ↦ discreteBackwardDiff T N v (k + 1)) s
  have hint : ∀ k ∈ Finset.range N, IntegrableOn (f k) (Set.Ioc 0 ((m : ℝ) * (T / N))) :=
    fun k _ ↦ ((integrableOn_const (C := discreteBackwardDiff T N v (k + 1))
      (hs := (volume_timeCell_lt_top T N k).ne) (hC := eNorm_ne_top)).integrable_indicator
      (measurableSet_timeCell T N k)).integrableOn
  have hsum_eq : piecewiseLinearSlope T N v = fun s ↦ ∑ k ∈ Finset.range N, f k s := rfl
  rw [hsum_eq, integral_finsetSum (Finset.range N) hint]
  have hterm : ∀ k ∈ Finset.range N,
      (∫ s in Set.Ioc 0 ((m : ℝ) * (T / N)), f k s) =
        if k < m then v (k + 1) - v k else 0 := by
    intro k _
    dsimp only [f]
    rw [setIntegral_indicator (measurableSet_timeCell T N k)]
    split_ifs with hkm
    · have hksub : timeCell T N k ⊆ Set.Ioc 0 ((m : ℝ) * (T / N)) := by
        intro s hs
        rw [timeCell_def] at hs
        have hkm1 : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hkm
        exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hstep.le) hs.1,
          hs.2.trans (mul_le_mul_of_nonneg_right hkm1 hstep.le)⟩
      rw [inter_eq_self_of_subset_right hksub, setIntegral_const, volume_real_timeCell hT N k,
        discreteBackwardDiff_succ, smul_smul, mul_inv_cancel₀ hstep.ne', one_smul]
    · have hdisj : Set.Ioc 0 ((m : ℝ) * (T / N)) ∩ timeCell T N k = ∅ := by
        ext s
        simp only [mem_inter_iff, mem_Ioc, timeCell_def, mem_empty_iff_false, iff_false, not_and,
          not_le]
        intro ⟨_, hsm⟩ hsk1
        have hmk : (m : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hkm
        have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        linarith [mul_le_mul_of_nonneg_right hmk hstep.le]
      rw [hdisj, setIntegral_empty]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (Finset.range N).filter (fun k ↦ k < m) = Finset.range m by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  exact Finset.sum_range_sub v m

/-- At every uniform grid node `k * (T / N)` (`k ≤ N`), `piecewiseLinearInterp` equals `v k`. -/
theorem piecewiseLinearInterp_node {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X)
    {k : ℕ} (hk : k ≤ N) :
    piecewiseLinearInterp T N v ((k : ℝ) * (T / N)) = v k := by
  rw [piecewiseLinearInterp, integral_slope_node hT hN v hk]
  abel

/-- On each closed cell `[k τ, (k + 1) τ]` (`k < N`), `piecewiseLinearInterp T N v` is the affine
interpolant `v k + (t - k τ) • discreteBackwardDiff T N v (k + 1)`. -/
theorem piecewiseLinearInterp_on_timeCell {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X)
    {k : ℕ} (hk : k < N)
    {t : ℝ} (ht : t ∈ Set.Icc ((k : ℝ) * (T / N)) (((k + 1 : ℕ) : ℝ) * (T / N))) :
    piecewiseLinearInterp T N v t =
      v k + (t - (k : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) := by
  have hslope_cell : ∀ s ∈ Set.Ioc ((k : ℝ) * (T / N)) t,
      piecewiseLinearSlope T N v s = discreteBackwardDiff T N v (k + 1) := fun s hs ↦ by
    have hscell : s ∈ timeCell T N k := by rw [timeCell_def]; exact ⟨hs.1, hs.2.trans ht.2⟩
    rw [piecewiseLinearSlope, Finset.sum_eq_single k
        (fun j _ hjk ↦ indicator_of_notMem
          (Set.disjoint_left.mp (timeCell_disjoint T N hjk.symm) hscell) _)
        (fun hk_not ↦ False.elim (hk_not (Finset.mem_range.mpr hk))),
      indicator_of_mem hscell]
  have hint := integrable_piecewiseLinearSlope T N v
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := (k : ℝ) * (T / N)) (c := t)
    hint.intervalIntegrable hint.intervalIntegrable
  have hcell_int : ∫ s in ((k : ℝ) * (T / N))..t, piecewiseLinearSlope T N v s =
      (t - (k : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) := by
    rw [intervalIntegral.integral_of_le ht.1,
      setIntegral_congr_fun measurableSet_Ioc hslope_cell,
      setIntegral_const, Real.volume_real_Ioc_of_le ht.1]
  rw [piecewiseLinearInterp, ← hsplit, integral_slope_node hT hN v hk.le, hcell_int]
  abel

/-- Exact squared `L²(0, T; X)` difference between the piecewise-linear and piecewise-constant
interpolations:
`‖piecewiseLinearLp hT hN v - piecewiseConstLp hT hN v‖ ^ 2 =
  ((T / N) ^ 2 / 3) * ‖piecewiseConstLp hT hN (discreteBackwardDiff T N v)‖ ^ 2`. -/
theorem norm_piecewiseLinearLp_sub_piecewiseConstLp_sq {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (v : ℕ → X) :
    ‖piecewiseLinearLp hT hN v - piecewiseConstLp hT hN v‖ ^ 2 =
      ((T / N) ^ 2 / 3) * ‖piecewiseConstLp hT hN (discreteBackwardDiff T N v)‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < T / N := div_pos hT hNpos
  let diff := piecewiseLinearLp hT hN v - piecewiseConstLp hT hN v
  have hdiff_int : IntegrableOn (fun t ↦ ‖diff t‖ ^ 2) (Set.Ioo 0 T) :=
    (Lp.memLp diff).norm.integrable_sq
  rw [← Lp.integral_norm_sq_eq_norm_sq diff, integral_Ioo_eq_sum_timeCell hT hN _ hdiff_int]
  have hterm : ∀ k ∈ Finset.range N,
      (∫ t in timeCell T N k, ‖diff t‖ ^ 2) =
        ((T / N) ^ 3 / 3) * ‖discreteBackwardDiff T N v (k + 1)‖ ^ 2 := by
    intro k hk_mem
    have hk := Finset.mem_range.mp hk_mem
    have hfilt := ae_mono (restrict_timeCell_le_restrict_Ioo hT hN hk)
    have hae_lin := (coeFn_piecewiseLinearLp hT hN v).filter_mono hfilt
    have hae_sub :=
      (Lp.coeFn_sub (piecewiseLinearLp hT hN v) (piecewiseConstLp hT hN v)).filter_mono hfilt
    have hae_cell : (fun t ↦ ‖diff t‖ ^ 2) =ᵐ[volume.restrict (timeCell T N k)] fun t ↦
        ((((k + 1 : ℕ) : ℝ) * (T / N) - t) ^ 2) * ‖discreteBackwardDiff T N v (k + 1)‖ ^ 2 := by
      filter_upwards [hae_sub, hae_lin, piecewiseConstLp_apply_ae hT hN v hk,
        ae_restrict_mem (measurableSet_timeCell T N k)] with t hsub hlin hconst htk
      dsimp only [diff] at hsub ⊢
      rw [hsub, Pi.sub_apply, hlin, hconst,
        piecewiseLinearInterp_on_timeCell hT hN v hk (Set.Ioc_subset_Icc_self htk)]
      have hv_step : v k + (t - (k : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) -
          v (k + 1) =
          (t - ((k + 1 : ℕ) : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) := by
        have hstep_v : v (k + 1) - v k = (T / N) • discreteBackwardDiff T N v (k + 1) := by
          rw [discreteBackwardDiff_succ, smul_smul, mul_inv_cancel₀ hstep.ne', one_smul]
        calc v k + (t - (k : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) - v (k + 1)
            = (t - (k : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) - (v (k + 1) - v k) :=
              by abel
          _ = (t - (k : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) -
                (T / N) • discreteBackwardDiff T N v (k + 1) := by rw [hstep_v]
          _ = (t - ((k + 1 : ℕ) : ℝ) * (T / N)) • discreteBackwardDiff T N v (k + 1) := by
              rw [← sub_smul]; congr 1; push_cast; ring
      rw [hv_step, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show (t - ((k + 1 : ℕ) : ℝ) * (T / N)) ^ 2 =
          (((k + 1 : ℕ) : ℝ) * (T / N) - t) ^ 2 by ring]
    rw [integral_congr_ae hae_cell, integral_mul_const, timeCell_def]
    have hle : (k : ℝ) * (T / N) ≤ ((k + 1 : ℕ) : ℝ) * (T / N) := by push_cast; nlinarith
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ 2) (((k + 1 : ℕ) : ℝ) * (T / N)),
      sub_self, show (((k + 1 : ℕ) : ℝ) * (T / N) - (k : ℝ) * (T / N)) = T / N by
        push_cast; ring,
      integral_sq_zero_to]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_piecewiseConstLp_sq hT hN]
  ring

/-- `L²(0, T; X)` distance bound between the piecewise-linear and piecewise-constant
interpolations:
`‖piecewiseLinearLp hT hN v - piecewiseConstLp hT hN v‖ ^ 2 ≤
  ((T / N) ^ 2 / 3) * ‖piecewiseConstLp hT hN (discreteBackwardDiff T N v)‖ ^ 2`. -/
theorem norm_piecewiseLinearLp_sub_piecewiseConstLp_sq_le {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 0 < N) (v : ℕ → X) :
    ‖piecewiseLinearLp hT hN v - piecewiseConstLp hT hN v‖ ^ 2 ≤
      ((T / N) ^ 2 / 3) * ‖piecewiseConstLp hT hN (discreteBackwardDiff T N v)‖ ^ 2 :=
  (norm_piecewiseLinearLp_sub_piecewiseConstLp_sq hT hN v).le

/-- Uniform `L²(0, T; X)` norm bound for `piecewiseLinearLp hT hN v` in terms of `v 0` and
`piecewiseConstLp hT hN v`. -/
theorem norm_piecewiseLinearLp_sq_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    ‖piecewiseLinearLp hT hN v‖ ^ 2 ≤
      (T / N) * ‖v 0‖ ^ 2 + ‖piecewiseConstLp hT hN v‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < T / N := div_pos hT hNpos
  have hint : IntegrableOn (fun t ↦ ‖piecewiseLinearLp hT hN v t‖ ^ 2) (Set.Ioo 0 T) :=
    (Lp.memLp (piecewiseLinearLp hT hN v)).norm.integrable_sq
  rw [← Lp.integral_norm_sq_eq_norm_sq (piecewiseLinearLp hT hN v),
    integral_Ioo_eq_sum_timeCell hT hN _ hint]
  have hterm : ∀ k ∈ Finset.range N,
      (∫ t in timeCell T N k, ‖piecewiseLinearLp hT hN v t‖ ^ 2) ≤
        ((T / N) / 2) * (‖v k‖ ^ 2 + ‖v (k + 1)‖ ^ 2) := by
    intro k hk_mem
    have hk := Finset.mem_range.mp hk_mem
    have hae_lin := (coeFn_piecewiseLinearLp hT hN v).filter_mono
      (ae_mono (restrict_timeCell_le_restrict_Ioo hT hN hk))
    have hpt : ∀ t ∈ timeCell T N k, ‖piecewiseLinearInterp T N v t‖ ^ 2 ≤
        (1 - (t - (k : ℝ) * (T / N)) / (T / N)) * ‖v k‖ ^ 2 +
          ((t - (k : ℝ) * (T / N)) / (T / N)) * ‖v (k + 1)‖ ^ 2 := by
      intro t htk
      have hcc := Set.Ioc_subset_Icc_self htk
      rw [piecewiseLinearInterp_on_timeCell hT hN v hk hcc, discreteBackwardDiff_succ]
      set θ : ℝ := (t - (k : ℝ) * (T / N)) / (T / N)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hcc.1) hstep.le
      have hθ1 : θ ≤ 1 := by
        rw [div_le_one hstep]
        have hlen : ((k + 1 : ℕ) : ℝ) * (T / N) - (k : ℝ) * (T / N) = T / N := by
          push_cast; ring
        linarith [hcc.2]
      have haff : v k + (t - (k : ℝ) * (T / N)) • ((T / N)⁻¹ • (v (k + 1) - v k)) =
          (1 - θ) • v k + θ • v (k + 1) := by
        have hsm : t - (k : ℝ) * (T / N) = θ * (T / N) := by dsimp only [θ]; field_simp [hstep.ne']
        rw [hsm, smul_smul, mul_assoc, mul_inv_cancel₀ hstep.ne', mul_one, smul_sub, sub_smul,
          one_smul]
        abel
      rw [haff]
      have hnorm : ‖(1 - θ) • v k + θ • v (k + 1)‖ ≤ (1 - θ) * ‖v k‖ + θ * ‖v (k + 1)‖ :=
        (norm_add_le _ _).trans <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
            Real.norm_of_nonneg hθ0]
      have hsq : ((1 - θ) * ‖v k‖ + θ * ‖v (k + 1)‖) ^ 2 ≤
          (1 - θ) * ‖v k‖ ^ 2 + θ * ‖v (k + 1)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖v k‖ - ‖v (k + 1)‖), mul_nonneg hθ0 (sub_nonneg.mpr hθ1)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq
    have hcell_le : ∀ᵐ t ∂volume.restrict (timeCell T N k),
        ‖piecewiseLinearLp hT hN v t‖ ^ 2 ≤
          (1 - (t - (k : ℝ) * (T / N)) / (T / N)) * ‖v k‖ ^ 2 +
            ((t - (k : ℝ) * (T / N)) / (T / N)) * ‖v (k + 1)‖ ^ 2 := by
      filter_upwards [hae_lin, ae_restrict_mem (measurableSet_timeCell T N k)] with t ht htk
      rw [ht]; exact hpt t htk
    have hcont : Continuous fun t : ℝ ↦
        (1 - (t - (k : ℝ) * (T / N)) / (T / N)) * ‖v k‖ ^ 2 +
          ((t - (k : ℝ) * (T / N)) / (T / N)) * ‖v (k + 1)‖ ^ 2 := by fun_prop
    have hint_cell : IntegrableOn (fun t ↦ ‖piecewiseLinearLp hT hN v t‖ ^ 2) (timeCell T N k) :=
      hint.integrable.mono_measure (restrict_timeCell_le_restrict_Ioo hT hN hk)
    have hint_rhs : IntegrableOn (fun t ↦
        (1 - (t - (k : ℝ) * (T / N)) / (T / N)) * ‖v k‖ ^ 2 +
          ((t - (k : ℝ) * (T / N)) / (T / N)) * ‖v (k + 1)‖ ^ 2) (timeCell T N k) :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    refine (integral_mono_ae hint_cell hint_rhs hcell_le).trans_eq ?_
    rw [timeCell_def]
    have hle : (k : ℝ) * (T / N) ≤ ((k + 1 : ℕ) : ℝ) * (T / N) := by push_cast; nlinarith
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_right (fun s ↦
        (1 - s / (T / N)) * ‖v k‖ ^ 2 + (s / (T / N)) * ‖v (k + 1)‖ ^ 2)
        ((k : ℝ) * (T / N)),
      sub_self, show ((k + 1 : ℕ) : ℝ) * (T / N) - (k : ℝ) * (T / N) = T / N by
        push_cast; ring]
    have hi1 : (∫ s in (0 : ℝ)..(T / N), (1 - s / (T / N)) * ‖v k‖ ^ 2) =
        ((T / N) / 2) * ‖v k‖ ^ 2 := by
      have hcdiv : Continuous fun s : ℝ ↦ s / (T / N) := by fun_prop
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub intervalIntegrable_const (hcdiv.intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id_zero_to]
      set h := T / (N : ℝ)
      have hh : h ≠ 0 := hstep.ne'
      simp only [sub_zero, smul_eq_mul, mul_one]
      field_simp [hh]
      ring
    have hi2 : (∫ s in (0 : ℝ)..(T / N), (s / (T / N)) * ‖v (k + 1)‖ ^ 2) =
        ((T / N) / 2) * ‖v (k + 1)‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_id_zero_to]
      set h := T / (N : ℝ)
      have hh : h ≠ 0 := hstep.ne'
      field_simp [hh]
    have hc1 : Continuous fun s : ℝ ↦ (1 - s / (T / N)) * ‖v k‖ ^ 2 := by fun_prop
    have hc2 : Continuous fun s : ℝ ↦ (s / (T / N)) * ‖v (k + 1)‖ ^ 2 := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hi1, hi2]
    ring
  calc ∑ k ∈ Finset.range N, ∫ t in timeCell T N k, ‖piecewiseLinearLp hT hN v t‖ ^ 2
      ≤ ∑ k ∈ Finset.range N, ((T / N) / 2) * (‖v k‖ ^ 2 + ‖v (k + 1)‖ ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ((T / N) / 2) * ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 +
          ((T / N) / 2) * ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ ((T / N) / 2) * (‖v 0‖ ^ 2 + ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2) +
          ((T / N) / 2) * ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2 := by
        have hsum_shift : ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 ≤
            ‖v 0‖ ^ 2 + ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2 := by
          have hsucc := Finset.sum_range_succ' (fun k ↦ ‖v k‖ ^ 2) (N - 1)
          rw [Nat.sub_add_cancel hN] at hsucc
          have hle_sum : ∑ k ∈ Finset.range (N - 1), ‖v (k + 1)‖ ^ 2 ≤
              ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N 1))
              fun _ _ _ ↦ sq_nonneg _
          linarith
        gcongr
    _ = ((T / N) / 2) * ‖v 0‖ ^ 2 + (T / N) * ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2 := by ring
    _ ≤ (T / N) * ‖v 0‖ ^ 2 + ‖piecewiseConstLp hT hN v‖ ^ 2 := by
        rw [norm_piecewiseConstLp_sq hT hN]
        linarith [mul_nonneg hstep.le (sq_nonneg ‖v 0‖)]

/-- The piecewise-linear interpolation `piecewiseLinearInterp T N v` has weak time derivative
`piecewiseConstLp hT hN (discreteBackwardDiff T N v)` on `(0, T)`. -/
theorem hasWeakLineDerivOn_piecewiseLinearInterp {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (v : ℕ → X) :
    HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (piecewiseLinearInterp T N v)
      (piecewiseConstLp hT hN (discreteBackwardDiff T N v)) 1 := by
  have hint : IntegrableOn (piecewiseLinearSlope T N v) (Set.Ioo 0 T) :=
    (integrable_piecewiseLinearSlope T N v).integrableOn
  have hprim := (TauCeti.hasWeakLineDerivOn_const
    (μ := volume) (Ω := ⟨Set.Ioo 0 T, isOpen_Ioo⟩) (v := 1) (v 0)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint)
  refine hprim.congr_ae_deriv ?_
  filter_upwards [coeFn_piecewiseConstLp hT hN (discreteBackwardDiff T N v)] with t ht
  simp only [Pi.add_apply, zero_add, piecewiseLinearSlope]
  exact ht.symm

/-- The bundled `L²(0, T; X)` piecewise-linear interpolation `piecewiseLinearLp hT hN v` has weak
time derivative `piecewiseConstLp hT hN (discreteBackwardDiff T N v)` on `(0, T)`. -/
theorem hasWeakLineDerivOn_piecewiseLinearLp {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (v : ℕ → X) :
    HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (piecewiseLinearLp hT hN v)
      (piecewiseConstLp hT hN (discreteBackwardDiff T N v)) 1 :=
  (hasWeakLineDerivOn_piecewiseLinearInterp hT hN v).congr_ae
    (coeFn_piecewiseLinearLp hT hN v).symm

/-- Postcomposition of `piecewiseLinearLp` with a continuous linear map `L : X →L[ℝ] Y`. -/
theorem compLp_piecewiseLinearLp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (L : X →L[ℝ] Y) (v : ℕ → X) :
    L.compLp (piecewiseLinearLp hT hN v) = piecewiseLinearLp hT hN (fun k ↦ L (v k)) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (piecewiseLinearLp hT hN v),
    coeFn_piecewiseLinearLp hT hN v, coeFn_piecewiseLinearLp hT hN (fun k ↦ L (v k))]
    with t ht1 ht2 ht3
  rw [ht1, ht2, ht3, piecewiseLinearInterp, piecewiseLinearInterp, map_add,
    ← L.intervalIntegral_comp_comm (integrable_piecewiseLinearSlope T N v).intervalIntegrable]
  congr 2
  ext s
  rw [piecewiseLinearSlope, piecewiseLinearSlope, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hsk : s ∈ timeCell T N k <;> simp [hsk, discreteBackwardDiff_succ, map_smul, map_sub]

end Complete

end PiecewiseLinear

end Papers.arxiv_2407_11228

end
