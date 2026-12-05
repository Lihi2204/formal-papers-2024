module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_09214.BoundaryDistPairing
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Covering.Besicovitch

/-!
# Parallel-Set Trace Measures and Limit Representation (Theorem 3.3)

This module formalizes Section 3 Theorem 3.3 (`\label{principal}`, `\label{main2}`,
`main.tex` lines 1371–1536) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres,
*Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`),
under standard Lean axioms.

## Main declarations & source correspondence

- Lines 1371–1536 (`\label{principal}`, `\label{main2}`, `\label{eq:psi_st_definition}`,
  `\label{eq:psi_st_equality}`, `\label{eq:averaged_st}`): `trapezoidCutoff`,
  `integral_trapezoidCutoff_divMeasure_smul`, `averaged_parallelSet_divMeasure_smul`,
  `exists_null_parallelTraceMeasure`, and `exists_normalTraceMeasure_parallelSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

section Helpers
variable {n : ℕ}

private lemma ae_tendsto_Ioo_average {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ s in Ioo (t - r) (t + r), f s ∂volume)
        (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [Besicovitch.ae_tendsto_average_closedBall (volume : Measure ℝ)
    hf.locallyIntegrable] with t ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun r (_ : 0 < r) ↦ ?_)
  rw [Real.closedBall_eq_Icc, setAverage_eq, Measure.real_def, Real.volume_Icc,
    show t + r - (t - r) = 2 * r by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]


end Helpers

/-! ### 2. Parallel-set trace measures and limit representation (Theorem 3.3, `\label{principal}`)
-/

section ParallelSetTraceMeasures
variable {n : ℕ}

private lemma closure_parallelSet_subset_parallelSet {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {t s : ℝ} (ht : 0 < t) (hts : t < s) : closure (parallelSet U s) ⊆ parallelSet U t := by
  have hs : 0 < s := ht.trans hts
  have hcl : closure (parallelSet U s) ⊆
      {y : Euc (Fin n) | ENNReal.ofReal s ≤ Metric.infEDist y (frontier U)} := by
    refine closure_minimal ?_ (isClosed_Ici.preimage Metric.continuous_infEDist)
    rw [parallelSet_of_pos U hs]; exact fun _ hy ↦ hy.2.le
  intro x hx; rw [parallelSet_of_pos U ht]
  exact ⟨closure_parallelSet_subset hU hs hx,
    ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hts).trans_le (hcl hx)⟩

/-- Piecewise Lipschitz trapezoidal cutoff $\psi_{t,s}^U$ from Step 1 of Theorem 3.3
(Eq. 3.21, `\label{eq:psi_st_definition}`, `main.tex` line 1396), guarded with `Metric.infEDist` so
that an empty boundary (`U = ∅` or `U = ℝ^n`) satisfies Eq. (3.21) without totalization artifacts.
-/
noncomputable def trapezoidCutoff (U : Set (Euc (Fin n))) (t s : ℝ) (x : Euc (Fin n)) : ℝ :=
  U.indicator (fun y ↦
    (min (ENNReal.ofReal (s - t)) (Metric.infEDist y (frontier U) - ENNReal.ofReal t)).toReal) x

theorem trapezoidCutoff_of_mem_parallelSet {U : Set (Euc (Fin n))} {t s : ℝ}
    (ht : 0 < t) (hts : t ≤ s) {x : Euc (Fin n)} (hx : x ∈ parallelSet U s) :
    trapezoidCutoff U t s x = s - t := by
  have hs : 0 < s := ht.trans_le hts; rw [parallelSet_of_pos U hs] at hx
  have hle : ENNReal.ofReal (s - t) ≤ Metric.infEDist x (frontier U) - ENNReal.ofReal t := by
    rw [ENNReal.ofReal_sub s ht.le]; exact tsub_le_tsub_right hx.2.le _
  simp [trapezoidCutoff, indicator_of_mem hx.1, min_eq_left hle,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hts)]

theorem trapezoidCutoff_of_mem_sdiff {U : Set (Euc (Fin n))} {t s : ℝ}
    (ht : 0 < t) {x : Euc (Fin n)} (hx : x ∈ parallelSet U t \ parallelSet U s) :
    trapezoidCutoff U t s x = frontierDist U x - t := by
  obtain ⟨hxt, hxs⟩ := hx
  by_cases hs : 0 < s
  · rw [parallelSet_of_pos U ht] at hxt; rw [parallelSet_of_pos U hs] at hxs
    have hle_s : Metric.infEDist x (frontier U) ≤ ENNReal.ofReal s :=
      not_lt.mp fun hgt ↦ hxs ⟨hxt.1, hgt⟩
    have hed : Metric.infEDist x (frontier U) = ENNReal.ofReal (frontierDist U x) := by
      rw [frontierDist_def, Metric.infDist,
        ENNReal.ofReal_toReal (hle_s.trans_lt ENNReal.ofReal_lt_top).ne]
    have hgt_t : t < frontierDist U x := by
      have := hxt.2; rwa [hed, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at this
    have hle_st : frontierDist U x ≤ s := by
      rwa [hed, ENNReal.ofReal_le_ofReal_iff hs.le] at hle_s
    have hmin : min (ENNReal.ofReal (s - t)) (Metric.infEDist x (frontier U) - ENNReal.ofReal t) =
        ENNReal.ofReal (frontierDist U x - t) := by
      rw [hed, ← ENNReal.ofReal_sub _ ht.le]
      exact min_eq_right (ENNReal.ofReal_le_ofReal (by linarith))
    simp [trapezoidCutoff, indicator_of_mem hxt.1, hmin,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hgt_t.le)]
  · exact False.elim (hxs (parallelSet_antitone U ((not_lt.mp hs).trans ht.le) hxt))

theorem trapezoidCutoff_of_notMem_parallelSet {U : Set (Euc (Fin n))} {t s : ℝ}
    (ht : 0 < t) {x : Euc (Fin n)} (hx : x ∉ parallelSet U t) :
    trapezoidCutoff U t s x = 0 := by
  by_cases hxU : x ∈ U
  · have hle : Metric.infEDist x (frontier U) ≤ ENNReal.ofReal t :=
      not_lt.mp fun hgt ↦ hx (by rw [parallelSet_of_pos U ht]; exact ⟨hxU, hgt⟩)
    simp [trapezoidCutoff, indicator_of_mem hxU, tsub_eq_zero_of_le hle]
  · simp [trapezoidCutoff, indicator_of_notMem hxU]

theorem trapezoidCutoff_mem_Icc {U : Set (Euc (Fin n))} {t s : ℝ} (hts : t ≤ s)
    (x : Euc (Fin n)) : trapezoidCutoff U t s x ∈ Icc (0 : ℝ) (s - t) := by
  by_cases hxU : x ∈ U
  · simp only [trapezoidCutoff, indicator_of_mem hxU, mem_Icc]
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
        (ENNReal.toReal_ofReal (sub_nonneg.mpr hts))⟩
  · simp [trapezoidCutoff, indicator_of_notMem hxU, sub_nonneg.mpr hts]

theorem lipschitzWith_trapezoidCutoff {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    LipschitzWith 1 (trapezoidCutoff U t s) := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr_emp) with rfl | rfl
    · have : trapezoidCutoff (∅ : Set (Euc (Fin n))) t s = fun _ ↦ 0 := by
        ext x; simp [trapezoidCutoff]
      rw [this]; exact (LipschitzWith.const 0).weaken zero_le_one
    · have : trapezoidCutoff (Set.univ : Set (Euc (Fin n))) t s = fun _ ↦ s - t := by
        ext x; simp [trapezoidCutoff, hfr_emp, ENNReal.toReal_ofReal (sub_nonneg.mpr hts), le_top]
      rw [this]; exact (LipschitzWith.const (s - t)).weaken zero_le_one
  · have hformula (x : Euc (Fin n)) : trapezoidCutoff U t s x =
        min (s - t) (U.indicator (fun y ↦ max 0 (frontierDist U y - t)) x) := by
      by_cases hxU : x ∈ U
      · have hed : Metric.infEDist x (frontier U) = ENNReal.ofReal (frontierDist U x) := by
          rw [frontierDist_def, Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hfr)]
        have htsub : Metric.infEDist x (frontier U) - ENNReal.ofReal t =
            ENNReal.ofReal (max 0 (frontierDist U x - t)) := by
          rw [hed, ← ENNReal.ofReal_sub _ ht.le]
          rcases le_total 0 (frontierDist U x - t) with h0 | h0
          · rw [max_eq_right h0]
          · rw [max_eq_left h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
        rw [trapezoidCutoff, indicator_of_mem hxU, indicator_of_mem hxU, htsub,
          ← ENNReal.ofReal_min,
          ENNReal.toReal_ofReal (le_min (sub_nonneg.mpr hts) (le_max_left _ _))]
      · rw [trapezoidCutoff, indicator_of_notMem hxU, indicator_of_notMem hxU,
          min_eq_right (sub_nonneg.mpr hts)]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hformula x, hformula y]
    refine (abs_min_sub_min_le _ _ _).trans ?_
    let g : Euc (Fin n) → ℝ := U.indicator (fun z ↦ max 0 (frontierDist U z - t))
    have hg_nn (z : Euc (Fin n)) : 0 ≤ g z := indicator_nonneg (fun _ _ ↦ le_max_left _ _) z
    have hg_compl {z w : Euc (Fin n)} (hz : z ∈ U) (hw : w ∉ U) : g z ≤ dist z w := by
      simp only [g, indicator_of_mem hz]
      exact max_le dist_nonneg (by linarith [frontierDist_le_dist_of_notMem hU hz hw])
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [indicator_of_mem hxU, indicator_of_mem hyU]
      refine (abs_max_sub_max_le _ _ _).trans ?_
      rw [show frontierDist U x - t - (frontierDist U y - t) =
          frontierDist U x - frontierDist U y by ring, ← Real.dist_eq]
      simpa using (lipschitzWith_frontierDist U).dist_le_mul x y
    · have hnn : 0 ≤ U.indicator (fun z ↦ max 0 (frontierDist U z - t)) x :=
        indicator_nonneg (fun _ _ ↦ le_max_left _ _) x
      rw [indicator_of_notMem hyU, sub_zero, abs_of_nonneg hnn]
      simpa [g] using hg_compl hxU hyU
    · have hnn : 0 ≤ U.indicator (fun z ↦ max 0 (frontierDist U z - t)) y :=
        indicator_nonneg (fun _ _ ↦ le_max_left _ _) y
      rw [indicator_of_notMem hxU, zero_sub, abs_neg, abs_of_nonneg hnn]
      simpa [g] using (hg_compl hyU hxU).trans_eq (dist_comm y x)
    · simp only [indicator_of_notMem hxU, indicator_of_notMem hyU, sub_self, abs_zero, dist_nonneg]

theorem isBoundedLipschitzOn_trapezoidCutoff (S : Set (Euc (Fin n))) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    IsBoundedLipschitzOn S (trapezoidCutoff U t s) :=
  isBoundedLipschitzOn_iff.mpr ⟨⟨s - t, fun x _ ↦ by
    rw [abs_of_nonneg (trapezoidCutoff_mem_Icc hts x).1]; exact (trapezoidCutoff_mem_Icc hts x).2⟩,
    ⟨1, (lipschitzWith_trapezoidCutoff hU ht hts).lipschitzOnWith⟩⟩

/-- **Step 1 of Theorem 3.3 (`\label{eq:psi_st_equality}`, `main.tex` line 1400)**: for any open
$U \Subset \Omega$, $0 < t < s$, and $u \in W^{1,\infty}(\Omega)$,
$\int_U \psi_{t,s}^U\,\mathrm{d}(\mathrm{div}(u\mathbf{F})) =
-\int_{U^t \setminus \overline{U^s}} u\,\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}}
\mathbin{\llcorner} U)$, valid unconditionally for all $0 < t < s$. -/
theorem integral_trapezoidCutoff_divMeasure_smul (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (u : TauCeti.W1p volume Ω ⊤) :
    ∫ᵛ x in U, trapezoidCutoff U t s x
        ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F)] =
      -∫ᵛ x in parallelSet U t \ closure (parallelSet U s), w1pTopRep Ω u x
        ∂[mulRR; anzellottiPairingFrontierDist Ω F U] := by
  let G : VecM n := smulVectorMeasure (w1pTopRep Ω u) F
  have hG : IsExtendedDivMeasure (Ω : Set _) G := isExtendedDivMeasure_w1pTop_smul Ω hF u
  have hψ_bl := isBoundedLipschitzOn_trapezoidCutoff (Ω : Set _) hU ht hts.le
  let w : TauCeti.W1p volume Ω ⊤ := w1pTopOfBoundedLipschitz Ω hψ_bl
  have hw_rep : EqOn (w1pTopRep Ω w) (trapezoidCutoff U t s) Ω := fun _ hx ↦
    w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hψ_bl hx
  let E₁ := parallelSet U t; have hE₁_open : IsOpen E₁ := isOpen_parallelSet hU t
  have hE₁_cc : IsCompactlyContained E₁ Ω := hUΩ.mono_left (parallelSet_subset_self U ht.le)
  have htr₁ : normalTraceW1Infty Ω G E₁ w = 0 :=
    normalTraceW1Infty_eq_zero_of_eq_zero_on_frontier Ω hG hE₁_open.measurableSet hE₁_cc
      (Or.inl hE₁_open) fun x hxfr ↦ by
        rw [hw_rep (hE₁_cc.closure_subset hxfr.1)]
        exact trapezoidCutoff_of_notMem_parallelSet ht
          (by change x ∉ E₁; rw [← hE₁_open.interior_eq]; exact hxfr.2)
  rw [normalTraceW1Infty_eq_neg_integral_sub] at htr₁
  have hdiv_U : ∫ᵛ x in E₁, w1pTopRep Ω w x ∂[mulRR; divMeasure (Ω : Set _) G] =
      ∫ᵛ x in U, trapezoidCutoff U t s x ∂[mulRR; divMeasure (Ω : Set _) G] := by
    rw [← VectorMeasure.integral_indicator hE₁_open.measurableSet,
      ← VectorMeasure.integral_indicator hU.measurableSet]
    refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx₁ : x ∈ E₁
    · rw [indicator_of_mem hx₁, indicator_of_mem (parallelSet_subset_self U ht.le hx₁),
        hw_rep (hUΩ.subset (parallelSet_subset_self U ht.le hx₁))]
    · rw [indicator_of_notMem hx₁]
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, trapezoidCutoff_of_notMem_parallelSet ht hx₁]
      · rw [indicator_of_notMem hxU]
  let E₂ := closure (parallelSet U s)
  have hE₂_cc : IsCompactlyContained E₂ Ω :=
    hUΩ.mono_left (closure_parallelSet_subset hU (ht.trans hts))
  have hψ_cl : ∀ x ∈ E₂, trapezoidCutoff U t s x = s - t :=
    closure_minimal (fun _ hx ↦ trapezoidCutoff_of_mem_parallelSet ht hts.le hx)
      (isClosed_eq (lipschitzWith_trapezoidCutoff hU ht hts.le).continuous continuous_const)
  let w' : TauCeti.W1p volume Ω ⊤ := w - w1pTopConst Ω (s - t)
  have hw'_cl : ∀ x ∈ E₂, w1pTopRep Ω w' x = 0 := fun x hx ↦ by
    have hxΩ := hE₂_cc.subset hx
    rw [w1pTopRep_sub, Pi.sub_apply, hw_rep hxΩ, hψ_cl x hx, w1pTopRep_w1pTopConst,
      indicator_of_mem hxΩ, sub_self]
  have htr₂ : normalTraceW1Infty Ω G E₂ w' = 0 :=
    normalTraceW1Infty_eq_zero_of_eq_zero_on_frontier Ω hG isClosed_closure.measurableSet hE₂_cc
      (Or.inr (Or.inl isClosed_closure)) fun x hxfr ↦
        hw'_cl x (by simpa [E₂, closure_closure] using hxfr.1)
  rw [normalTraceW1Infty_eq_neg_integral_sub, anzellottiPairing_sub_right Ω hG,
    anzellottiPairing_w1pTopConst Ω hG, sub_zero,
    VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero hw'_cl, sub_zero] at htr₂
  have hsplit := signedMeasure_apply_sdiff_add (σ := anzellottiPairing Ω G w)
    hE₁_open.measurableSet isClosed_closure.measurableSet
    (closure_parallelSet_subset_parallelSet hU ht hts)
  let V := E₁ \ E₂; have hV_open : IsOpen V := hE₁_open.sdiff isClosed_closure
  have hV_sub_U : V ⊆ U := sdiff_subset.trans (parallelSet_subset_self U ht.le)
  have hbdd_U : Bornology.IsBounded U :=
    (isCompactlyContained_iff_isBounded_and_closure_subset.mp hUΩ).1
  have hanz_V : (anzellottiPairing Ω G w) V =
      ∫ᵛ x in V, w1pTopRep Ω u x ∂[mulRR; anzellottiPairingFrontierDist Ω F U] := by
    let dlift := w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_truncFrontierDist Ω U)
    have hresG := anzellottiPairing_restrict_eq_of_eqOn Ω hG hV_open (hV_sub_U.trans hUΩ.subset)
      (u₁ := w) (u₂ := dlift - w1pTopConst Ω t) fun x hxV ↦ by
        have hxU := hV_sub_U hxV; have hxΩ := hUΩ.subset hxU
        rw [hw_rep hxΩ,
          trapezoidCutoff_of_mem_sdiff ht ⟨hxV.1, fun hxs ↦ hxV.2 (subset_closure hxs)⟩,
          w1pTopRep_sub, Pi.sub_apply, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ hxΩ,
          truncFrontierDist_eq_of_mem_closure hbdd_U (subset_closure hxU),
          w1pTopRep_w1pTopConst, indicator_of_mem hxΩ]
    have hevalV : (anzellottiPairing Ω G w) V =
        (anzellottiPairing Ω G (dlift - w1pTopConst Ω t)) V := by
      simpa [VectorMeasure.restrict_apply _ hV_open.measurableSet MeasurableSet.univ] using
        congrArg (fun σ : SignM n ↦ σ univ) hresG
    rw [hevalV, anzellottiPairing_sub_right Ω hG, anzellottiPairing_w1pTopConst Ω hG, sub_zero,
      anzellottiPairing_w1pTop_smul_left Ω hF, signedSmul_apply (integrable_w1pTopRep _ Ω u)]
    have hfd := anzellottiPairingFrontierDist_eq_restrict_of_eqOn Ω hF hU hbdd_U hUΩ.subset
      (u := dlift) fun x hxU ↦
        (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ.subset hxU)).trans
          (truncFrontierDist_eq_of_mem_closure hbdd_U (subset_closure hxU))
    rw [hfd, VectorMeasure.restrict_restrict _ hV_open.measurableSet hU.measurableSet,
      inter_eq_self_of_subset_left hV_sub_U]
  linarith [htr₁, hdiv_U, htr₂, hsplit, hanz_V]

private lemma integral_trapezoidCutoff_decomp {σ : SignM n} {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    ∫ᵛ x in U, trapezoidCutoff U t s x ∂[mulRR; σ] =
      (s - t) * σ (closure (parallelSet U s)) +
        ∫ᵛ x in parallelSet U t \ closure (parallelSet U s),
          (frontierDist U x - t) ∂[mulRR; σ] := by
  let E₁ := parallelSet U t; let E₂ := closure (parallelSet U s); let V := E₁ \ E₂
  have hE₂m : MeasurableSet E₂ := isClosed_closure.measurableSet
  have hVm : MeasurableSet V := (isOpen_parallelSet hU t).measurableSet.diff hE₂m
  have hψ_cl : ∀ x ∈ E₂, trapezoidCutoff U t s x = s - t :=
    closure_minimal (fun _ hx ↦ trapezoidCutoff_of_mem_parallelSet ht hts.le hx)
      (isClosed_eq (lipschitzWith_trapezoidCutoff hU ht hts.le).continuous continuous_const)
  have hE₂_int : (s - t) * σ E₂ = ∫ᵛ x, E₂.indicator (fun _ ↦ s - t) x ∂[mulRR; σ] := by
    rw [VectorMeasure.integral_indicator_const (s - t) hE₂m, mul_apply']
  have hfd_int : σ.Integrable (fun x ↦ V.indicator (fun y ↦ frontierDist U y - t) x) :=
    Integrable.of_bound
      (((continuous_frontierDist U).sub continuous_const).measurable.indicator
        hVm).aestronglyMeasurable (s - t) (ae_of_all _ fun x ↦ by
        by_cases hxV : x ∈ V
        · rw [indicator_of_mem hxV, ← trapezoidCutoff_of_mem_sdiff ht
            ⟨hxV.1, fun hxs ↦ hxV.2 (subset_closure hxs)⟩, Real.norm_eq_abs,
            abs_of_nonneg (trapezoidCutoff_mem_Icc hts.le x).1]
          exact (trapezoidCutoff_mem_Icc hts.le x).2
        · simp [hxV, sub_nonneg.mpr hts.le])
  rw [← VectorMeasure.integral_indicator hU.measurableSet, hE₂_int,
    ← VectorMeasure.integral_indicator hVm,
    ← VectorMeasure.integral_fun_add ((integrable_const (s - t)).integrableOn.integrable_indicator
      hE₂m) hfd_int]
  refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx₂ : x ∈ E₂
  · have hxV : x ∉ V := fun h ↦ h.2 hx₂
    simp [hx₂, (parallelSet_subset_self U ht.le)
      (closure_parallelSet_subset_parallelSet hU ht hts hx₂), hxV, hψ_cl x hx₂]
  · by_cases hx₁ : x ∈ E₁
    · have hxV : x ∈ V := ⟨hx₁, hx₂⟩
      simp [hx₂, hxV, parallelSet_subset_self U ht.le hx₁,
        trapezoidCutoff_of_mem_sdiff ht ⟨hx₁, fun hxs ↦ hx₂ (subset_closure hxs)⟩]
    · have hxV : x ∉ V := fun h ↦ hx₁ h.1
      by_cases hxU : x ∈ U
      · simp [hxU, hx₂, hxV, trapezoidCutoff_of_notMem_parallelSet ht hx₁]
      · simp [hxU, hx₂, hxV]

/-- **Averaged parallel-set identity (`\label{eq:averaged_st}`, `main.tex` lines 1434–1438)**: when
$|\mathbf{F}|(\partial U^s) = |\mathrm{div}\,\mathbf{F}|(\partial U^s) = 0$, Eq. (3.22) expands into
$(s - t)\,\mathrm{div}(u\mathbf{F})(U^s) + \int_{U^t \setminus \overline{U^s}} (d_U - t)\,
\mathrm{d}(\mathrm{div}(u\mathbf{F})) = -\int_{U^t \setminus \overline{U^s}} u\,
\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner} U)$. -/
theorem averaged_parallelSet_divMeasure_smul (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hF_s : F.variation (frontier (parallelSet U s)) = 0)
    (hdiv_s : (divMeasure (Ω : Set (Euc (Fin n))) F).variation (frontier (parallelSet U s)) = 0)
    (u : TauCeti.W1p volume Ω ⊤) :
    (s - t) * (divMeasure (Ω : Set (Euc (Fin n)))
          (smulVectorMeasure (w1pTopRep Ω u) F)) (parallelSet U s) +
        ∫ᵛ x in parallelSet U t \ closure (parallelSet U s), (frontierDist U x - t)
          ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F)] =
      -∫ᵛ x in parallelSet U t \ closure (parallelSet U s), w1pTopRep Ω u x
        ∂[mulRR; anzellottiPairingFrontierDist Ω F U] := by
  have hcl_eq := normalTraceW1Infty_eq_closure_of_variation_frontier_eq_zero Ω hF
    (isOpen_parallelSet hU s) hF_s hdiv_s u
  rw [normalTraceW1Infty_def, normalTraceW1Infty_def, neg_inj] at hcl_eq
  rw [hcl_eq, ← integral_trapezoidCutoff_decomp hU ht hts]
  exact integral_trapezoidCutoff_divMeasure_smul Ω hF hU hUΩ ht hts u

private lemma ae_rnDeriv_zero_or_variation_eq_one {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {μ : SignM n} {τ : Measure ℝ} {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U μ τ μSlice) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (τ.rnDeriv volume t).toReal = 0 ∨ (μSlice t).variation univ = 1 := by
  let B : Set ℝ := {t | (μSlice t).variation univ ≠ 1}
  have hB_meas : MeasurableSet B :=
    (hdis.measurable_variation_apply MeasurableSet.univ) (measurableSet_singleton 1).compl
  have hτB : τ B = 0 := by
    simpa [ae_iff] using (hdis.ae_variation_eq_one hU).mono fun _ h (hb : _ ≠ 1) ↦ hb h.2
  have hwd_B : ∫⁻ t in B, τ.rnDeriv volume t ∂volume = 0 := by
    rw [← withDensity_apply _ hB_meas]
    exact nonpos_iff_eq_zero.mp ((Measure.withDensity_rnDeriv_le τ volume B).trans_eq hτB)
  filter_upwards [(ae_restrict_iff' hB_meas).mp
    ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv τ volume)).mp hwd_B)] with t ht
  exact (em (t ∈ B)).elim (fun htB ↦ Or.inl (by simp [ht htB])) (fun htB ↦ Or.inr (not_not.mp htB))

theorem abs_slice_integral_le {σ : SignM n} (h1 : σ.variation univ = 1)
    {φ : Euc (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hφ : ∀ᵐ x ∂σ.variation, |φ x| ≤ M) :
    |∫ᵛ x, φ x ∂[mulRR; σ]| ≤ M := by
  rw [← Real.norm_eq_abs]
  have hvar_r : σ.variation.real univ = 1 := by simp [Measure.real_def, h1]
  exact (VectorMeasure.norm_integral_le_of_norm_le_const
    (hφ.mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM (by simp))
      measureReal_nonneg).trans_eq (by rw [hvar_r, mul_one]))

theorem integrable_slice_mul_rnDeriv {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {μ : SignM n} {τ : Measure ℝ} {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U μ τ μSlice) {φ : Euc (Fin n) → ℝ}
    (hφ_meas : Measurable φ) {M : ℝ} (hM0 : 0 ≤ M) (hφ_bdd : ∀ x, |φ x| ≤ M) :
    Integrable (fun s ↦ (∫ᵛ x, φ x ∂[mulRR; μSlice s]) * (τ.rnDeriv volume s).toReal) volume := by
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  have hmeas := (hdis.measurable_integral hφ_meas ⟨M, hφ_bdd⟩).mul
    (Measure.measurable_rnDeriv τ volume).ennreal_toReal
  refine ((@Measure.integrable_toReal_rnDeriv _ _ τ volume _).const_mul M).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_rnDeriv_zero_or_variation_eq_one hU hdis] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rcases hs with hT0 | hv1
  · rw [hT0, mul_zero]; positivity
  · exact mul_le_mul_of_nonneg_right
      (abs_slice_integral_le hv1 hM0 (ae_of_all _ hφ_bdd)) ENNReal.toReal_nonneg

private lemma setIntegral_openStrip_eq_setIntegral_Ioo {U : Set (Euc (Fin n))}
    {μ : SignM n} {τ : Measure ℝ} {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) {t₁ t₂ : ℝ}
    {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) :
    ∫ᵛ x in {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}, φ x ∂[mulRR; μ] =
      ∫ t in Ioo t₁ t₂, (∫ᵛ x, φ x ∂[mulRR; μSlice t]) ∂τ := by
  obtain ⟨C, hC⟩ := hbdd
  let S₁ := {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}
  have hS₁m : MeasurableSet S₁ :=
    hU.measurableSet.inter (isOpen_Ioo.preimage (continuous_frontierDist U)).measurableSet
  have hind_eq : U.indicator (S₁.indicator φ) = S₁.indicator φ := by
    ext x; by_cases hx : x ∈ S₁
    · rw [indicator_of_mem hx.1]
    · simp [hx]
  have hdis_k := hdis.integral_eq (hφ.indicator hS₁m) ⟨max C 0, fun x ↦ by
    by_cases hx : x ∈ S₁
    · simp only [indicator_of_mem hx]; exact (hC x hx.1).trans (le_max_left _ _)
    · simp [hx]⟩
  rw [hind_eq, VectorMeasure.integral_indicator hS₁m] at hdis_k
  rw [hdis_k, ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (hdis.ae_slice.mono fun t ⟨_, hconc_t, _⟩ ↦ ?_)
  have hcompl := measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc_t)
  by_cases htI : t ∈ Ioo t₁ t₂
  · rw [indicator_of_mem htI]
    exact VectorMeasure.integral_congr_ae (hcompl.mono fun x hxnot ↦ by
      have hxL := not_not.mp hxnot
      have hxS : x ∈ S₁ := ⟨hxL.1, hxL.2 ▸ htI.1, hxL.2 ▸ htI.2⟩
      exact indicator_of_mem hxS φ)
  · rw [indicator_of_notMem htI]
    exact VectorMeasure.integral_eq_zero_of_ae (hcompl.mono fun x hxnot ↦ by
      have hxL := not_not.mp hxnot
      exact indicator_of_notMem (fun (hs : x ∈ S₁) ↦ htI ⟨hxL.2 ▸ hs.2.1, hxL.2 ▸ hs.2.2⟩) φ)

private lemma parallelSet_collar_integral_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) (hfr : (frontier U).Nonempty)
    {τ : Measure ℝ} {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U (anzellottiPairingFrontierDist Ω F U) τ μSlice)
    {t s : ℝ} (ht : 0 < t) (hts : t < s) (hτs : τ {s} = 0) (u : TauCeti.W1p volume Ω ⊤) :
    (s - t)⁻¹ * ∫ r in Ioo t s, (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice r]) ∂τ =
      -(divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F))
          (closure (parallelSet U s)) -
        (s - t)⁻¹ * ∫ᵛ x in parallelSet U t \ closure (parallelSet U s),
          (frontierDist U x - t)
          ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F)] := by
  have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
  have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
  let μ := anzellottiPairingFrontierDist Ω F U
  let S₁ := {x ∈ U | t < frontierDist U x ∧ frontierDist U x < s}
  let S₂ := {x ∈ U | frontierDist U x = s} \ frontier (parallelSet U s)
  have hS₁m : MeasurableSet S₁ :=
    hU.measurableSet.inter (isOpen_Ioo.preimage (continuous_frontierDist U)).measurableSet
  have hS₂m : MeasurableSet S₂ :=
    (isClosed_levelSet_frontierDist hU (ht.trans hts)).measurableSet.diff
      isClosed_frontier.measurableSet
  have hvar_lvl : μ.variation {x ∈ U | frontierDist U x = s} = 0 := by
    rwa [hdis.tau_eq_map_variation hU, Measure.map_apply (continuous_frontierDist U).measurable
      (measurableSet_singleton _), Measure.restrict_apply ((continuous_frontierDist U).measurable
      (measurableSet_singleton _)), inter_comm] at hτs
  have hS₂_zero : ∫ᵛ x in S₂, w1pTopRep Ω u x ∂[mulRR; μ] = 0 := by
    rw [← signedSmul_apply (integrable_w1pTopRep _ Ω u)]
    refine signedMeasure_apply_eq_zero_of_variation_eq_zero <| nonpos_iff_eq_zero.mp ?_
    have hvle : (signedSmul (w1pTopRep Ω u) μ).variation S₂ ≤
        ENNReal.ofReal ‖TauCeti.W1p.value u‖ * μ.variation S₂ := by
      simpa [smul_apply, ENNReal.smul_def, smul_eq_mul] using
        variation_signedSmul_le_smul μ (ae_of_all _ (abs_w1pTopRep_le Ω u)) S₂
    rw [measure_mono_null (fun _ (hx : _ ∈ S₂) ↦ hx.1) hvar_lvl, mul_zero] at hvle
    exact hvle
  have hcol_int : ∫ᵛ x in parallelSet U t \ closure (parallelSet U s), w1pTopRep Ω u x ∂[mulRR; μ] =
      ∫ r in Ioo t s, (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice r]) ∂τ := by
    rw [parallelSet_diff_closure_parallelSet_eq_union hU hU_ne hU_univ ht hts,
      ← signedSmul_apply (integrable_w1pTopRep _ Ω u),
      (signedSmul (w1pTopRep Ω u) μ).of_union
        (disjoint_left.mpr fun _ (h₁ : _ ∈ S₁) (h₂ : _ ∈ S₂) ↦ h₁.2.2.ne h₂.1.2) hS₁m hS₂m,
      signedSmul_apply (integrable_w1pTopRep _ Ω u),
      signedSmul_apply (integrable_w1pTopRep _ Ω u), hS₂_zero, add_zero]
    exact setIntegral_openStrip_eq_setIntegral_Ioo hdis hU (measurable_w1pTopRep Ω u)
      ⟨‖TauCeti.W1p.value u‖, fun x _ ↦ abs_w1pTopRep_le Ω u x⟩
  have h1 := integral_trapezoidCutoff_divMeasure_smul Ω hF hU hUΩ ht hts u
  rw [integral_trapezoidCutoff_decomp hU ht hts, hcol_int] at h1
  have hst0 : s - t ≠ 0 := sub_ne_zero.mpr hts.ne'
  calc (s - t)⁻¹ * ∫ r in Ioo t s, (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice r]) ∂τ
      = (s - t)⁻¹ * (-((s - t) * divMeasure (Ω : Set _)
          (smulVectorMeasure (w1pTopRep Ω u) F) (closure (parallelSet U s))) -
          ∫ᵛ x in parallelSet U t \ closure (parallelSet U s), (frontierDist U x - t)
            ∂[mulRR; divMeasure (Ω : Set _) (smulVectorMeasure (w1pTopRep Ω u) F)]) := by
        congr 1; linarith
    _ = _ := by rw [mul_sub, mul_neg, inv_mul_cancel_left₀ hst0]

private lemma tendsto_closure_parallelSet_nhdsGT (σ : SignM n) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hfr : (frontier U).Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hσ0 : σ.variation (frontier (parallelSet U ε)) = 0) {hk : ℕ → ℝ}
    (hk_pos : ∀ k, 0 < hk k) (hk_lim : Tendsto hk atTop (𝓝 0)) :
    Tendsto (fun k ↦ σ (closure (parallelSet U (ε + hk k)))) atTop (𝓝 (σ (parallelSet U ε))) := by
  have heval (S : Set (Euc (Fin n))) (hS : MeasurableSet S) :
      σ S = ∫ᵛ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂[mulRR; σ] := by
    rw [VectorMeasure.integral_indicator_const (1 : ℝ) hS, mul_apply', one_mul]
  simp_rw [fun k ↦ heval _ isClosed_closure.measurableSet,
    heval _ (isOpen_parallelSet hU ε).measurableSet]
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun _ ↦ ((measurable_const : Measurable fun _ : Euc (Fin n) ↦ (1 : ℝ)).indicator
      isClosed_closure.measurableSet).aestronglyMeasurable) (integrable_const 1)
    (fun k ↦ ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ closure (parallelSet U (ε + hk k)) <;> simp [hx]) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσ0] with x hx_not_fr
  by_cases hx : x ∈ parallelSet U ε
  · rw [parallelSet_eq_setOf_frontierDist_gt hε hfr] at hx
    rw [indicator_of_mem (by rwa [parallelSet_eq_setOf_frontierDist_gt hε hfr])]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hk_lim).2 (frontierDist U x - ε)
      (sub_pos.mpr hx.2)] with k hk_lt
    have hx_mem : x ∈ parallelSet U (ε + hk k) := by
      rw [parallelSet_eq_setOf_frontierDist_gt (by linarith [hk_pos k]) hfr]
      exact ⟨hx.1, by linarith⟩
    exact (indicator_of_mem (subset_closure hx_mem) (fun _ ↦ (1 : ℝ))).symm
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
      (indicator_of_notMem (fun hxcl ↦ hx_not_fr
        ⟨closure_mono (parallelSet_antitone U (by linarith [hk_pos k])) hxcl,
          by rwa [(isOpen_parallelSet hU ε).interior_eq]⟩) (fun _ ↦ (1 : ℝ))).symm)

private lemma tendsto_collar_rem_zero (σ : SignM n) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hfr : (frontier U).Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hfr_eq : frontier (parallelSet U ε) = {x ∈ U | frontierDist U x = ε})
    (hσ0 : σ.variation (frontier (parallelSet U ε)) = 0) {hk : ℕ → ℝ}
    (hk_pos : ∀ k, 0 < hk k) (hk_ub : ∀ k, hk k < ε / 2) (hk_lim : Tendsto hk atTop (𝓝 0)) :
    Tendsto (fun k ↦ (2 * hk k)⁻¹ *
      ∫ᵛ x in parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k)),
        (frontierDist U x - (ε - hk k)) ∂[mulRR; σ]) atTop (𝓝 0) := by
  have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
  have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
  let Wk := fun k ↦ parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k))
  have hWk_m (k : ℕ) : MeasurableSet (Wk k) :=
    (isOpen_parallelSet hU _).measurableSet.diff isClosed_closure.measurableSet
  have hvar_lim : Tendsto (fun k ↦ (σ.variation (Wk k)).toReal) atTop (𝓝 0) := by
    have hlint : Tendsto (fun k ↦ ∫ x, (Wk k).indicator (fun _ ↦ (1 : ℝ)) x ∂σ.variation)
        atTop (𝓝 (∫ _ : Euc (Fin n), (0 : ℝ) ∂σ.variation)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (measurable_const.indicator (hWk_m k)).aestronglyMeasurable) (integrable_const 1)
        (fun k ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ Wk k <;> simp [hx]) ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσ0] with x hx_not_fr
      refine tendsto_const_nhds.congr' ?_
      by_cases hxε : x ∈ parallelSet U ε
      · rw [parallelSet_eq_setOf_frontierDist_gt hε hfr] at hxε
        filter_upwards [(tendsto_order.mp hk_lim).2 (frontierDist U x - ε)
          (sub_pos.mpr hxε.2)] with k hk_lt
        have hm : x ∈ parallelSet U (ε + hk k) := by
          rw [parallelSet_eq_setOf_frontierDist_gt (by linarith [hk_pos k]) hfr]
          exact ⟨hxε.1, by linarith⟩
        exact (indicator_of_notMem (fun (hw : x ∈ Wk k) ↦ hw.2 (subset_closure hm)) _).symm
      · by_cases hxU : x ∈ U
        · have hlt : frontierDist U x < ε := lt_of_le_of_ne
            (not_lt.mp fun hgt ↦ hxε <| by
              rw [parallelSet_eq_setOf_frontierDist_gt hε hfr]; exact ⟨hxU, hgt⟩)
            fun heq ↦ hx_not_fr <| by rw [hfr_eq]; exact ⟨hxU, heq⟩
          filter_upwards [(tendsto_order.mp hk_lim).2 (ε - frontierDist U x)
            (sub_pos.mpr hlt)] with k hk_lt
          refine (indicator_of_notMem (fun (hw : x ∈ Wk k) ↦ ?_) _).symm
          have hw1 := hw.1
          rw [parallelSet_eq_setOf_frontierDist_gt (by linarith [hk_ub k]) hfr] at hw1
          linarith [hw1.2]
        · refine Eventually.of_forall fun k ↦ (indicator_of_notMem (fun (hw : x ∈ Wk k) ↦
            hxU (parallelSet_subset_self U (by linarith [hk_ub k]) hw.1)) _).symm
    simpa [integral_indicator (hWk_m _), Measure.real_def] using hlint
  refine squeeze_zero_norm (fun k ↦ ?_) hvar_lim
  have hkp := hk_pos k; have ht_pos : 0 < ε - hk k := by linarith [hk_ub k]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * hk k)),
    ← Real.norm_eq_abs]
  have hbd_W : ∀ᵐ x ∂(σ.restrict (Wk k)).variation, ‖frontierDist U x - (ε - hk k)‖ ≤ 2 * hk k := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp (isConcentratedOn_restrict_self σ (hWk_m k)))] with x hx
    obtain ⟨_, hgt, hle⟩ := parallelSet_diff_closure_subset_setOf_frontierDist_Ioc
      hU hU_ne hU_univ ht_pos (by linarith : ε - hk k < ε + hk k) (not_not.mp hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hint_le := (VectorMeasure.norm_integral_le_of_norm_le_const hbd_W).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (by simp : ‖mulRR‖ ≤ 1)) measureReal_nonneg)
  rw [VectorMeasure.variation_restrict (hWk_m k), Measure.real_def,
    Measure.restrict_apply_univ] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

private lemma lebesgue_diff_slice_step (Ω : Opens (Euc (Fin n))) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {τ : Measure ℝ}
    {μSlice : ℝ → SignM n} {μ : SignM n} (hdis : IsLevelSetDisintegration U μ τ μSlice)
    {ψ_seq : ℕ → C_c(Euc (Fin n), ℝ)} (hψ_dense : MeasureTheory.IsInductiveLimitDenseSeq ψ_seq)
    {ε : ℝ} (hε : 0 < ε) (hp₃ : (τ.rnDeriv volume ε).toReal = 0 ∨ (μSlice ε).variation univ = 1)
    (hp₄ : Tendsto (fun r : ℝ ↦ realSingularMeasurePart volume τ (Ioo (ε - r) (ε + r)) /
        volume (Ioo (ε - r) (ε + r))) (𝓝[>] 0) (𝓝 0))
    (hp₅ : Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ s in Ioo (ε - r) (ε + r),
        (τ.rnDeriv volume s).toReal ∂volume) (𝓝[>] 0) (𝓝 (τ.rnDeriv volume ε).toReal))
    (hp₆ : ∀ m : ℕ, Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ s in Ioo (ε - r) (ε + r),
        (∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice s]) * (τ.rnDeriv volume s).toReal ∂volume)
        (𝓝[>] 0) (𝓝 ((∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice ε]) * (τ.rnDeriv volume ε).toReal)))
    {hk : ℕ → ℝ} (hk_pos : ∀ k, 0 < hk k) (hk_ub : ∀ k, hk k < ε / 2)
    (hk_gt : Tendsto hk atTop (𝓝[>] 0)) (u : TauCeti.W1p volume Ω ⊤) {L : ℝ}
    (ht_lhs : Tendsto (fun k ↦ (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k),
        (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t]) ∂τ) atTop (𝓝 L)) :
    L = ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; (τ.rnDeriv volume ε).toReal • μSlice ε] := by
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  let T : ℝ → ℝ := fun t ↦ (τ.rnDeriv volume t).toReal
  have hT_meas : Measurable T := (Measure.measurable_rnDeriv τ volume).ennreal_toReal
  have hT_int : Integrable T volume := Measure.integrable_toReal_rnDeriv
  let τSing : Measure ℝ := realSingularMeasurePart volume τ
  have hτSing_eq : τSing = τ.singularPart volume := realSingularMeasurePart_eq_singularPart volume τ
  let _ : IsFiniteMeasure τSing :=
    hτSing_eq ▸ isFiniteMeasure_of_le τ (Measure.singularPart_le τ volume)
  have hτ_decomp : τ = volume.withDensity (τ.rnDeriv volume) + τSing := by
    rw [hτSing_eq, τ.rnDeriv_add_singularPart volume]
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := Ω) (n := ⊤)
    hUΩ.isCompact_closure hUΩ.closure_subset
  have hf₀_cont : Continuous (fun x ↦ (χ : Euc (Fin n) → ℝ) x * w1pTopRep Ω u x) := by
    have h1 := continuous_indicator_mul Ω.isOpen (continuousOn_w1pTopRep Ω u) χ.continuous
      χ.tsupport_subset
    exact h1.congr fun x ↦ by
      by_cases hx : x ∈ Ω
      · simp [hx, mul_comm]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (χ.tsupport_subset hm)]
  let f₀ : C_c(Euc (Fin n), ℝ) := ⟨⟨fun x ↦ χ x * w1pTopRep Ω u x, hf₀_cont⟩,
    χ.hasCompactSupport.mul_right⟩
  refine eq_of_abs_sub_le_all fun η hη ↦ ?_
  let δ : ℝ := η / (2 * (T ε + 1)); have hT_nn : 0 ≤ T ε := ENNReal.toReal_nonneg
  have hδ : 0 < δ := div_pos hη (by positivity)
  obtain ⟨_, _, hm_approx⟩ := hψ_dense.exists_tsupport_subset_and_forall_norm_sub_lt f₀
  obtain ⟨m, -, hm_lt⟩ := hm_approx δ hδ
  have hm_U : ∀ x ∈ U, |ψ_seq m x - w1pTopRep Ω u x| ≤ δ := fun x hxU ↦ by
    have := (hm_lt x).le
    rwa [Real.norm_eq_abs, show f₀ x = w1pTopRep Ω u x by
      change χ x * w1pTopRep Ω u x = _; rw [hχ1.self_of_nhdsSet x (subset_closure hxU), one_mul]]
      at this
  have hslice_diff_le {t : ℝ} (ht_pos : 0 < t) (hv1 : (μSlice t).variation univ = 1) :
      |∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t] -
        ∫ᵛ x, (ψ_seq m : Euc (Fin n) → ℝ) x ∂[mulRR; μSlice t]| ≤ δ := by
    change |∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t] -
      ∫ᵛ x, (ψ_seq m).toContinuousMap x ∂[mulRR; μSlice t]| ≤ δ
    rw [← VectorMeasure.integral_fun_sub (integrable_w1pTopRep _ Ω u)
      ((ψ_seq m).continuous.integrable_of_hasCompactSupport (ψ_seq m).hasCompactSupport)]
    refine abs_slice_integral_le hv1 hδ.le ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp (hdis.concentrated_levelSet ht_pos))] with x hx
    rw [abs_sub_comm]; exact hm_U x (not_not.mp hx).1
  let su : ℝ → ℝ := fun t ↦ ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t]
  let sψ : ℝ → ℝ := fun t ↦ ∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice t]
  have hsu_meas : Measurable su := hdis.measurable_integral (measurable_w1pTopRep Ω u)
    ⟨‖TauCeti.W1p.value u‖, abs_w1pTopRep_le Ω u⟩
  have hsu_int_τ : Integrable su τ := Integrable.of_bound hsu_meas.aestronglyMeasurable
    ‖TauCeti.W1p.value u‖ ((hdis.ae_variation_eq_one hU).mono fun t ⟨_, hv1⟩ ↦
      (Real.norm_eq_abs _).trans_le
        (abs_slice_integral_le hv1 (norm_nonneg _) (ae_of_all _ (abs_w1pTopRep_le Ω u))))
  have hsu_sing_lim : Tendsto (fun k ↦ (2 * hk k)⁻¹ *
      ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τSing) atTop (𝓝 0) := by
    have hq_lim : Tendsto (fun k ↦ (2 * hk k)⁻¹ *
        (τSing (Ioo (ε - hk k) (ε + hk k))).toReal) atTop (𝓝 0) := by
      have hp4_r : Tendsto (fun k ↦ (realSingularMeasurePart volume τ (Ioo (ε - hk k) (ε + hk k)) /
          volume (Ioo (ε - hk k) (ε + hk k))).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hp₄.comp hk_gt)
      refine hp4_r.congr' (Eventually.of_forall fun k ↦ ?_)
      have hkp := hk_pos k
      rw [Real.volume_Ioo, show ε + hk k - (ε - hk k) = 2 * hk k by ring,
        ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), div_eq_inv_mul]
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hq_lim.const_mul ‖TauCeti.W1p.value u‖)
    have hkp := hk_pos k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * hk k)),
      ← Real.norm_eq_abs]
    have h1 := norm_integral_le_of_norm_le_const (μ := τSing.restrict (Ioo (ε - hk k) (ε + hk k)))
        (C := ‖TauCeti.W1p.value u‖) <| by
      filter_upwards [ae_restrict_of_ae ((hdis.ae_variation_eq_one hU).filter_mono
        (ae_mono (hτSing_eq ▸ Measure.singularPart_le τ volume)))] with t ⟨_, hv1⟩
      exact (Real.norm_eq_abs _).trans_le
        (abs_slice_integral_le hv1 (norm_nonneg _) (ae_of_all _ (abs_w1pTopRep_le Ω u)))
    rw [Measure.real_def, Measure.restrict_apply_univ] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have h_ac_split (k : ℕ) :
      (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τ =
        (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), sψ t * T t ∂volume +
          (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), (su t - sψ t) * T t ∂volume +
          (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τSing := by
    let Ik := Ioo (ε - hk k) (ε + hk k)
    have hsu_Ik : Integrable su ((volume.withDensity (τ.rnDeriv volume)).restrict Ik +
        τSing.restrict Ik) := by
      have h1 : IntegrableOn su Ik τ := hsu_int_τ.integrableOn
      rwa [IntegrableOn, hτ_decomp, Measure.restrict_add] at h1
    obtain ⟨h_ac, h_sg⟩ := integrable_add_measure.mp hsu_Ik
    have h_ac_eq : ∫ t in Ik, su t ∂τ = ∫ t in Ik, su t * T t ∂volume + ∫ t in Ik, su t ∂τSing := by
      rw [hτ_decomp, Measure.restrict_add, integral_add_measure h_ac h_sg,
        withDensity_restrict_eq _ _ measurableSet_Ioo,
        integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv τ volume)
          (ae_restrict_of_ae (Measure.rnDeriv_lt_top τ volume))]
      congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [T, mul_comm])
    have hsuT : IntegrableOn (fun t ↦ su t * T t) Ik volume :=
      (integrable_slice_mul_rnDeriv hU hdis (measurable_w1pTopRep Ω u) (norm_nonneg _)
        (abs_w1pTopRep_le Ω u)).integrableOn (s := Ik)
    have hsψT : IntegrableOn (fun t ↦ sψ t * T t) Ik volume :=
      (integrable_slice_mul_rnDeriv hU hdis (ψ_seq m).continuous.measurable (norm_nonneg _)
        fun x ↦ (Real.norm_eq_abs _).symm.trans_le
          (BoundedContinuousFunction.norm_coe_le_norm
            (ψ_seq m).toBoundedContinuousFunction x)).integrableOn
        (s := Ik)
    have hdiff : IntegrableOn (fun t ↦ (su t - sψ t) * T t) Ik volume :=
      (hsuT.sub hsψT).congr_fun (fun _ _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioo
    have hsub_add : ∫ t in Ik, su t * T t ∂volume =
        ∫ t in Ik, sψ t * T t ∂volume + ∫ t in Ik, (su t - sψ t) * T t ∂volume := by
      rw [← integral_add hsψT hdiff]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; ring)
    rw [h_ac_eq, hsub_add]; ring
  have h_mid_bound (k : ℕ) :
      |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), (su t - sψ t) * T t ∂volume| ≤
        δ * ((2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), T t ∂volume) := by
    have hkp := hk_pos k; have ht_pos : 0 < ε - hk k := by linarith [hk_ub k]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * hk k)), ← mul_left_comm,
      ← Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    rw [← integral_const_mul]
    have hbd_ae : ∀ᵐ t ∂(volume.restrict (Ioo (ε - hk k) (ε + hk k))),
        ‖(su t - sψ t) * T t‖ ≤ δ * T t := by
      filter_upwards [ae_restrict_of_ae (ae_rnDeriv_zero_or_variation_eq_one hU hdis),
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      rcases ht with hT0 | hv1
      · rw [show T t = (τ.rnDeriv volume t).toReal from rfl, hT0, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hslice_diff_le (ht_pos.trans htI.1) hv1)
          ENNReal.toReal_nonneg
    refine integral_mono_ae ((hT_int.const_mul δ).integrableOn.mono' ?_
      (hbd_ae.mono fun _ h ↦ (norm_norm _).trans_le h)) (hT_int.const_mul δ).integrableOn hbd_ae
    let M : ℝ := ‖(ψ_seq m).toBoundedContinuousFunction‖
    exact (((hsu_meas.sub (hdis.measurable_integral (ψ_seq m).continuous.measurable
      ⟨M, fun x ↦ (Real.norm_eq_abs _).symm.trans_le
        (BoundedContinuousFunction.norm_coe_le_norm (ψ_seq m).toBoundedContinuousFunction x)⟩)).mul
      hT_meas).norm).aestronglyMeasurable.restrict
  have h_diff_k_lim : Tendsto (fun k ↦
      |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τ - sψ ε * T ε| -
        (δ * ((2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), T t ∂volume) +
          |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), sψ t * T t ∂volume - sψ ε * T ε| +
          |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τSing|))
      atTop (𝓝 (|L - sψ ε * T ε| - (δ * T ε + 0 + 0))) := by
    have hp6' : Tendsto (fun k ↦
        (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), sψ t * T t ∂volume - sψ ε * T ε)
        atTop (𝓝 0) := by
      have hsub := ((hp₆ m).comp hk_gt).sub (tendsto_const_nhds (x := sψ ε * T ε))
      simpa [sub_self, sψ, T, Function.comp_def] using hsub
    have hsing_abs : Tendsto (fun k ↦
        |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τSing|) atTop (𝓝 0) := by
      simpa using hsu_sing_lim.abs
    have hp5' : Tendsto (fun k ↦
        δ * ((2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), T t ∂volume)) atTop (𝓝 (δ * T ε)) :=
      (hp₅.comp hk_gt).const_mul δ
    have hp6_abs : Tendsto (fun k ↦
        |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), sψ t * T t ∂volume - sψ ε * T ε|)
        atTop (𝓝 0) := by simpa only [abs_zero] using hp6'.abs
    exact ((ht_lhs.sub tendsto_const_nhds).abs).sub ((hp5'.add hp6_abs).add hsing_abs)
  have hle_k : |L - sψ ε * T ε| ≤ δ * T ε := by
    have hnonpos : |L - sψ ε * T ε| - (δ * T ε + 0 + 0) ≤ 0 :=
      le_of_tendsto h_diff_k_lim (Eventually.of_forall fun k ↦ by
        have hsp := h_ac_split k; have hb1 := h_mid_bound k
        let A := (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), sψ t * T t ∂volume - sψ ε * T ε
        let B := (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), (su t - sψ t) * T t ∂volume
        let C := (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τSing
        have heq_abc : (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t ∂τ -
            sψ ε * T ε = (A + B) + C := by dsimp [A, B, C]; rw [hsp]; ring
        linarith [heq_abc ▸ abs_add_le (A + B) C, abs_add_le A B])
    linarith
  have h_slice_ε : |sψ ε * T ε - ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; T ε • μSlice ε]| ≤ δ * T ε := by
    rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_comm (T ε)]
    change |sψ ε * T ε - su ε * T ε| ≤ δ * T ε
    rw [← sub_mul, abs_mul, abs_of_nonneg hT_nn, abs_sub_comm]
    rcases hp₃ with hT0 | hv1
    · change (τ.rnDeriv volume ε).toReal = 0 at hT0
      rw [show T ε = (τ.rnDeriv volume ε).toReal from rfl, hT0]; simp
    · exact mul_le_mul_of_nonneg_right (hslice_diff_le hε hv1) hT_nn
  have h2δ : 2 * (δ * T ε) ≤ η := by
    have hden : 2 * (T ε + 1) ≠ 0 := by positivity
    calc 2 * (δ * T ε) = η * (T ε / (T ε + 1)) := by dsimp [δ]; field_simp
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hη.le
      _ = η := mul_one η
  linarith [abs_sub_le L (sψ ε * T ε) (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; T ε • μSlice ε]),
    hle_k, h_slice_ε, h2δ]

/-- **Theorem 3.3 (`\label{principal}`, `\label{main2}`, `main.tex` lines 1371–1536)**: for any
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ and open $U \Subset \Omega$, there exists a
Borel $\mathcal{L}^1$-null set $N \subseteq (0, \infty)$ (independent of $u$) such that for every
$\varepsilon \in (0, \infty) \setminus N$:
1. `parallelTraceMeasure Ω F U ε` is concentrated on `frontier (parallelSet U ε)` and satisfies
   `HasNormalTraceMeasure Ω F (parallelSet U ε) (parallelTraceMeasure Ω F U ε)`,
2. $\langle \mathbf{F} \cdot \nu, u \rangle_{\partial U^\varepsilon} =
   \int_{\partial U^\varepsilon} u\,\mathrm{d}(\mathbf{F} \cdot \nu)_{\partial U^\varepsilon}$ for
   every $u \in W^{1,\infty}(\Omega)$, and
3. for every sequence $\varepsilon_k \to 0^+$ with $\varepsilon_k \in (0, \infty) \setminus N$,
   $\int_{\partial U^{\varepsilon_k}} u\,\mathrm{d}(\mathbf{F}\cdot\nu)_{\partial U^{\varepsilon_k}}
   \to \langle \mathbf{F} \cdot \nu, u \rangle_{\partial U}$. -/
theorem exists_null_parallelTraceMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) :
    ∃ N : Set ℝ, MeasurableSet N ∧ N ⊆ Ioi 0 ∧ volume N = 0 ∧
      (∀ ε ∈ Ioi (0 : ℝ) \ N,
        IsConcentratedOn (parallelTraceMeasure Ω F U ε) (frontier (parallelSet U ε)) ∧
        HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F (parallelSet U ε)
          (parallelTraceMeasure Ω F U ε) ∧
        ∀ u : TauCeti.W1p volume Ω ⊤,
          normalTraceW1Infty Ω F (parallelSet U ε) u =
            ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; parallelTraceMeasure Ω F U ε]) ∧
      (∀ (εs : ℕ → ℝ), Tendsto εs atTop (𝓝[>] 0) → (∀ k, εs k ∈ Ioi (0 : ℝ) \ N) →
        ∀ u : TauCeti.W1p volume Ω ⊤,
          Tendsto (fun k ↦ ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; parallelTraceMeasure Ω F U (εs k)])
            atTop (𝓝 (normalTraceW1Infty Ω F U u))) := by
  let dis := exists_isLevelSetDisintegration_anzellottiPairingFrontierDist Ω hF hU hUΩ.subset
  let τ : Measure ℝ := dis.choose; let μSlice : ℝ → SignM n := dis.choose_spec.choose
  have hdis : IsLevelSetDisintegration U (anzellottiPairingFrontierDist Ω F U) τ μSlice :=
    dis.choose_spec.choose_spec
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  obtain ⟨ψ_seq, hψ_dense⟩ := MeasureTheory.exists_isInductiveLimitDenseSeq (Euc (Fin n)) ℝ
  have hP₁ : ∀ᵐ t ∂(volume : Measure ℝ), (frontier U).Nonempty → 0 < t →
      frontier (parallelSet U t) = {x ∈ U | frontierDist U x = t} := by
    rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
    · exact ae_of_all _ fun _ h ↦ False.elim (h.ne_empty hfr_emp)
    · have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
      have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (volume_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ)] with t ht _ ht_pos
      exact by_contra fun hne ↦ ht ⟨ht_pos, hne⟩
  have hP₂ : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
      F.variation (frontier (parallelSet U t)) = 0 ∧
        (divMeasure (Ω : Set _) F).variation (frontier (parallelSet U t)) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      ((countable_measure_frontier_parallelSet_ne_zero
        (F.variation + (divMeasure (Ω : Set _) F).variation) hU).measure_zero volume)]
      with t ht ht_pos
    have h0 : (F.variation + (divMeasure (Ω : Set _) F).variation)
        (frontier (parallelSet U t)) = 0 := by_contra fun hne ↦ ht ⟨ht_pos, hne⟩
    rwa [add_apply, add_eq_zero] at h0
  have hemp_ae : ∀ᵐ t ∂(volume : Measure ℝ), frontier U = ∅ → (τ.rnDeriv volume t).toReal = 0 := by
    rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
    · have hτ0 : τ = 0 := by
        have := hdis.tau_eq_map_variation hU
        rw [anzellottiPairingFrontierDist_eq_zero_of_frontier_eq_empty Ω hF hU
          hUΩ.subset hfr_emp] at this
        simpa using this
      filter_upwards [hτ0 ▸ Measure.rnDeriv_zero volume] with t ht _; simp [ht]
    · exact ae_of_all _ fun _ h ↦ False.elim (hfr.ne_empty h)
  have hP₆ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ m : ℕ,
      Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ s in Ioo (t - r) (t + r),
          (∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice s]) * (τ.rnDeriv volume s).toReal ∂volume)
        (𝓝[>] 0) (𝓝 ((∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice t]) * (τ.rnDeriv volume t).toReal)) :=
    ae_all_iff.mpr fun m ↦ ae_tendsto_Ioo_average <|
      integrable_slice_mul_rnDeriv hU hdis (ψ_seq m).continuous.measurable (norm_nonneg _)
        fun x ↦ (Real.norm_eq_abs _).symm.trans_le
          (BoundedContinuousFunction.norm_coe_le_norm (ψ_seq m).toBoundedContinuousFunction x)
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null <| ae_iff.mp <|
    hP₁.and (hP₂.and ((ae_rnDeriv_zero_or_variation_eq_one hU hdis).and
      (hemp_ae.and ((ae_tendsto_realSingularMeasurePart_Ioo_div_zero τ).and
        ((ae_tendsto_Ioo_average (Measure.integrable_toReal_rnDeriv (μ := τ))).and hP₆)))))
  let N : Set ℝ := N₀ ∩ Ioi 0
  have hmain : ∀ ε ∈ Ioi (0 : ℝ) \ N,
      IsConcentratedOn (parallelTraceMeasure Ω F U ε) (frontier (parallelSet U ε)) ∧
      HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F (parallelSet U ε)
        (parallelTraceMeasure Ω F U ε) ∧
      ∀ u : TauCeti.W1p volume Ω ⊤,
        normalTraceW1Infty Ω F (parallelSet U ε) u =
          ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; parallelTraceMeasure Ω F U ε] := by
    rintro ε ⟨hε_pos : 0 < ε, hε_notN⟩
    obtain ⟨hp₁, hp₂, hp₃, hp₃', hp₄, hp₅, hp₆⟩ :=
      not_not.mp fun hng ↦ hε_notN ⟨hN₀_sub hng, hε_pos⟩
    have hν_eq := parallelTraceMeasure_eq_smul Ω hF hU hUΩ.subset hε_pos
    rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
    · have hν0 : parallelTraceMeasure Ω F U ε = 0 := by rw [hν_eq, hp₃' hfr_emp, zero_smul]
      have hpar_eq : parallelSet U ε = U := by
        ext x; simp [parallelSet_of_pos U hε_pos, hfr_emp, ENNReal.ofReal_lt_top]
      have hw0 (u : TauCeti.W1p volume Ω ⊤) : normalTraceW1Infty Ω F U u = 0 :=
        normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF hU.measurableSet hUΩ
          (by simp [hfr_emp])
      rw [hν0, hpar_eq]
      refine ⟨isConcentratedOn_zero _, hasNormalTraceMeasure_iff.mpr
        ⟨isConcentratedOn_zero _, fun φ hφ hcφ hsφ ↦ by
          rw [← normalTraceW1Infty_eq_normalTraceC1 Ω hF hU.measurableSet hφ hcφ hsφ, hw0]; simp⟩,
        fun u ↦ by simp [hw0 u]⟩
    · have hconc_ε : IsConcentratedOn (parallelTraceMeasure Ω F U ε)
          (frontier (parallelSet U ε)) := by
        rw [hν_eq, hp₁ hfr hε_pos]; exact (hdis.concentrated_levelSet hε_pos).smul _
      have htrace_u : ∀ u : TauCeti.W1p volume Ω ⊤,
          normalTraceW1Infty Ω F (parallelSet U ε) u =
            ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; parallelTraceMeasure Ω F U ε] := fun u ↦ by
        have hC_cnt : {r : ℝ | 0 < r ∧ τ {ε + r} ≠ 0}.Countable :=
          ((Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
            fun _ _ hxy ↦ disjoint_singleton.mpr hxy).preimage (add_right_injective ε)).mono
            fun _ ⟨_, hne⟩ ↦ pos_iff_ne_zero.mpr hne
        have hex_h (k : ℕ) : ∃ r : ℝ, 0 < r ∧ r < min (ε / 2) (1 / ((k : ℝ) + 1)) ∧
            τ {ε + r} = 0 := by
          let b : ℝ := min (ε / 2) (1 / ((k : ℝ) + 1))
          have hunc : ¬ (Ioo 0 b).Countable := by
            rw [Cardinal.Real.Ioo_countable_iff]
            linarith [lt_min (half_pos hε_pos) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
          obtain ⟨r, hrI, hr_not⟩ : ∃ r ∈ Ioo 0 b, r ∉ {r : ℝ | 0 < r ∧ τ {ε + r} ≠ 0} := by
            by_contra! hsub; exact hunc (hC_cnt.mono hsub)
          exact ⟨r, hrI.1, hrI.2, by_contra fun hne ↦ hr_not ⟨hrI.1, hne⟩⟩
        choose hk hk_pos hk_ub hk_tau0 using hex_h
        have hk_lim : Tendsto hk atTop (𝓝 0) := squeeze_zero (fun k ↦ (hk_pos k).le)
          (fun k ↦ (hk_ub k).le.trans (min_le_right _ _))
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hk_gt : Tendsto hk atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_lim
            (Eventually.of_forall hk_pos)
        let G : VecM n := smulVectorMeasure (w1pTopRep Ω u) F
        let σ : SignM n := divMeasure (Ω : Set _) G
        have hσ_fr0 : σ.variation (frontier (parallelSet U ε)) = 0 := by
          obtain ⟨hF0, hdiv0⟩ := hp₂ hε_pos
          rw [show σ = divMeasure (Ω : Set _) G from rfl, divMeasure_w1pTop_smul]
          exact nonpos_iff_eq_zero.mp (((VectorMeasure.variation_add_le _).trans (add_le_add
            (((variation_signedSmul_le_smul _ (ae_of_all _ (abs_w1pTopRep_le Ω u))) _).trans_eq
              (by simp [hdiv0]))
            (((variation_anzellottiPairing_le Ω hF u) _).trans_eq (by simp [hF0])))).trans_eq
            (add_zero 0))
        have ht_cl : Tendsto (fun k ↦ -σ (closure (parallelSet U (ε + hk k)))) atTop
            (𝓝 (normalTraceW1Infty Ω F (parallelSet U ε) u)) := by
          rw [normalTraceW1Infty_def]
          exact (tendsto_closure_parallelSet_nhdsGT σ hU hfr hε_pos hσ_fr0 hk_pos hk_lim).neg
        have ht_rem := tendsto_collar_rem_zero σ hU hfr hε_pos (hp₁ hfr hε_pos) hσ_fr0 hk_pos
          (fun k ↦ (hk_ub k).trans_le (min_le_left _ _)) hk_lim
        have ht_sub : Tendsto (fun k ↦ -σ (closure (parallelSet U (ε + hk k))) -
            (2 * hk k)⁻¹ * ∫ᵛ x in parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k)),
              frontierDist U x - (ε - hk k) ∂[mulRR; σ]) atTop
            (𝓝 (normalTraceW1Infty Ω F (parallelSet U ε) u)) := by
          simpa only [sub_zero] using ht_cl.sub ht_rem
        have ht_lhs : Tendsto (fun k ↦ (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k),
            (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t]) ∂τ) atTop
            (𝓝 (normalTraceW1Infty Ω F (parallelSet U ε) u)) :=
          ht_sub.congr' (Eventually.of_forall fun k ↦ by
            have hkp := hk_pos k
            have hsub_ub := (hk_ub k).trans_le (min_le_left _ _)
            have ht0 : 0 < ε - hk k := sub_pos.mpr (by linarith)
            have hts : ε - hk k < ε + hk k := by linarith
            have h1 := parallelSet_collar_integral_eq Ω hF hU hUΩ hfr hdis ht0 hts (hk_tau0 k) u
            rw [show ε + hk k - (ε - hk k) = 2 * hk k by ring] at h1
            exact h1.symm)
        rw [hν_eq]
        exact lebesgue_diff_slice_step Ω hU hUΩ hdis hψ_dense hε_pos hp₃ hp₄ hp₅ hp₆ hk_pos
          (fun k ↦ (hk_ub k).trans_le (min_le_left _ _)) hk_gt u ht_lhs
      refine ⟨hconc_ε, hasNormalTraceMeasure_iff.mpr ⟨hconc_ε.mono (frontier_subset_closure.trans
        (hUΩ.mono_left (parallelSet_subset_self U hε_pos.le)).closure_subset),
        fun φ hφ hcφ hsφ ↦ ?_⟩, htrace_u⟩
      rw [← normalTraceW1Infty_eq_normalTraceC1 Ω hF (isOpen_parallelSet hU ε).measurableSet
        hφ hcφ hsφ, htrace_u]
      refine VectorMeasure.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc_ε)]
        with x hxnot
      exact w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _
        ((hUΩ.mono_left (parallelSet_subset_self U hε_pos.le)).closure_subset
          (frontier_subset_closure (not_not.mp hxnot)))
  exact ⟨N, hN₀_meas.inter measurableSet_Ioi, inter_subset_right,
    measure_mono_null inter_subset_left hN₀_null, hmain, fun εs hεs_lim hεs_mem u ↦
      (tendsto_normalTraceW1Infty_parallelSet Ω F hU u |>.comp hεs_lim).congr
        fun k ↦ (hmain (εs k) (hεs_mem k)).2.2 u⟩

/-- **Theorem 3.3 (`\label{principal}`, existential measure-family packaging)** matching the paper
statement verbatim. -/
theorem exists_normalTraceMeasure_parallelSet (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) :
    ∃ (N : Set ℝ) (ν : ℝ → SignM n), MeasurableSet N ∧ N ⊆ Ioi 0 ∧ volume N = 0 ∧
      (∀ ε ∈ Ioi (0 : ℝ) \ N,
        IsConcentratedOn (ν ε) (frontier (parallelSet U ε)) ∧
        HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F (parallelSet U ε) (ν ε) ∧
        ∀ u : TauCeti.W1p volume Ω ⊤,
          normalTraceW1Infty Ω F (parallelSet U ε) u = ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; ν ε]) ∧
      (∀ (εs : ℕ → ℝ), Tendsto εs atTop (𝓝[>] 0) → (∀ k, εs k ∈ Ioi (0 : ℝ) \ N) →
        ∀ u : TauCeti.W1p volume Ω ⊤,
          Tendsto (fun k ↦ ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; ν (εs k)])
            atTop (𝓝 (normalTraceW1Infty Ω F U u))) := by
  obtain ⟨N, hNm, hNs, hN0, h1, h2⟩ := exists_null_parallelTraceMeasure Ω hF hU hUΩ
  exact ⟨N, parallelTraceMeasure Ω F U, hNm, hNs, hN0, h1, h2⟩

end ParallelSetTraceMeasures


end Papers.arxiv_2410_09214
