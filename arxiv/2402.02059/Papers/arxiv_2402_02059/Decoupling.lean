module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Olgica Milenkovic,
   "Multiple sequences Prophet Inequality Under Observation Constraints", arXiv:2402.02059v1,
   https://arxiv.org/abs/2402.02059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.OptimalStopping.ProphetInequality
public import Papers.arxiv_2402_02059.Defs
public import Papers.arxiv_2402_02059.Schedule

import TauCeti.Probability.Process.StoppedValue

/-!
# The Decoupling Approach and Constant-Factor Approximation

This module formalizes Section III ("The Decoupling Approach", lines 177–281) of Tsopelakos and
Milenkovic (`arXiv:2402.02059v1`), proving the `149 / 200 = 0.745` approximation guarantees for
both single-sequence dynamic programming and Prophet-Inequality (PI) thresholding policies, as well
as the sharp deterministic-schedule upper bound repairing Theorem III.1, in Lean with standard
axioms.

Specifically, we formalize:
1. **Zero-based `ℕ` to one-based `Fin k` filtration and stopping-time bridge**:
   `natExtend` extends any finite sequence `Y : Fin k → Ω → ℝ` by `0` outside `{0, ..., k - 1}`,
   identifying `iidNaturalFiltration (natExtend Y) r.1` with `seqFiltration Y (r.1 + 1)`
   (`iidNaturalFiltration_natExtend_eq_seqFiltration`) and converting `[0, k - 1]`-admissible
   `WithTop ℕ` stopping times `τ` into `Fin k`-valued `seqFiltration Y`-stopping times
   `finStopOfWithTop hk τ` (`isStoppingTime_finStopOfWithTop`,
   `eval_finStopOfWithTop_eq_stoppedValue`).
2. **Decoupled Single-DP and PI-Thresholding Policies (`Section III`, step (iii), Eq. `(5)`)**:
   For any feasible budget `c ∈ BudgetSet M n K`, lifting either the single-sequence Snell-envelope
   optimal stopping rule (`decoupledSingleDpStop`) or the Correa et al. (2017) Corollary 4.7
   quantile threshold rule (`decoupledPiThresholdStop`) along `roundRobinSchedule K c` yields an
   admissible joint policy (`isAdmissiblePolicy_decoupledSingleDp`,
   `isAdmissiblePolicy_decoupledPiThreshold`) earning at least
   `(149 / 200) * seqMaxReward X P i (c i)` on every sequence `i : Fin M` (for atomless marginal
   laws in the quantile-threshold case).
3. **Decoupled Approximation Lower Bound (`Section III`, Eq. `(8)` / `\eqref{ineqq6}`)**:
   Choosing an optimal budget `c* ∈ BudgetSet M n K` attaining `decoupledMaxSum X P K`, both the
   decoupled Single-DP policy and the decoupled PI-thresholding policy achieve expected reward at
   least `(149 / 200) * decoupledMaxSum X P K` (`exists_decoupledSingleDpPolicy_ge`,
   `exists_decoupledPiThresholdPolicy_ge`), hence
   `(149 / 200) * decoupledMaxSum X P K ≤ jointOptValue X P K`
   (`iidProphetRatio_mul_decoupledMaxSum_le_jointOptValue`).
4. **Deterministic-Schedule Upper Bound and Repaired Theorem III.1 (`Section III`,
   lines 216–281)**:
   While `Papers/arxiv_2402_02059/Errata.lean`, `ErrataAdaptive.lean`, and `ErrataRatio.lean` show
   that unrestricted adaptive policies can strictly exceed `decoupledMaxSum X P K` and violate the
   `0.745` ratio against `jointOptValue`, every policy `(constSamplingRule S, T)` using a
   deterministic schedule `S` of per-step cardinality `K` satisfies
   `policyReward X P T ≤ decoupledMaxSum X P K`
   (`policyReward_le_decoupledMaxSum_of_constSamplingRule`), so the decoupled policies achieve at
   least `149 / 200 = 0.745` of the reward of every deterministic-schedule policy and of the
   deterministic-schedule supremum (`decoupling_approx_ratio_singleDp_of_constSamplingRule`,
   `decoupling_approx_ratio_piThreshold_of_constSamplingRule`,
   `decoupling_approx_ratio_singleDp_sup_of_constSamplingRule`,
   `decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule`,
   `decoupling_approx_ratio_singleDp_of_isMaxOn`,
   `decoupling_approx_ratio_piThreshold_of_isMaxOn`).

## Main declarations

* `Papers.arxiv_2402_02059.natExtend`,
  `Papers.arxiv_2402_02059.iidNaturalFiltration_natExtend_eq_seqFiltration`,
  `Papers.arxiv_2402_02059.finStopOfWithTop`,
  `Papers.arxiv_2402_02059.isStoppingTime_finStopOfWithTop`,
  `Papers.arxiv_2402_02059.eval_finStopOfWithTop_eq_stoppedValue`,
  `Papers.arxiv_2402_02059.exists_singleSeq_optStopping_ge`: zero-based to one-based filtration
  and stopping-time bridge, plus the single-sequence `0.745` prophet inequality (`Eq. (1)`).
* `Papers.arxiv_2402_02059.decoupledSingleDpSubseqStop`,
  `Papers.arxiv_2402_02059.decoupledPiThresholdSubseqStop`,
  `Papers.arxiv_2402_02059.decoupledSingleDpStop`,
  `Papers.arxiv_2402_02059.decoupledPiThresholdStop`,
  `Papers.arxiv_2402_02059.isAdmissiblePolicy_decoupledSingleDp`,
  `Papers.arxiv_2402_02059.isAdmissiblePolicy_decoupledPiThreshold`: decoupled Single-DP and
  PI-thresholding joint policies.
* `Papers.arxiv_2402_02059.iidProphetRatio_mul_seqMaxReward_le_decoupledSingleDp`,
  `Papers.arxiv_2402_02059.iidProphetRatio_mul_seqMaxReward_le_decoupledPiThreshold`,
  `Papers.arxiv_2402_02059.exists_decoupledSingleDpPolicy_ge`,
  `Papers.arxiv_2402_02059.exists_decoupledPiThresholdPolicy_ge`,
  `Papers.arxiv_2402_02059.iidProphetRatio_mul_decoupledMaxSum_le_jointOptValue`: per-sequence
  and joint `0.745` approximation lower bounds.
* `Papers.arxiv_2402_02059.policyReward_le_decoupledMaxSum_of_constSamplingRule`,
  `Papers.arxiv_2402_02059.decoupling_approx_ratio_singleDp_of_constSamplingRule`,
  `Papers.arxiv_2402_02059.decoupling_approx_ratio_piThreshold_of_constSamplingRule`,
  `Papers.arxiv_2402_02059.decoupling_approx_ratio_singleDp_sup_of_constSamplingRule`,
  `Papers.arxiv_2402_02059.decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule`,
  `Papers.arxiv_2402_02059.decoupling_approx_ratio_singleDp_of_isMaxOn`,
  `Papers.arxiv_2402_02059.decoupling_approx_ratio_piThreshold_of_isMaxOn`:
  deterministic-schedule upper bound and pointwise/supremum forms of repaired Theorem III.1.
* `Papers.arxiv_2402_02059.policyReward_decoupledPiThreshold_le_decoupledSingleDp`:
  dominance of Single-DP over PI-thresholding on every feasible budget.

## Source correspondence

* `multi_prophet.tex`, Section II ("Problem formulation",
  lines 141–148), Eq. `(1)` (`\eqref{opt0}`) and line 147 single-sequence prophet inequality:
  `exists_singleSeq_optStopping_ge`.
* `multi_prophet.tex`, Section III ("The Decoupling Approach",
  lines 185–215), step (iii) and Eq. `(5)` (`\eqref{ineq}`), Eq. `(6)` (`\eqref{sxh}`), Eq. `(8)`
  (`\eqref{ineqq6}`), and Section V (line 426; cf. line 194): `decoupledSingleDpStop`,
  `decoupledPiThresholdStop`, `iidProphetRatio_mul_seqMaxReward_le_decoupledSingleDp`,
  `iidProphetRatio_mul_seqMaxReward_le_decoupledPiThreshold`,
  `exists_decoupledSingleDpPolicy_ge`, `exists_decoupledPiThresholdPolicy_ge`,
  `iidProphetRatio_mul_decoupledMaxSum_le_jointOptValue`,
  `policyReward_decoupledPiThreshold_le_decoupledSingleDp`.
* `multi_prophet.tex`, Section III, Theorem III.1 (lines 216–281):
  `policyReward_le_decoupledMaxSum_of_constSamplingRule`,
  `decoupling_approx_ratio_singleDp_of_constSamplingRule`,
  `decoupling_approx_ratio_piThreshold_of_constSamplingRule`,
  `decoupling_approx_ratio_singleDp_sup_of_constSamplingRule`,
  `decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule`,
  `decoupling_approx_ratio_singleDp_of_isMaxOn`,
  `decoupling_approx_ratio_piThreshold_of_isMaxOn`.

## Formalization notes

Theorem III.1 in `multi_prophet.tex` (lines 216–281, Eq. `(9)` and
Eq. `(16)` / `\eqref{tsh}`) claims `jointOptValue X P K ≤ decoupledMaxSum X P K` over all adaptive
policies `(R, T) ∈ C(K)` by substituting random stopping observation counts
`N_i^{R^*}(τ_i^{R^*})` into the deterministic budget set, and concludes the `0.745` approximation
ratio for joint optimization `\eqref{st0}`. `Papers/arxiv_2402_02059/Errata.lean` (`M = 2, n = 3,
K = 1`) and `ErrataAdaptive.lean` (`M = 3, n = 6, K = 1`) refute the adaptive upper bound,
`ErrataRatio.lean` (`M = 10, n = 100, K = 1`) refutes the `0.745` ratio itself against adaptive
policies, and `policyReward_le_decoupledMaxSum_of_constSamplingRule` establishes the sharp
deterministic-schedule Theorem III.1 repair.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2402_02059

/-! ### 1. Zero-based `ℕ` to one-based `Fin k` filtration and stopping-time bridge -/

/-- Extends a finite sequence `Y : Fin k → Ω → ℝ` to `ℕ → Ω → ℝ` by padding with `0` for
indices `j ≥ k`. -/
def natExtend {Ω : Type*} {k : ℕ} (Y : Fin k → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if hj : j < k then Y ⟨j, hj⟩ ω else 0

/-- Definitional unfolding of `natExtend`. -/
theorem natExtend_def {Ω : Type*} {k : ℕ} (Y : Fin k → Ω → ℝ) (j : ℕ) (ω : Ω) :
    natExtend Y j ω = if hj : j < k then Y ⟨j, hj⟩ ω else 0 := by
  rfl

/-- Evaluation of `natExtend Y j ω` when `j < k`. -/
@[simp, grind =]
theorem natExtend_of_lt {Ω : Type*} {k : ℕ} (Y : Fin k → Ω → ℝ) {j : ℕ} (hj : j < k) (ω : Ω) :
    natExtend Y j ω = Y ⟨j, hj⟩ ω := by
  simp [natExtend_def, hj]

/-- Evaluation of `natExtend Y j ω` when `k ≤ j`. -/
@[simp, grind =]
theorem natExtend_of_ge {Ω : Type*} {k : ℕ} (Y : Fin k → Ω → ℝ) {j : ℕ} (hj : k ≤ j) (ω : Ω) :
    natExtend Y j ω = 0 := by
  simp [natExtend_def, not_lt.mpr hj]

/-- Nonnegativity of `natExtend Y` when `Y` is pointwise nonnegative. -/
theorem natExtend_nonneg {Ω : Type*} {k : ℕ} {Y : Fin k → Ω → ℝ}
    (hY : ∀ j ω, 0 ≤ Y j ω) (j : ℕ) (ω : Ω) :
    0 ≤ natExtend Y j ω := by
  by_cases hj : j < k
  · simp [hj, hY]
  · simp [not_lt.mp hj]

/-- Measurability of `natExtend Y j` when every `Y r` is measurable. -/
theorem measurable_natExtend {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {Y : Fin k → Ω → ℝ}
    (hY : ∀ r, Measurable (Y r)) (j : ℕ) :
    Measurable (natExtend Y j) := by
  by_cases hj : j < k
  · have heq : natExtend Y j = Y ⟨j, hj⟩ := funext fun ω ↦ natExtend_of_lt Y hj ω
    rw [heq]
    exact hY ⟨j, hj⟩
  · have heq : natExtend Y j = fun _ ↦ 0 := funext fun ω ↦ natExtend_of_ge Y (not_lt.mp hj) ω
    rw [heq]
    exact measurable_const

/-- Strong measurability of `natExtend Y j` with respect to `iidNaturalFiltration (natExtend Y) j`
for every `j ≤ k - 1`. -/
theorem stronglyMeasurable_natExtend_iidNaturalFiltration {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {Y : Fin k → Ω → ℝ} (hY : ∀ r, Measurable (Y r)) {j : ℕ} (hj : j ≤ k - 1) :
    StronglyMeasurable[iidNaturalFiltration (natExtend Y) j] (natExtend Y j) :=
  stronglyMeasurable_iidNaturalFiltration_of_le (fun m _ ↦ measurable_natExtend hY m) hj

/-- Integrability of `natExtend Y j` under `P` when every `Y r` is integrable. -/
theorem integrable_natExtend {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {Y : Fin k → Ω → ℝ}
    {P : Measure Ω} (hY : ∀ r, Integrable (Y r) P) (j : ℕ) :
    Integrable (natExtend Y j) P := by
  by_cases hj : j < k
  · have heq : natExtend Y j = Y ⟨j, hj⟩ := funext fun ω ↦ natExtend_of_lt Y hj ω
    rw [heq]
    exact hY ⟨j, hj⟩
  · have heq : natExtend Y j = fun _ ↦ 0 := funext fun ω ↦ natExtend_of_ge Y (not_lt.mp hj) ω
    rw [heq]
    exact integrable_zero _ _ _

/-- Mutual independence of `Y : Fin k → Ω → ℝ` transfers to its zero-padded extension
`natExtend Y : ℕ → Ω → ℝ`. -/
theorem iIndepFun_natExtend {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {Y : Fin k → Ω → ℝ}
    {P : Measure Ω} (hY : iIndepFun Y P) :
    iIndepFun (natExtend Y) P := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S_lt := S.filter (fun j : ℕ ↦ j < k)
  let S_ge := S.filter (fun j : ℕ ↦ ¬ j < k)
  have hunion : S_lt ∪ S_ge = S := by
    ext j
    simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S_lt S_ge := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
    (Finset.mem_filter.mp hj₂).2 (Finset.mem_filter.mp hj₁).2
  by_cases hex : ∃ j ∈ S_ge, (0 : ℝ) ∉ sets j
  · obtain ⟨j₀, hj₀_ge, hj₀_zero⟩ := hex
    have hj₀_S : j₀ ∈ S := (Finset.mem_filter.mp hj₀_ge).1
    have hj₀_ge_k : k ≤ j₀ := not_lt.mp (Finset.mem_filter.mp hj₀_ge).2
    have hpre0 : natExtend Y j₀ ⁻¹' sets j₀ = ∅ := by
      ext ω
      simp [natExtend_of_ge Y hj₀_ge_k ω, hj₀_zero]
    have hinter0 : (⋂ j ∈ S, natExtend Y j ⁻¹' sets j) = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro ω hω
      have hmem := Set.mem_iInter₂.mp hω j₀ hj₀_S
      rw [hpre0] at hmem
      exact hmem
    rw [hinter0, measure_empty, Finset.prod_eq_zero hj₀_S (by rw [hpre0, measure_empty])]
  · push Not at hex
    have hpre_univ : ∀ j ∈ S_ge, natExtend Y j ⁻¹' sets j = Set.univ := by
      intro j hj
      have hj_ge_k : k ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
      ext ω
      simp [natExtend_of_ge Y hj_ge_k ω, hex j hj]
    let T : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ r.1 ∈ S_lt)
    have hinter_eq : (⋂ j ∈ S, natExtend Y j ⁻¹' sets j) = ⋂ r ∈ T, Y r ⁻¹' sets r.1 := by
      ext ω
      simp only [Set.mem_iInter, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hω r hr
        have hr_S : r.1 ∈ S := (Finset.mem_filter.mp hr).1
        have hmem := hω r.1 hr_S
        rwa [Set.mem_preimage, natExtend_of_lt Y r.2 ω] at hmem
      · intro hω j hj
        by_cases hjk : j < k
        · have hj_lt : j ∈ S_lt := Finset.mem_filter.mpr ⟨hj, hjk⟩
          have hmem := hω ⟨j, hjk⟩ hj_lt
          simpa [natExtend_of_lt Y hjk ω] using hmem
        · have hj_ge : j ∈ S_ge := Finset.mem_filter.mpr ⟨hj, hjk⟩
          rw [hpre_univ j hj_ge]
          trivial
    have hprod_eq : (∏ j ∈ S, P (natExtend Y j ⁻¹' sets j)) =
        ∏ r ∈ T, P (Y r ⁻¹' sets r.1) := by
      rw [← hunion, Finset.prod_union hdisj]
      have hge_one : (∏ j ∈ S_ge, P (natExtend Y j ⁻¹' sets j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by rw [hpre_univ j hj, measure_univ]
      rw [hge_one, mul_one]
      symm
      refine Finset.prod_bij (fun (r : Fin k) _ ↦ r.1) ?_ ?_ ?_ ?_
      · intro r hr
        exact (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h
        exact Fin.ext h
      · intro j hj
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      · intro r _
        have hfun : natExtend Y r.1 = Y r := funext fun ω ↦ natExtend_of_lt Y r.2 ω
        rw [hfun]
    rw [hinter_eq, hprod_eq]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY T
      fun r hr ↦ hsets r.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).1

/-- Identical distribution of `natExtend Y j` with `natExtend Y 0` for `j < k` when `Y` is
identically distributed. -/
theorem identDistrib_natExtend_of_lt {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {Y : Fin k → Ω → ℝ} {P : Measure Ω} (hY : ∀ r₁ r₂, IdentDistrib (Y r₁) (Y r₂) P P)
    {j : ℕ} (hj : j < k) :
    IdentDistrib (natExtend Y j) (natExtend Y 0) P P := by
  have hk_pos : 0 < k := Nat.zero_lt_of_ne_zero (by omega)
  have hj_eq : natExtend Y j = Y ⟨j, hj⟩ := funext fun ω ↦ natExtend_of_lt Y hj ω
  have h0_eq : natExtend Y 0 = Y ⟨0, hk_pos⟩ := funext fun ω ↦ natExtend_of_lt Y hk_pos ω
  rw [hj_eq, h0_eq]
  exact hY ⟨j, hj⟩ ⟨0, hk_pos⟩

/-- The 0-based natural filtration `iidNaturalFiltration (natExtend Y) r.1` coincides with the
1-based filtration `seqFiltration Y (r.1 + 1)` at every index `r : Fin k`. -/
theorem iidNaturalFiltration_natExtend_eq_seqFiltration {Ω : Type*} [m0 : MeasurableSpace Ω]
    {k : ℕ} (Y : Fin k → Ω → ℝ) (r : Fin k) :
    iidNaturalFiltration (natExtend Y) r.1 = seqFiltration Y (r.1 + 1) := by
  rw [iidNaturalFiltration_apply, seqFiltration_apply]
  congr 1
  apply le_antisymm
  · refine iSup₂_le fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt hj r.2
    have heq : natExtend Y j = Y ⟨j, hjk⟩ := funext fun ω ↦ natExtend_of_lt Y hjk ω
    rw [heq]
    exact le_iSup₂_of_le ⟨j, hjk⟩ (Nat.add_le_add_right hj 1) le_rfl
  · refine iSup₂_le fun j hj ↦ ?_
    have hjr : j.1 ≤ r.1 := Nat.le_of_succ_le_succ hj
    have heq : Y j = natExtend Y j.1 := funext fun ω ↦ (natExtend_of_lt Y j.2 ω).symm
    rw [heq]
    exact le_iSup₂_of_le j.1 hjr le_rfl

/-- For `1 ≤ k`, `finMax (natExtend Y) k ω` equals the `Finset.sup'` maximum of `Y` over `Fin k`.
-/
theorem finMax_natExtend_eq_sup' {Ω : Type*} {k : ℕ} (Y : Fin k → Ω → ℝ) (hk : 1 ≤ k) (ω : Ω) :
    finMax (natExtend Y) k ω =
      (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ Y j ω) := by
  have hk_pos : 0 < k := Nat.zero_lt_of_ne_zero (by omega)
  simp only [finMax_def, hk_pos, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [natExtend_of_lt Y hjk ω]
    exact Finset.le_sup' (fun r : Fin k ↦ Y r ω) (Finset.mem_univ ⟨j, hjk⟩)
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    rw [← natExtend_of_lt Y r.2 ω]
    exact Finset.le_sup' (fun j : ℕ ↦ natExtend Y j ω) (Finset.mem_range.mpr r.2)

/-- For an i.i.d. multi-sequence model `IsMultiSeqModel X P` and any schedule `S` observing
sequence `i` at least once, `∫ ω, finMax (natExtend (subseqProcess X S i)) (obsSteps S i).card ω ∂P`
equals `seqMaxReward X P i (obsSteps S i).card`. -/
theorem integral_finMax_natExtend_subseqProcess {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (S : Fin n → Finset (Fin M)) (i : Fin M) (hk : 1 ≤ (obsSteps S i).card) :
    (∫ ω, finMax (natExtend (subseqProcess X S i)) (obsSteps S i).card ω ∂P) =
      seqMaxReward X P i (obsSteps S i).card := by
  have hne : (obsSteps S i).Nonempty := Finset.card_pos.mp hk
  have hfun : (fun ω ↦ finMax (natExtend (subseqProcess X S i)) (obsSteps S i).card ω) =
      fun ω ↦ (obsSteps S i).sup' hne (fun j ↦ X i j ω) := by
    ext ω
    rw [finMax_natExtend_eq_sup' (subseqProcess X S i) hk ω]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun r _ ↦ ?_
      rw [subseqProcess_apply]
      exact Finset.le_sup' (fun j : Fin n ↦ X i j ω) ((obsSteps S i).orderEmbOfFin_mem rfl r)
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hrange : j ∈ Set.range ((obsSteps S i).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin (obsSteps S i) rfl]
        exact hj
      obtain ⟨r, rfl⟩ := hrange
      rw [← subseqProcess_apply X S i r ω]
      exact Finset.le_sup' (fun r' : Fin (obsSteps S i).card ↦ subseqProcess X S i r' ω)
        (Finset.mem_univ r)
  rw [hfun]
  exact integral_sup'_eq_seqMaxReward (hModel.measurable i) (hModel.iIndepFun_seq i)
    (hModel.identDistrib i) hne

/-- Converts a `WithTop ℕ`-valued stopping time `τ` into a `Fin k`-valued random index by clamping
`(τ ω).untopD 0` at `k - 1` (exact whenever `IsAdmissibleStoppingTime ℱ 0 (k - 1) τ`). -/
def finStopOfWithTop {Ω : Type*} {k : ℕ} (hk : 1 ≤ k) (τ : Ω → WithTop ℕ)
    (ω : Ω) : Fin k :=
  ⟨min ((τ ω).untopD 0) (k - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk Nat.zero_lt_one)⟩

/-- Definitional unfolding of `finStopOfWithTop`. -/
theorem finStopOfWithTop_def {Ω : Type*} {k : ℕ} (hk : 1 ≤ k) (τ : Ω → WithTop ℕ) (ω : Ω) :
    finStopOfWithTop hk τ ω =
      ⟨min ((τ ω).untopD 0) (k - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk Nat.zero_lt_one)⟩ := by
  rfl

/-- For any `[0, k - 1]`-admissible stopping time `τ`, the natural-number cast of
`finStopOfWithTop hk τ ω` coincides with `τ ω` for every `ω : Ω`. -/
theorem coe_finStopOfWithTop_eq_of_isAdmissible {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {k : ℕ} (hk : 1 ≤ k) {τ : Ω → WithTop ℕ}
    (hτ : IsAdmissibleStoppingTime ℱ 0 (k - 1) τ) (ω : Ω) :
    ((finStopOfWithTop hk τ ω).1 : WithTop ℕ) = τ ω := by
  have hle : τ ω ≤ ((k - 1 : ℕ) : WithTop ℕ) := hτ.2.2 ω
  rcases eq_top_or_lt_top (τ ω) with htop | hlt
  · rw [htop] at hle
    simp at hle
  · obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    rw [← hm_eq] at hle
    have hm : m ≤ k - 1 := WithTop.coe_le_coe.mp hle
    have huntop : (τ ω).untopD 0 = m := by rw [← hm_eq]; rfl
    simp only [finStopOfWithTop_def, huntop, Nat.min_eq_left hm]
    exact hm_eq

/-- Any `[0, k - 1]`-admissible stopping time `τ` with respect to
`iidNaturalFiltration (natExtend Y)` induces a `Fin k`-valued stopping time
`finStopOfWithTop hk τ` adapted to `seqFiltration Y`. -/
theorem isStoppingTime_finStopOfWithTop {Ω : Type*} [m0 : MeasurableSpace Ω] {k : ℕ}
    (hk : 1 ≤ k) (Y : Fin k → Ω → ℝ) {τ : Ω → WithTop ℕ}
    (hτ : IsAdmissibleStoppingTime (iidNaturalFiltration (natExtend Y)) 0 (k - 1) τ) :
    IsStoppingTime (seqFiltration Y) (stoppingTimeOfFin (finStopOfWithTop hk τ)) := by
  rw [isStoppingTime_stoppingTimeOfFin_iff]
  intro r
  have heq_set : {ω : Ω | finStopOfWithTop hk τ ω = r} = {ω : Ω | τ ω = (r.1 : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.ext_iff]
    rw [← coe_finStopOfWithTop_eq_of_isAdmissible hk hτ ω]
    exact WithTop.coe_inj.symm
  rw [heq_set, ← iidNaturalFiltration_natExtend_eq_seqFiltration Y r]
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
  · have hzero : {ω : Ω | τ ω = (r.1 : WithTop ℕ)} = {ω : Ω | τ ω ≤ (r.1 : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hr0, Nat.cast_zero]
      exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (hτ.2.1 ω)⟩
    rw [hzero]
    exact hτ.1 r.1
  · have hdiff : {ω : Ω | τ ω = (r.1 : WithTop ℕ)} =
        {ω : Ω | τ ω ≤ (r.1 : WithTop ℕ)} \
          {ω : Ω | τ ω ≤ ((r.1 - 1 : ℕ) : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      rcases eq_top_or_lt_top (τ ω) with htop | hlt
      · simp [htop]
      · obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
        have hm_cast : (m : WithTop ℕ) = τ ω := hm_eq
        rw [← hm_cast]
        simp only [← ENat.some_eq_natCast, WithTop.coe_inj, WithTop.coe_le_coe]
        omega
    rw [hdiff]
    exact (hτ.1 r.1).diff
      ((iidNaturalFiltration (natExtend Y)).mono (Nat.sub_le r.1 1) _ (hτ.1 (r.1 - 1)))

/-- Pointwise identity `Y (finStopOfWithTop hk τ ω) ω = stoppedValue (natExtend Y) τ ω` for any
`[0, k - 1]`-admissible stopping time `τ`. -/
theorem eval_finStopOfWithTop_eq_stoppedValue {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {k : ℕ} (hk : 1 ≤ k) (Y : Fin k → Ω → ℝ) {τ : Ω → WithTop ℕ}
    (hτ : IsAdmissibleStoppingTime ℱ 0 (k - 1) τ) (ω : Ω) :
    Y (finStopOfWithTop hk τ ω) ω = stoppedValue (natExtend Y) τ ω := by
  have htau : τ ω = WithTop.some (finStopOfWithTop hk τ ω).1 :=
    (coe_finStopOfWithTop_eq_of_isAdmissible hk hτ ω).symm
  rw [MeasureTheory.stoppedValue_of_eq htau, natExtend_of_lt Y (finStopOfWithTop hk τ ω).2 ω]

/-- Single-sequence i.i.d. prophet inequality: for any sequence `i : Fin M` of length `n ≥ 1` in
`IsMultiSeqModel X P`, there exists a `seqFiltration (X i)`-stopping time `τ : Ω → Fin n`
achieving expected reward at least `(149 / 200) * seqMaxReward X P i n`, and hence
`(149 / 200) * seqMaxReward X P i n` is at most the supremum expected reward over all
`seqFiltration (X i)`-stopping times. -/
theorem exists_singleSeq_optStopping_ge {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hn : 1 ≤ n) (i : Fin M) :
    ∃ τ : Ω → Fin n,
      IsStoppingTime (seqFiltration (X i)) (stoppingTimeOfFin τ) ∧
        iidProphetRatio * seqMaxReward X P i n ≤ ∫ ω, X i (τ ω) ω ∂P ∧
        iidProphetRatio * seqMaxReward X P i n ≤
          sSup {v : ℝ | ∃ σ : Ω → Fin n,
            IsStoppingTime (seqFiltration (X i)) (stoppingTimeOfFin σ) ∧
              v = ∫ ω, X i (σ ω) ω ∂P} := by
  let _ : IsProbabilityMeasure P := hModel.isProbabilityMeasure
  let Y := X i
  let τ₀ :=
    firstOptimalStoppingTime (natExtend Y) (iidNaturalFiltration (natExtend Y)) P (n - 1) 0
  have hτ₀_adm :
      IsAdmissibleStoppingTime (iidNaturalFiltration (natExtend Y)) 0 (n - 1) τ₀ :=
    isAdmissibleStoppingTime_firstOptimalStoppingTime (Nat.zero_le _) fun _ hj ↦
      stronglyMeasurable_natExtend_iidNaturalFiltration (hModel.measurable i) hj
  let τ := finStopOfWithTop hn τ₀
  have hτ_stop : IsStoppingTime (seqFiltration Y) (stoppingTimeOfFin τ) :=
    isStoppingTime_finStopOfWithTop hn Y hτ₀_adm
  have hpi := (iid_prophet_inequality (X := natExtend Y) (P := P) hn
    (fun j _ ω ↦ natExtend_nonneg (fun r ω' ↦ hModel.nonneg i r ω') j ω)
    (fun j _ ↦ measurable_natExtend (hModel.measurable i) j)
    (fun j _ ↦ integrable_natExtend (hModel.integrable i) j)
    (iIndepFun_natExtend (hModel.iIndepFun_seq i))
    (fun j hj ↦ identDistrib_natExtend_of_lt (hModel.identDistrib i) hj)).2
  have hmax_eq : (∫ ω, finMax (natExtend Y) n ω ∂P) = seqMaxReward X P i n := by
    rw [seqMaxReward_eq_integral_sup' X P i hn (Nat.zero_lt_of_ne_zero (by omega))]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    rw [finMax_natExtend_eq_sup' Y hn ω]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact Finset.le_sup' (fun r : Fin n ↦ X i r ω)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, j.2⟩)
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact Finset.le_sup' (fun r : Fin n ↦ Y r ω) (Finset.mem_univ j)
  have heval : ∀ ω, stoppedValue (natExtend Y) τ₀ ω = X i (τ ω) ω := fun ω ↦
    (eval_finStopOfWithTop_eq_stoppedValue hn Y hτ₀_adm ω).symm
  have hrew : iidProphetRatio * seqMaxReward X P i n ≤ ∫ ω, X i (τ ω) ω ∂P := by
    rw [← hmax_eq]
    exact hpi.trans_eq (integral_congr_ae (ae_of_all _ heval))
  have hbdd :
      BddAbove {v : ℝ | ∃ σ : Ω → Fin n,
        IsStoppingTime (seqFiltration (X i)) (stoppingTimeOfFin σ) ∧
          v = ∫ ω, X i (σ ω) ω ∂P} := by
    refine ⟨∑ m : Fin n, ∫ ω, X i m ω ∂P, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    have hσ_meas : Measurable σ := measurable_of_isStoppingTime_stoppingTimeOfFin hσ
    rw [← integral_finsetSum Finset.univ fun m _ ↦ hModel.integrable i m]
    refine integral_mono (integrable_eval_stop (hModel.integrable i) hσ_meas)
      (integrable_finsetSum Finset.univ fun m _ ↦ hModel.integrable i m) fun ω ↦ ?_
    exact Finset.single_le_sum (fun m _ ↦ hModel.nonneg i m ω) (Finset.mem_univ (σ ω))
  exact ⟨τ, hτ_stop, hrew, hrew.trans (le_csSup hbdd ⟨τ, hτ_stop, rfl⟩)⟩

/-! ### 2. Decoupled Single-DP and PI-Thresholding Stopping Policies -/

/-- For every feasible budget `c ∈ BudgetSet M n K` and sequence `i`, `roundRobinSchedule K c`
observes sequence `i` at least once. -/
theorem one_le_card_obsSteps_roundRobin {M n K : ℕ} {c : Fin M → ℕ}
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    1 ≤ (obsSteps (roundRobinSchedule (n := n) K c) i).card := by
  rw [obsSteps_def, card_filter_mem_roundRobinSchedule_of_mem_budgetSet hc i]
  exact (hc.1 i).1

/-- Single-sequence dynamic-programming (Snell-envelope) stopping rule on the observed subsequence
of sequence `i` under `roundRobinSchedule (n := n) K c` for `c ∈ BudgetSet M n K`. -/
noncomputable def decoupledSingleDpSubseqStop {Ω : Type*} [MeasurableSpace Ω]
    {M n : ℕ} (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    Ω → Fin (obsSteps (roundRobinSchedule (n := n) K c) i).card :=
  let Y := subseqProcess X (roundRobinSchedule (n := n) K c) i
  let k := (obsSteps (roundRobinSchedule (n := n) K c) i).card
  finStopOfWithTop (one_le_card_obsSteps_roundRobin hc i)
    (firstOptimalStoppingTime (natExtend Y) (iidNaturalFiltration (natExtend Y)) P (k - 1) 0)

/-- Definitional unfolding of `decoupledSingleDpSubseqStop`. -/
theorem decoupledSingleDpSubseqStop_def {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    decoupledSingleDpSubseqStop X P K c hc i =
      let Y := subseqProcess X (roundRobinSchedule (n := n) K c) i
      let k := (obsSteps (roundRobinSchedule (n := n) K c) i).card
      finStopOfWithTop (one_le_card_obsSteps_roundRobin hc i)
        (firstOptimalStoppingTime (natExtend Y)
          (iidNaturalFiltration (natExtend Y)) P (k - 1) 0) := by
  rfl

/-- Single-sequence Prophet-Inequality quantile threshold stopping rule (Correa et al. 2017,
Corollary 4.7) on the observed subsequence of sequence `i` under `roundRobinSchedule (n := n) K c`
for `c ∈ BudgetSet M n K`. -/
noncomputable def decoupledPiThresholdSubseqStop {Ω : Type*} [MeasurableSpace Ω]
    {M n : ℕ} (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    Ω → Fin (obsSteps (roundRobinSchedule (n := n) K c) i).card :=
  let Y := subseqProcess X (roundRobinSchedule (n := n) K c) i
  let k := (obsSteps (roundRobinSchedule (n := n) K c) i).card
  finStopOfWithTop (one_le_card_obsSteps_roundRobin hc i)
    (firstExceedanceTime (natExtend Y) k (iidQuantileThreshold P (natExtend Y 0) k))

/-- Definitional unfolding of `decoupledPiThresholdSubseqStop`. -/
theorem decoupledPiThresholdSubseqStop_def {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    decoupledPiThresholdSubseqStop X P K c hc i =
      let Y := subseqProcess X (roundRobinSchedule (n := n) K c) i
      let k := (obsSteps (roundRobinSchedule (n := n) K c) i).card
      finStopOfWithTop (one_le_card_obsSteps_roundRobin hc i)
        (firstExceedanceTime (natExtend Y) k (iidQuantileThreshold P (natExtend Y 0) k)) := by
  rfl

/-- Joint stopping rule `Fin M → Ω → Fin n` lifting `decoupledSingleDpSubseqStop` along
`roundRobinSchedule (n := n) K c`. -/
noncomputable def decoupledSingleDpStop {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) (ω : Ω) : Fin n :=
  (obsSteps (roundRobinSchedule (n := n) K c) i).orderEmbOfFin rfl
    (decoupledSingleDpSubseqStop X P K c hc i ω)

/-- Definitional unfolding of `decoupledSingleDpStop`. -/
theorem decoupledSingleDpStop_def {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    decoupledSingleDpStop X P K c hc i = fun ω ↦
      (obsSteps (roundRobinSchedule (n := n) K c) i).orderEmbOfFin rfl
        (decoupledSingleDpSubseqStop X P K c hc i ω) := by
  rfl

/-- Evaluation of `decoupledSingleDpStop`. -/
@[simp, grind =]
theorem decoupledSingleDpStop_apply {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) (ω : Ω) :
    decoupledSingleDpStop X P K c hc i ω =
      (obsSteps (roundRobinSchedule (n := n) K c) i).orderEmbOfFin rfl
        (decoupledSingleDpSubseqStop X P K c hc i ω) := by
  rfl

/-- Joint stopping rule `Fin M → Ω → Fin n` lifting `decoupledPiThresholdSubseqStop` along
`roundRobinSchedule (n := n) K c`. -/
noncomputable def decoupledPiThresholdStop {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) (ω : Ω) : Fin n :=
  (obsSteps (roundRobinSchedule (n := n) K c) i).orderEmbOfFin rfl
    (decoupledPiThresholdSubseqStop X P K c hc i ω)

/-- Definitional unfolding of `decoupledPiThresholdStop`. -/
theorem decoupledPiThresholdStop_def {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    decoupledPiThresholdStop X P K c hc i = fun ω ↦
      (obsSteps (roundRobinSchedule (n := n) K c) i).orderEmbOfFin rfl
        (decoupledPiThresholdSubseqStop X P K c hc i ω) := by
  rfl

/-- Evaluation of `decoupledPiThresholdStop`. -/
@[simp, grind =]
theorem decoupledPiThresholdStop_apply {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω) (K : ℕ) (c : Fin M → ℕ)
    (hc : c ∈ BudgetSet M n K) (i : Fin M) (ω : Ω) :
    decoupledPiThresholdStop X P K c hc i ω =
      (obsSteps (roundRobinSchedule (n := n) K c) i).orderEmbOfFin rfl
        (decoupledPiThresholdSubseqStop X P K c hc i ω) := by
  rfl

private theorem measurable_subseqProcess {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} (hX : ∀ i m, Measurable (X i m))
    (S : Fin n → Finset (Fin M)) (i : Fin M) (r : Fin (obsSteps S i).card) :
    Measurable (subseqProcess X S i r) :=
  hX i ((obsSteps S i).orderEmbOfFin rfl r)

private theorem isAdmissible_firstOptimalStoppingTime_subseq {Ω : Type*} [MeasurableSpace Ω]
    {M n : ℕ} {X : Fin M → Fin n → Ω → ℝ} (hX : ∀ i m, Measurable (X i m))
    (P : Measure Ω) (S : Fin n → Finset (Fin M)) (i : Fin M) :
    let Y := subseqProcess X S i
    let k := (obsSteps S i).card
    IsAdmissibleStoppingTime (iidNaturalFiltration (natExtend Y)) 0 (k - 1)
      (firstOptimalStoppingTime (natExtend Y) (iidNaturalFiltration (natExtend Y)) P (k - 1) 0) :=
  isAdmissibleStoppingTime_firstOptimalStoppingTime (Nat.zero_le _) fun _ hj ↦
    stronglyMeasurable_natExtend_iidNaturalFiltration (measurable_subseqProcess hX S i) hj

private theorem isAdmissible_firstExceedanceTime_quantile_subseq {Ω : Type*} [MeasurableSpace Ω]
    {M n : ℕ} {X : Fin M → Fin n → Ω → ℝ} (hX : ∀ i m, Measurable (X i m))
    (P : Measure Ω) (S : Fin n → Finset (Fin M)) (i : Fin M) :
    let Y := subseqProcess X S i
    let k := (obsSteps S i).card
    IsAdmissibleStoppingTime (iidNaturalFiltration (natExtend Y)) 0 (k - 1)
      (firstExceedanceTime (natExtend Y) k (iidQuantileThreshold P (natExtend Y 0) k)) :=
  isAdmissibleStoppingTime_firstExceedanceTime
    (fun j _ ↦ measurable_natExtend (measurable_subseqProcess hX S i) j) _

private theorem nullSingleton_map_natExtend_subseqProcess {Ω : Type*} [MeasurableSpace Ω]
    {M n : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω}
    (hNoAtom : ∀ (i : Fin M) (m : Fin n), NullSingletonClass (P.map (X i m)))
    (S : Fin n → Finset (Fin M)) (i : Fin M) (hk : 1 ≤ (obsSteps S i).card) :
    NullSingletonClass (P.map (natExtend (subseqProcess X S i) 0)) := by
  have heq : natExtend (subseqProcess X S i) 0 =
      X i ((obsSteps S i).orderEmbOfFin rfl ⟨0, hk⟩) := by
    ext ω
    rw [natExtend_of_lt _ hk ω, subseqProcess_apply]
  rw [heq]
  exact hNoAtom i _

/-- The decoupled Single-DP policy `(decoupledSamplingRule n K c, decoupledSingleDpStop ...)` is
an admissible joint policy in `IsAdmissiblePolicy X _ _ K` and attains the sum of expected
Snell-envelope optimal stopped rewards across all `M` subsequences. -/
theorem isAdmissiblePolicy_decoupledSingleDp {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} (hX : ∀ i m, Measurable (X i m))
    (P : Measure Ω) {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K) :
    IsAdmissiblePolicy X (decoupledSamplingRule n K c)
        (decoupledSingleDpStop X P K c hc) K ∧
      policyReward X P (decoupledSingleDpStop X P K c hc) =
        ∑ i : Fin M,
          let Y := subseqProcess X (roundRobinSchedule (n := n) K c) i
          let k := (obsSteps (roundRobinSchedule (n := n) K c) i).card
          ∫ ω, stoppedValue (natExtend Y)
            (firstOptimalStoppingTime (natExtend Y) (iidNaturalFiltration (natExtend Y))
              P (k - 1) 0) ω ∂P := by
  have hlift := isAdmissiblePolicy_constSamplingRule_lift (X := X)
    (card_roundRobinSchedule_of_mem_budgetSet hc)
    (decoupledSingleDpSubseqStop X P K c hc)
    fun i ↦ isStoppingTime_finStopOfWithTop (one_le_card_obsSteps_roundRobin hc i)
      (subseqProcess X (roundRobinSchedule (n := n) K c) i)
      (isAdmissible_firstOptimalStoppingTime_subseq hX P (roundRobinSchedule (n := n) K c) i)
  refine ⟨hlift.1, (hlift.2 P).trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact eval_finStopOfWithTop_eq_stoppedValue (one_le_card_obsSteps_roundRobin hc i)
    (subseqProcess X (roundRobinSchedule (n := n) K c) i)
    (isAdmissible_firstOptimalStoppingTime_subseq hX P (roundRobinSchedule (n := n) K c) i) ω

/-- The decoupled PI-thresholding policy
`(decoupledSamplingRule n K c, decoupledPiThresholdStop ...)` using Correa et al. (2017)
Corollary 4.7 quantile thresholds is an admissible joint policy in `IsAdmissiblePolicy X _ _ K`
and attains the sum of expected quantile-threshold stopped rewards across all `M` subsequences. -/
theorem isAdmissiblePolicy_decoupledPiThreshold {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} (hX : ∀ i m, Measurable (X i m))
    (P : Measure Ω) {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K) :
    IsAdmissiblePolicy X (decoupledSamplingRule n K c)
        (decoupledPiThresholdStop X P K c hc) K ∧
      policyReward X P (decoupledPiThresholdStop X P K c hc) =
        ∑ i : Fin M,
          let Y := subseqProcess X (roundRobinSchedule (n := n) K c) i
          let k := (obsSteps (roundRobinSchedule (n := n) K c) i).card
          ∫ ω, stoppedValue (natExtend Y)
            (firstExceedanceTime (natExtend Y) k
              (iidQuantileThreshold P (natExtend Y 0) k)) ω ∂P := by
  have hlift := isAdmissiblePolicy_constSamplingRule_lift (X := X)
    (card_roundRobinSchedule_of_mem_budgetSet hc)
    (decoupledPiThresholdSubseqStop X P K c hc)
    fun i ↦ isStoppingTime_finStopOfWithTop (one_le_card_obsSteps_roundRobin hc i)
      (subseqProcess X (roundRobinSchedule (n := n) K c) i)
      (isAdmissible_firstExceedanceTime_quantile_subseq hX P
        (roundRobinSchedule (n := n) K c) i)
  refine ⟨hlift.1, (hlift.2 P).trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact eval_finStopOfWithTop_eq_stoppedValue (one_le_card_obsSteps_roundRobin hc i)
    (subseqProcess X (roundRobinSchedule (n := n) K c) i)
    (isAdmissible_firstExceedanceTime_quantile_subseq hX P
      (roundRobinSchedule (n := n) K c) i) ω

/-- Per-sequence `149 / 200 = 0.745` lower bound for the decoupled Single-DP stopping policy on any
budget `c ∈ BudgetSet M n K`. -/
theorem iidProphetRatio_mul_seqMaxReward_le_decoupledSingleDp {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    iidProphetRatio * seqMaxReward X P i (c i) ≤
      ∫ ω, X i (decoupledSingleDpStop X P K c hc i ω) ω ∂P := by
  let _ : IsProbabilityMeasure P := hModel.isProbabilityMeasure
  let S := roundRobinSchedule (n := n) K c
  let Y := subseqProcess X S i
  let k := (obsSteps S i).card
  have hk_eq : (obsSteps S i).card = c i := by
    simpa [obsSteps_def, S] using card_filter_mem_roundRobinSchedule_of_mem_budgetSet hc i
  have hk_pos : 1 ≤ k := one_le_card_obsSteps_roundRobin hc i
  have hpi := (iid_prophet_inequality (X := natExtend Y) (P := P) hk_pos
    (fun j _ ω ↦ natExtend_nonneg (fun r ω' ↦ hModel.nonneg i _ ω') j ω)
    (fun j _ ↦ measurable_natExtend (measurable_subseqProcess hModel.measurable S i) j)
    (fun j _ ↦ integrable_natExtend (fun r ↦ hModel.integrable i _) j)
    (iIndepFun_natExtend (iIndepFun_subseqProcess S (hModel.iIndepFun_seq i)))
    (fun j hj ↦ identDistrib_natExtend_of_lt
      (identDistrib_subseqProcess S (hModel.identDistrib i)) hj)).2
  rw [integral_finMax_natExtend_subseqProcess hModel S i hk_pos] at hpi
  have heval : ∀ ω,
      stoppedValue (natExtend Y)
        (firstOptimalStoppingTime (natExtend Y) (iidNaturalFiltration (natExtend Y))
          P (k - 1) 0) ω =
      X i (decoupledSingleDpStop X P K c hc i ω) ω := fun ω ↦
    (eval_finStopOfWithTop_eq_stoppedValue hk_pos Y
      (isAdmissible_firstOptimalStoppingTime_subseq hModel.measurable P S i) ω).symm
  rw [← hk_eq]
  exact hpi.trans_eq (integral_congr_ae (ae_of_all _ heval))

/-- Per-sequence `149 / 200 = 0.745` lower bound for the decoupled quantile-based PI-thresholding
stopping policy on any budget `c ∈ BudgetSet M n K` under atomless marginal laws. -/
theorem iidProphetRatio_mul_seqMaxReward_le_decoupledPiThreshold {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hNoAtom : ∀ (i : Fin M) (m : Fin n), NullSingletonClass (P.map (X i m)))
    {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    iidProphetRatio * seqMaxReward X P i (c i) ≤
      ∫ ω, X i (decoupledPiThresholdStop X P K c hc i ω) ω ∂P := by
  let _ : IsProbabilityMeasure P := hModel.isProbabilityMeasure
  let S := roundRobinSchedule (n := n) K c
  let Y := subseqProcess X S i
  let k := (obsSteps S i).card
  have hk_eq : (obsSteps S i).card = c i := by
    simpa [obsSteps_def, S] using card_filter_mem_roundRobinSchedule_of_mem_budgetSet hc i
  have hk_pos : 1 ≤ k := one_le_card_obsSteps_roundRobin hc i
  let _ : NullSingletonClass (P.map (natExtend Y 0)) :=
    nullSingleton_map_natExtend_subseqProcess hNoAtom S i hk_pos
  have hpi := iid_prophet_inequality_quantile_threshold (X := natExtend Y) (P := P) hk_pos
    (fun j _ ω ↦ natExtend_nonneg (fun r ω' ↦ hModel.nonneg i _ ω') j ω)
    (fun j _ ↦ measurable_natExtend (measurable_subseqProcess hModel.measurable S i) j)
    (fun j _ ↦ integrable_natExtend (fun r ↦ hModel.integrable i _) j)
    (iIndepFun_natExtend (iIndepFun_subseqProcess S (hModel.iIndepFun_seq i)))
    (fun j hj ↦ identDistrib_natExtend_of_lt
      (identDistrib_subseqProcess S (hModel.identDistrib i)) hj)
  rw [integral_finMax_natExtend_subseqProcess hModel S i hk_pos] at hpi
  have heval : ∀ ω,
      stoppedValue (natExtend Y)
        (firstExceedanceTime (natExtend Y) k (iidQuantileThreshold P (natExtend Y 0) k)) ω =
      X i (decoupledPiThresholdStop X P K c hc i ω) ω := fun ω ↦
    (eval_finStopOfWithTop_eq_stoppedValue hk_pos Y
      (isAdmissible_firstExceedanceTime_quantile_subseq hModel.measurable P S i) ω).symm
  rw [← hk_eq]
  exact hpi.trans_eq (integral_congr_ae (ae_of_all _ heval))

/-! ### 3. Decoupled Approximation Lower Bound (`Eq. (8)`) -/

/-- Whenever `K ≤ M` and `M ≤ K * n`, choosing an optimal budget `c* ∈ BudgetSet M n K` attaining
`decoupledMaxSum X P K` produces an admissible decoupled Single-DP joint policy achieving
expected reward at least `(149 / 200) * decoupledMaxSum X P K`. -/
theorem exists_decoupledSingleDpPolicy_ge {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    ∃ (c : Fin M → ℕ) (hc : c ∈ BudgetSet M n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledSingleDpStop X P K c hc) K ∧
        iidProphetRatio * decoupledMaxSum X P K ≤
          policyReward X P (decoupledSingleDpStop X P K c hc) := by
  have hB : (BudgetSet M n K).Nonempty :=
    (budgetSet_nonempty_iff M n K).mpr ⟨hMKn, Nat.mul_le_mul_right n hKM⟩
  obtain ⟨c, hc, hc_opt⟩ := exists_mem_budgetSet_eq_decoupledMaxSum X P hB
  refine ⟨c, hc, (isAdmissiblePolicy_decoupledSingleDp hModel.measurable P hc).1, ?_⟩
  rw [← hc_opt, Finset.mul_sum, policyReward_def]
  exact Finset.sum_le_sum fun i _ ↦
    iidProphetRatio_mul_seqMaxReward_le_decoupledSingleDp hModel hc i

/-- Whenever `K ≤ M` and `M ≤ K * n`, choosing an optimal budget `c* ∈ BudgetSet M n K` attaining
`decoupledMaxSum X P K` produces an admissible decoupled quantile-based PI-thresholding joint
policy achieving expected reward at least `(149 / 200) * decoupledMaxSum X P K` under atomless
marginal laws. -/
theorem exists_decoupledPiThresholdPolicy_ge {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hNoAtom : ∀ (i : Fin M) (m : Fin n), NullSingletonClass (P.map (X i m)))
    (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    ∃ (c : Fin M → ℕ) (hc : c ∈ BudgetSet M n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledPiThresholdStop X P K c hc) K ∧
        iidProphetRatio * decoupledMaxSum X P K ≤
          policyReward X P (decoupledPiThresholdStop X P K c hc) := by
  have hB : (BudgetSet M n K).Nonempty :=
    (budgetSet_nonempty_iff M n K).mpr ⟨hMKn, Nat.mul_le_mul_right n hKM⟩
  obtain ⟨c, hc, hc_opt⟩ := exists_mem_budgetSet_eq_decoupledMaxSum X P hB
  refine ⟨c, hc, (isAdmissiblePolicy_decoupledPiThreshold hModel.measurable P hc).1, ?_⟩
  rw [← hc_opt, Finset.mul_sum, policyReward_def]
  exact Finset.sum_le_sum fun i _ ↦
    iidProphetRatio_mul_seqMaxReward_le_decoupledPiThreshold hModel hNoAtom hc i

/-- Decoupled approximation lower bound: whenever `K ≤ M` and `M ≤ K * n`,
`(149 / 200) * decoupledMaxSum X P K ≤ jointOptValue X P K`. -/
theorem iidProphetRatio_mul_decoupledMaxSum_le_jointOptValue {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    iidProphetRatio * decoupledMaxSum X P K ≤ jointOptValue X P K := by
  obtain ⟨c, hc, hpol, hrew⟩ := exists_decoupledSingleDpPolicy_ge hModel hKM hMKn
  exact hrew.trans (le_jointOptValue hModel.nonneg hModel.integrable hpol)

/-! ### 4. Deterministic-Schedule Upper Bound and Approximation Ratio -/

/-- Under any deterministic schedule `S : Fin n → Finset (Fin M)` of per-step cardinality `K`,
every admissible stopping tuple `T` achieves expected total reward at most `decoupledMaxSum X P K`.
This gives the deterministic-schedule scope under which the decoupled maximum sum bounds every
admissible policy (cf. `Papers/arxiv_2402_02059/Errata.lean`, `ErrataAdaptive.lean`, and
`ErrataRatio.lean` for adaptive counterexamples exceeding `decoupledMaxSum X P K`). -/
theorem policyReward_le_decoupledMaxSum_of_constSamplingRule {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {S : Fin n → Finset (Fin M)} {T : Fin M → Ω → Fin n}
    (hpol : IsAdmissiblePolicy X (constSamplingRule S) T K) :
    policyReward X P T ≤ decoupledMaxSum X P K := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    have hobs_mem : ∀ (i : Fin M) (ω : Ω), T i ω ∈ obsSteps S i := fun i ω ↦ by
      have hi : i ∈ S (T i ω) := by simpa [constSamplingRule_apply] using hpol.mem_obs i ω
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hne : ∀ i : Fin M, (obsSteps S i).Nonempty := fun i ↦ ⟨T i ω₀, hobs_mem i ω₀⟩
    let c₀ : Fin M → ℕ := fun i ↦ (obsSteps S i).card
    have hc₀_mem : c₀ ∈ BudgetSet M n K := by
      refine ⟨fun i ↦ ⟨Finset.card_pos.mpr (hne i), ?_⟩, ?_⟩
      · exact (Finset.card_le_univ _).trans_eq (by simp)
      · have htot : ∀ i : Fin M, totalObsCount (constSamplingRule S) i ω₀ = c₀ i := fun i ↦ by
          simp only [totalObsCount_def, obsSteps_def, constSamplingRule_apply, c₀]
          rfl
        simpa [htot] using hpol.samplingConstraint.sum_totalObsCount ω₀
    have hseq_le : ∀ i : Fin M,
        (∫ ω, X i (T i ω) ω ∂P) ≤ seqMaxReward X P i (c₀ i) := by
      intro i
      rw [← integral_sup'_eq_seqMaxReward (hModel.measurable i) (hModel.iIndepFun_seq i)
        (hModel.identDistrib i) (hne i)]
      have hint_sup : Integrable (fun ω ↦ (obsSteps S i).sup' (hne i) (fun j ↦ X i j ω)) P := by
        have hsup_eq : (fun ω ↦ (obsSteps S i).sup' (hne i) (fun j ↦ X i j ω)) =
            (obsSteps S i).sup' (hne i) (X i) := by
          ext ω; simp [Finset.sup'_apply]
        rw [hsup_eq]
        exact Finset.sup'_induction (hne i) (X i) (p := fun g ↦ Integrable g P)
          (fun _ hg₁ _ hg₂ ↦ hg₁.sup hg₂) fun j _ ↦ hModel.integrable i j
      exact integral_mono (hpol.integrable_eval (hModel.integrable i)) hint_sup fun ω ↦
        Finset.le_sup' (fun j : Fin n ↦ X i j ω) (hobs_mem i ω)
    rw [policyReward_def]
    exact (Finset.sum_le_sum fun i _ ↦ hseq_le i).trans
      (sum_seqMaxReward_le_decoupledMaxSum X P hc₀_mem)
  · have hemp : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have hrew : policyReward X P T = 0 := by
      rw [policyReward_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact integral_of_isEmpty
    rw [hrew]
    exact decoupledMaxSum_nonneg P K hModel.nonneg

/-- Deterministic-schedule Single-DP approximation ratio: for any `K ≤ M` and `M ≤ K * n`, the
decoupled Single-DP policy achieves at least `149 / 200 = 0.745` of the expected reward of every
policy using a deterministic sampling schedule. -/
theorem decoupling_approx_ratio_singleDp_of_constSamplingRule {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hKM : K ≤ M) (hMKn : M ≤ K * n) {S : Fin n → Finset (Fin M)} {T : Fin M → Ω → Fin n}
    (hpol : IsAdmissiblePolicy X (constSamplingRule S) T K) :
    ∃ (c : Fin M → ℕ) (hc : c ∈ BudgetSet M n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledSingleDpStop X P K c hc) K ∧
        iidProphetRatio * policyReward X P T ≤
          policyReward X P (decoupledSingleDpStop X P K c hc) := by
  obtain ⟨c, hc, hdec_pol, hdec_ge⟩ := exists_decoupledSingleDpPolicy_ge hModel hKM hMKn
  refine ⟨c, hc, hdec_pol, ?_⟩
  have hup := policyReward_le_decoupledMaxSum_of_constSamplingRule hModel hpol
  exact (mul_le_mul_of_nonneg_left hup iidProphetRatio_pos.le).trans hdec_ge

/-- Deterministic-schedule PI-thresholding approximation ratio: for any `K ≤ M` and `M ≤ K * n`,
the decoupled quantile-based PI-thresholding policy achieves at least `149 / 200 = 0.745` of the
expected reward of every policy using a deterministic sampling schedule under atomless marginal
laws. -/
theorem decoupling_approx_ratio_piThreshold_of_constSamplingRule {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hNoAtom : ∀ (i : Fin M) (m : Fin n), NullSingletonClass (P.map (X i m)))
    (hKM : K ≤ M) (hMKn : M ≤ K * n) {S : Fin n → Finset (Fin M)} {T : Fin M → Ω → Fin n}
    (hpol : IsAdmissiblePolicy X (constSamplingRule S) T K) :
    ∃ (c : Fin M → ℕ) (hc : c ∈ BudgetSet M n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledPiThresholdStop X P K c hc) K ∧
        iidProphetRatio * policyReward X P T ≤
          policyReward X P (decoupledPiThresholdStop X P K c hc) := by
  obtain ⟨c, hc, hdec_pol, hdec_ge⟩ :=
    exists_decoupledPiThresholdPolicy_ge hModel hNoAtom hKM hMKn
  refine ⟨c, hc, hdec_pol, ?_⟩
  have hup := policyReward_le_decoupledMaxSum_of_constSamplingRule hModel hpol
  exact (mul_le_mul_of_nonneg_left hup iidProphetRatio_pos.le).trans hdec_ge

private lemma sSup_constSamplingRule_le_decoupledMaxSum {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {S₀ : Fin n → Finset (Fin M)} {T₀ : Fin M → Ω → Fin n}
    (hpol₀ : IsAdmissiblePolicy X (constSamplingRule S₀) T₀ K) :
    sSup {v : ℝ | ∃ (S : Fin n → Finset (Fin M)) (T : Fin M → Ω → Fin n),
      IsAdmissiblePolicy X (constSamplingRule S) T K ∧ v = policyReward X P T} ≤
      decoupledMaxSum X P K := by
  refine csSup_le ⟨policyReward X P T₀, S₀, T₀, hpol₀, rfl⟩ ?_
  rintro _ ⟨S, T, hpol, rfl⟩
  exact policyReward_le_decoupledMaxSum_of_constSamplingRule hModel hpol

/-- Supremum deterministic-schedule Single-DP approximation ratio: for any `K ≤ M` and `M ≤ K * n`,
the decoupled Single-DP policy achieves at least `149 / 200 = 0.745` of the supremum expected
reward over all policies using a deterministic sampling schedule. -/
theorem decoupling_approx_ratio_singleDp_sup_of_constSamplingRule {Ω : Type*}
    [MeasurableSpace Ω] {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω}
    (hModel : IsMultiSeqModel X P) (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    ∃ (c : Fin M → ℕ) (hc : c ∈ BudgetSet M n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledSingleDpStop X P K c hc) K ∧
        iidProphetRatio *
            sSup {v : ℝ | ∃ (S : Fin n → Finset (Fin M)) (T : Fin M → Ω → Fin n),
              IsAdmissiblePolicy X (constSamplingRule S) T K ∧ v = policyReward X P T} ≤
          policyReward X P (decoupledSingleDpStop X P K c hc) := by
  obtain ⟨c, hc, hdec_pol, hdec_ge⟩ := exists_decoupledSingleDpPolicy_ge hModel hKM hMKn
  refine ⟨c, hc, hdec_pol, ?_⟩
  have hsup_le :=
    sSup_constSamplingRule_le_decoupledMaxSum hModel (S₀ := roundRobinSchedule K c) hdec_pol
  exact (mul_le_mul_of_nonneg_left hsup_le iidProphetRatio_pos.le).trans hdec_ge

/-- Supremum deterministic-schedule PI-thresholding approximation ratio: for any `K ≤ M` and
`M ≤ K * n`, the decoupled quantile-based PI-thresholding policy achieves at least
`149 / 200 = 0.745` of the supremum expected reward over all policies using a deterministic
sampling schedule under atomless marginal laws. -/
theorem decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule {Ω : Type*}
    [MeasurableSpace Ω] {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω}
    (hModel : IsMultiSeqModel X P)
    (hNoAtom : ∀ (i : Fin M) (m : Fin n), NullSingletonClass (P.map (X i m)))
    (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    ∃ (c : Fin M → ℕ) (hc : c ∈ BudgetSet M n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledPiThresholdStop X P K c hc) K ∧
        iidProphetRatio *
            sSup {v : ℝ | ∃ (S : Fin n → Finset (Fin M)) (T : Fin M → Ω → Fin n),
              IsAdmissiblePolicy X (constSamplingRule S) T K ∧ v = policyReward X P T} ≤
          policyReward X P (decoupledPiThresholdStop X P K c hc) := by
  obtain ⟨c, hc, hdec_pol, hdec_ge⟩ :=
    exists_decoupledPiThresholdPolicy_ge hModel hNoAtom hKM hMKn
  refine ⟨c, hc, hdec_pol, ?_⟩
  have hsup_le :=
    sSup_constSamplingRule_le_decoupledMaxSum hModel (S₀ := roundRobinSchedule K c) hdec_pol
  exact (mul_le_mul_of_nonneg_left hsup_le iidProphetRatio_pos.le).trans hdec_ge

/-- Pointwise-maximizer deterministic-schedule Single-DP approximation ratio: for any budget
`c ∈ BudgetSet M n K` attaining `decoupledMaxSum X P K`, the decoupled Single-DP policy
`(decoupledSamplingRule n K c, decoupledSingleDpStop X P K c hc)` is admissible and achieves at
least `149 / 200 = 0.745` of the supremum expected reward over all policies using a deterministic
sampling schedule. -/
theorem decoupling_approx_ratio_singleDp_of_isMaxOn {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K)
    (hc_opt : (∑ i : Fin M, seqMaxReward X P i (c i)) = decoupledMaxSum X P K) :
    IsAdmissiblePolicy X (decoupledSamplingRule n K c)
        (decoupledSingleDpStop X P K c hc) K ∧
      iidProphetRatio *
          sSup {v : ℝ | ∃ (S : Fin n → Finset (Fin M)) (T : Fin M → Ω → Fin n),
            IsAdmissiblePolicy X (constSamplingRule S) T K ∧ v = policyReward X P T} ≤
        policyReward X P (decoupledSingleDpStop X P K c hc) := by
  have hdec_pol := (isAdmissiblePolicy_decoupledSingleDp hModel.measurable P hc).1
  have hdec_ge : iidProphetRatio * decoupledMaxSum X P K ≤
      policyReward X P (decoupledSingleDpStop X P K c hc) := by
    rw [← hc_opt, Finset.mul_sum, policyReward_def]
    exact Finset.sum_le_sum fun i _ ↦
      iidProphetRatio_mul_seqMaxReward_le_decoupledSingleDp hModel hc i
  have hsup_le :=
    sSup_constSamplingRule_le_decoupledMaxSum hModel (S₀ := roundRobinSchedule K c) hdec_pol
  exact ⟨hdec_pol, (mul_le_mul_of_nonneg_left hsup_le iidProphetRatio_pos.le).trans hdec_ge⟩

/-- Pointwise-maximizer deterministic-schedule PI-thresholding approximation ratio: for any
budget `c ∈ BudgetSet M n K` attaining `decoupledMaxSum X P K`, the decoupled quantile-based
PI-thresholding policy `(decoupledSamplingRule n K c, decoupledPiThresholdStop X P K c hc)` is
admissible and achieves at least `149 / 200 = 0.745` of the supremum expected reward over all
policies using a deterministic sampling schedule under atomless marginal laws. -/
theorem decoupling_approx_ratio_piThreshold_of_isMaxOn {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    (hNoAtom : ∀ (i : Fin M) (m : Fin n), NullSingletonClass (P.map (X i m)))
    {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K)
    (hc_opt : (∑ i : Fin M, seqMaxReward X P i (c i)) = decoupledMaxSum X P K) :
    IsAdmissiblePolicy X (decoupledSamplingRule n K c)
        (decoupledPiThresholdStop X P K c hc) K ∧
      iidProphetRatio *
          sSup {v : ℝ | ∃ (S : Fin n → Finset (Fin M)) (T : Fin M → Ω → Fin n),
            IsAdmissiblePolicy X (constSamplingRule S) T K ∧ v = policyReward X P T} ≤
        policyReward X P (decoupledPiThresholdStop X P K c hc) := by
  have hdec_pol := (isAdmissiblePolicy_decoupledPiThreshold hModel.measurable P hc).1
  have hdec_ge : iidProphetRatio * decoupledMaxSum X P K ≤
      policyReward X P (decoupledPiThresholdStop X P K c hc) := by
    rw [← hc_opt, Finset.mul_sum, policyReward_def]
    exact Finset.sum_le_sum fun i _ ↦
      iidProphetRatio_mul_seqMaxReward_le_decoupledPiThreshold hModel hNoAtom hc i
  have hsup_le :=
    sSup_constSamplingRule_le_decoupledMaxSum hModel (S₀ := roundRobinSchedule K c) hdec_pol
  exact ⟨hdec_pol, (mul_le_mul_of_nonneg_left hsup_le iidProphetRatio_pos.le).trans hdec_ge⟩

/-- Single-sequence dynamic programming dominates Prophet-Inequality quantile thresholding on
every feasible budget `c ∈ BudgetSet M n K`. -/
theorem policyReward_decoupledPiThreshold_le_decoupledSingleDp {Ω : Type*} [MeasurableSpace Ω]
    {M n K : ℕ} {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K) :
    policyReward X P (decoupledPiThresholdStop X P K c hc) ≤
      policyReward X P (decoupledSingleDpStop X P K c hc) := by
  let _ : IsProbabilityMeasure P := hModel.isProbabilityMeasure
  rw [(isAdmissiblePolicy_decoupledPiThreshold hModel.measurable P hc).2,
    (isAdmissiblePolicy_decoupledSingleDp hModel.measurable P hc).2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let S := roundRobinSchedule (n := n) K c
  exact integral_stoppedValue_le_firstOptimalStoppingTime
    (Nat.zero_le ((obsSteps S i).card - 1))
    (isAdmissible_firstExceedanceTime_quantile_subseq hModel.measurable P S i)
    (fun j hj ↦ stronglyMeasurable_natExtend_iidNaturalFiltration
      (measurable_subseqProcess hModel.measurable S i) hj)
    (fun j _ ↦ integrable_natExtend (fun r ↦ hModel.integrable i _) j)

end Papers.arxiv_2402_02059
