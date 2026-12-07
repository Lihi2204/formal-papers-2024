module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v4), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Martingale.MaximalAzuma
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Sub-Gaussian Maximal Concentration, Martingale Azuma Bounds, and Geometric Rate Helpers

Concentration inequalities and geometric decay estimates for Stochastic Reward Balancing in
*MDP Geometry, Normalization and Reward Balancing Solvers* (`arXiv:2407.06712v4`), proved under
standard Lean axioms (Appendix B.4, lines 869–897, 966–996; Section 4.1, lines 465–470).

## Main declarations

* Finite maximal & $\ell^\infty$ bounds (`c ≥ 0`): `measureReal_sup'_ge_le_of_sum_mgf`,
  `measureReal_sup'_ge_le_of_hasSubgaussianMGF`, `measureReal_sup'_gt_le_of_hasSubgaussianMGF`,
  `measureReal_sup'_abs_ge_le_of_hasSubgaussianMGF`,
  `measureReal_sup'_abs_gt_le_of_hasSubgaussianMGF`, `measureReal_exists_*_of_hasSubgaussianMGF`
  (`ge`/`gt` and `abs` forms), `probReal_forall_abs_le_ge_of_hasSubgaussianMGF`,
  `probReal_forall_abs_le_sqrt_ge_of_hasSubgaussianMGF`,
  `measureReal_pi_norm_ge_le_of_hasSubgaussianMGF`,
  `integral_pi_norm_le_sqrt_of_hasSubgaussianMGF`.
* Azuma–Hoeffding without `[StandardBorelSpace Ω]`:
  `hasSubgaussianMGF_sum_range_of_predictable_Icc`, `hasSubgaussianMGF_sum_range_of_abs_le`,
  `hasSubgaussianMGF_martingale_sub_of_predictable_Icc`,
  `measureReal_abs_sum_range_ge_le_of_predictable_Icc`.
* Geometric & log-iteration bounds: `sum_range_sq_mul_pow_le`, `sum_range_sq_mul_pow_succ_le`,
  `sum_range_mul_sq_div_pow_le`, `sum_range_mul_div_sq_pow_le`,
  `sum_range_mul_div_sq_pow_nnreal_le`, `mul_pow_le_of_log_div_one_sub_le`.

## Source correspondence

* Appendix B.4, Proposition B.6 (`prop:subg_max`, `main.tex`,
  lines 966–986): `measureReal_sup'_ge_le_of_sum_mgf`,
  `measureReal_sup'_ge_le_of_hasSubgaussianMGF`, and
  `measureReal_pi_norm_ge_le_of_hasSubgaussianMGF`.
* Appendix B.4, Proposition B.4 (`main.tex`, lines 869–897):
  `hasSubgaussianMGF_sum_range_of_predictable_Icc` and `sum_range_mul_div_sq_pow_le`.
* Section 4.1, Theorem 4.6 (`thm:stoch_conv`, lines 465–470) & Appendix B.4 (line 930):
  `mul_pow_le_of_log_div_one_sub_le`.
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Finite Maximal Sub-Gaussian Concentration -/

section SubgaussianMaximal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Exponential-sum Markov bound for a finite maximum of sub-exponential random variables. -/
theorem measureReal_sup'_ge_le_of_sum_mgf [IsFiniteMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) μ) (ε : ℝ) :
    μ.real {ω | ε ≤ s.sup' hs (fun i ↦ X i ω)} ≤
      Real.exp (-t * ε) * ∑ i ∈ s, mgf (X i) μ t := by
  let F : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Real.exp (t * X i ω)
  have hsub : {ω | ε ≤ s.sup' hs (fun i ↦ X i ω)} ⊆ {ω | Real.exp (t * ε) ≤ F ω} := by
    intro ω hω
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ X i ω)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (heq ▸ hω) ht)).trans
      (Finset.single_le_sum (f := fun i ↦ Real.exp (t * X i ω)) (fun _ _ ↦ (Real.exp_pos _).le)
        hi₀)
  have hmeas_le : Real.exp (t * ε) * μ.real {ω | ε ≤ s.sup' hs (fun i ↦ X i ω)} ≤
      ∑ i ∈ s, mgf (X i) μ t := calc
    Real.exp (t * ε) * μ.real {ω | ε ≤ s.sup' hs (fun i ↦ X i ω)}
        ≤ Real.exp (t * ε) * μ.real {ω | Real.exp (t * ε) ≤ F ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
    _ ≤ ∫ ω, F ω ∂μ := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (integrable_finsetSum s hint) (Real.exp (t * ε))
    _ = ∑ i ∈ s, mgf (X i) μ t := integral_finsetSum s hint
  refine ((le_div_iff₀' (Real.exp_pos (t * ε))).mpr hmeas_le).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

private lemma measureReal_sup'_le_card_of_ae_zero {s : Finset ι} (hs : s.Nonempty)
    {Y : ι → Ω → ℝ} [IsFiniteMeasure μ] (huniv : μ.real Set.univ ≤ 1)
    (hY : ∀ i ∈ s, Y i =ᵐ[μ] 0) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ s.sup' hs (fun i ↦ Y i ω)} ≤ s.card := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans
      (huniv.trans (by exact_mod_cast hs.card_pos))
  · have hnull : μ {ω | ε ≤ s.sup' hs (fun i ↦ Y i ω)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hY] with ω hω
      simp only [not_le]
      obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ Y i ω)
      exact hj_eq ▸ (hω j hj).symm ▸ hε_pos
    simp only [Measure.real, hnull, ENNReal.toReal_zero]; positivity

/-- One-sided finite maximal sub-Gaussian tail bound for all $c \ge 0$ and $\varepsilon \ge 0$. -/
theorem measureReal_sup'_ge_le_of_hasSubgaussianMGF {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ s.sup' hs (fun i ↦ X i ω)} ≤ s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  rcases eq_zero_or_pos c with rfl | hc
  · have ⟨i₀, hi₀⟩ := hs
    have : IsFiniteMeasure μ := (hX i₀ hi₀).isFiniteMeasure
    have huniv : μ.real Set.univ ≤ 1 := by simpa [mgf, Measure.real] using (hX i₀ hi₀).mgf_le 0
    simp only [NNReal.coe_zero, mul_zero, div_zero, Real.exp_zero, mul_one]
    exact measureReal_sup'_le_card_of_ae_zero hs huniv
      (fun i hi ↦ (hX i hi).ae_eq_zero_of_hasSubgaussianMGF_zero) hε
  · exact ProbabilityTheory.measure_sup'_ge_le_of_hasSubgaussianMGF hs hX hc hε

/-- Strict-threshold one-sided finite maximal tail bound ($c, \varepsilon \ge 0$). -/
theorem measureReal_sup'_gt_le_of_hasSubgaussianMGF {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < s.sup' hs (fun i ↦ X i ω)} ≤ s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  have ⟨i₀, hi₀⟩ := hs; have : IsFiniteMeasure μ := (hX i₀ hi₀).isFiniteMeasure
  exact (measureReal_mono (s₁ := {ω | ε < s.sup' hs (fun i ↦ X i ω)})
    (fun _ (hω : _ < _) ↦ hω.le) (measure_ne_top μ _)).trans
    (measureReal_sup'_ge_le_of_hasSubgaussianMGF hs hX hε)

/-- Two-sided finite maximal sub-Gaussian tail bound for all $c \ge 0$ and $\varepsilon \ge 0$. -/
theorem measureReal_sup'_abs_ge_le_of_hasSubgaussianMGF {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ s.sup' hs (fun i ↦ |X i ω|)} ≤
      2 * s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  rcases eq_zero_or_pos c with rfl | hc
  · have ⟨i₀, hi₀⟩ := hs
    have : IsFiniteMeasure μ := (hX i₀ hi₀).isFiniteMeasure
    have huniv : μ.real Set.univ ≤ 1 := by simpa [mgf, Measure.real] using (hX i₀ hi₀).mgf_le 0
    simp only [NNReal.coe_zero, mul_zero, div_zero, Real.exp_zero, mul_one]
    linarith [measureReal_sup'_le_card_of_ae_zero hs huniv (Y := fun i ω ↦ |X i ω|)
      (fun i hi ↦ (hX i hi).ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun _ h ↦ abs_eq_zero.mpr h)
      hε]
  · exact ProbabilityTheory.measure_sup'_abs_ge_le_of_hasSubgaussianMGF hs hX hc hε

/-- Strict-threshold two-sided finite maximal tail bound ($c, \varepsilon \ge 0$). -/
theorem measureReal_sup'_abs_gt_le_of_hasSubgaussianMGF {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < s.sup' hs (fun i ↦ |X i ω|)} ≤
      2 * s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  have ⟨i₀, hi₀⟩ := hs; have : IsFiniteMeasure μ := (hX i₀ hi₀).isFiniteMeasure
  exact (measureReal_mono (s₁ := {ω | ε < s.sup' hs (fun i ↦ |X i ω|)})
    (fun _ (hω : _ < _) ↦ hω.le) (measure_ne_top μ _)).trans
    (measureReal_sup'_abs_ge_le_of_hasSubgaussianMGF hs hX hε)

private lemma setOf_exists_le_eq_sup' {s : Finset ι} (hs : s.Nonempty) (f : ι → Ω → ℝ) (ε : ℝ) :
    {ω | ∃ i ∈ s, ε ≤ f i ω} = {ω | ε ≤ s.sup' hs (fun i ↦ f i ω)} := by
  ext ω; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨i, hi, hle⟩ ↦ hle.trans (Finset.le_sup' (fun j ↦ f j ω) hi), fun h ↦ ?_⟩
  obtain ⟨i, hi, hi_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ f j ω); exact ⟨i, hi, hi_eq ▸ h⟩

private lemma setOf_exists_lt_eq_sup' {s : Finset ι} (hs : s.Nonempty) (f : ι → Ω → ℝ) (ε : ℝ) :
    {ω | ∃ i ∈ s, ε < f i ω} = {ω | ε < s.sup' hs (fun i ↦ f i ω)} := by
  ext ω; simp [Finset.lt_sup'_iff]

/-- Existential one-sided finite maximal sub-Gaussian tail bound (valid when $s = \emptyset$). -/
theorem measureReal_exists_ge_le_of_hasSubgaussianMGF (s : Finset ι) {X : ι → Ω → ℝ} {c : ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i ∈ s, ε ≤ X i ω} ≤ s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  exact (setOf_exists_le_eq_sup' hs X ε) ▸ measureReal_sup'_ge_le_of_hasSubgaussianMGF hs hX hε

/-- Existential strict one-sided finite maximal sub-Gaussian tail bound for any `Finset ι`. -/
theorem measureReal_exists_gt_le_of_hasSubgaussianMGF (s : Finset ι) {X : ι → Ω → ℝ} {c : ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i ∈ s, ε < X i ω} ≤ s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  exact (setOf_exists_lt_eq_sup' hs X ε) ▸ measureReal_sup'_gt_le_of_hasSubgaussianMGF hs hX hε

/-- Existential two-sided finite maximal sub-Gaussian tail bound (valid when $s = \emptyset$). -/
theorem measureReal_exists_abs_ge_le_of_hasSubgaussianMGF (s : Finset ι) {X : ι → Ω → ℝ} {c : ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i ∈ s, ε ≤ |X i ω|} ≤ 2 * s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  exact (setOf_exists_le_eq_sup' hs (fun i ω ↦ |X i ω|) ε) ▸
    measureReal_sup'_abs_ge_le_of_hasSubgaussianMGF hs hX hε

/-- Existential strict two-sided finite maximal sub-Gaussian tail bound for any `Finset ι`. -/
theorem measureReal_exists_abs_gt_le_of_hasSubgaussianMGF (s : Finset ι) {X : ι → Ω → ℝ} {c : ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i ∈ s, ε < |X i ω|} ≤ 2 * s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  exact (setOf_exists_lt_eq_sup' hs (fun i ω ↦ |X i ω|) ε) ▸
    measureReal_sup'_abs_gt_le_of_hasSubgaussianMGF hs hX hε

/-- High-probability coordinatewise absolute-value bound on a probability space. -/
theorem probReal_forall_abs_le_ge_of_hasSubgaussianMGF [IsProbabilityMeasure μ] (s : Finset ι)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * s.card * Real.exp (-ε ^ 2 / (2 * c)) ≤ μ.real {ω | ∀ i ∈ s, |X i ω| ≤ ε} := by
  have hcompl : {ω | ∀ i ∈ s, |X i ω| ≤ ε} = {ω | ∃ i ∈ s, ε < |X i ω|}ᶜ := by
    ext ω; simp [not_lt]
  have hnm : NullMeasurableSet {ω | ∃ i ∈ s, ε < |X i ω|} μ := by
    rw [show {ω | ∃ i ∈ s, ε < |X i ω|} = ⋃ i ∈ s, {ω | ε < |X i ω|} by ext ω; simp]
    exact NullMeasurableSet.biUnion s.countable_toSet fun i hi ↦
      (hX i hi).aemeasurable.norm.nullMeasurable measurableSet_Ioi
  rw [hcompl, probReal_compl_eq_one_sub₀ hnm]
  linarith [measureReal_exists_abs_gt_le_of_hasSubgaussianMGF s hX hε]

/-- Confidence-level high-probability coordinatewise bound on a probability space. -/
theorem probReal_forall_abs_le_sqrt_ge_of_hasSubgaussianMGF [IsProbabilityMeasure μ]
    (s : Finset ι) {X : ι → Ω → ℝ} {c : ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-δ) ≤
      μ.real {ω | ∀ i ∈ s, |X i ω| ≤ √(2 * c * (Real.log (2 * s.card) + δ))} := by
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp [(Real.exp_pos (-δ)).le]
  have heq : {ω | ∀ i ∈ s, |X i ω| ≤ √(2 * c * (Real.log (2 * s.card) + δ))} =
      {ω | s.sup' hs (fun i ↦ |X i ω|) ≤ √(2 * c * (Real.log (2 * s.card) + δ))} := by
    ext ω; simp [Finset.sup'_le_iff]
  exact heq ▸ ProbabilityTheory.probReal_sup'_abs_le_sqrt_ge_of_hasSubgaussianMGF hs hX hδ

private lemma pi_norm_eq_sup'_abs [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ‖f‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f i|) := by
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
    · exact (abs_nonneg (f (Classical.arbitrary ι))).trans
        (Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ (Classical.arbitrary ι)))
    · rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ i)
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm f i

/-- Two-sided $\ell^\infty$-norm tail bound for a finite family of $c$-sub-Gaussian variables. -/
theorem measureReal_pi_norm_ge_le_of_hasSubgaussianMGF [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ‖fun i ↦ X i ω‖} ≤ 2 * Fintype.card ι * Real.exp (-ε ^ 2 / (2 * c)) := by
  simp_rw [pi_norm_eq_sup'_abs]
  simpa using measureReal_sup'_abs_ge_le_of_hasSubgaussianMGF Finset.univ_nonempty
    (fun i _ ↦ hX i) hε

/-- Expected $\ell^\infty$-norm bound for a finite $c$-sub-Gaussian family. -/
theorem integral_pi_norm_le_sqrt_of_hasSubgaussianMGF [Fintype ι] [Nonempty ι]
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {c : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    ∫ ω, ‖fun i ↦ X i ω‖ ∂μ ≤ √(2 * c * Real.log (2 * Fintype.card ι)) := by
  simp_rw [pi_norm_eq_sup'_abs]
  simpa using ProbabilityTheory.integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF
    Finset.univ_nonempty (fun i _ ↦ hX i)

end SubgaussianMaximal

/-! ### 2. Discrete-Time Martingale Azuma–Hoeffding Sub-Gaussianity -/

section AzumaSubgaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Discrete-time Azuma–Hoeffding sub-Gaussianity for martingale difference sequences lying in
predictable intervals `[a k, b k]` with deterministic width bounds `b k - a k ≤ w k`, proved
without a `StandardBorelSpace` hypothesis on `Ω`. -/
theorem hasSubgaussianMGF_sum_range_of_predictable_Icc [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {D a b : ℕ → Ω → ℝ} {w : ℕ → ℝ} (N : ℕ)
    (hD_sm : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < N, Integrable (D k) μ) (hmean : ∀ k < N, μ[D k | ℱ k] =ᵐ[μ] 0)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂μ, b k ω - a k ω ≤ w k) :
    HasSubgaussianMGF (fun ω ↦ ∑ k ∈ Finset.range N, D k ω)
      (∑ k ∈ Finset.range N, Real.toNNReal (w k ^ 2 / 4)) μ := by
  have hstep : ∀ n ≤ N, ∀ t : ℝ,
      Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range n, D k ω)) μ ∧
        ∫ ω, Real.exp (t * ∑ k ∈ Finset.range n, D k ω) ∂μ ≤
          Real.exp ((∑ k ∈ Finset.range n, w k ^ 2 / 4) * t ^ 2 / 2) := by
    intro n hn t
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, zero_mul, zero_div]
      exact ⟨integrable_const 1, by simp [integral_const, probReal_univ]⟩
    | succ n ih =>
      have hn_lt : n < N := hn
      obtain ⟨hSn_int, hSn_mgf⟩ := ih hn_lt.le
      let f : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range n, D k ω)
      let g : Ω → ℝ := fun ω ↦ Real.exp (t * D n ω)
      have hf_sm : StronglyMeasurable[ℱ n] f := Real.continuous_exp.comp_stronglyMeasurable
        ((Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k hk ↦
          (hD_sm k (lt_trans (Finset.mem_range.mp hk) hn_lt)).mono
            (ℱ.mono (Finset.mem_range.mp hk))).const_mul t)
      have habs := (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero (ℱ.le n)
        (ha n hn_lt) (hb n hn_lt) (hD_int n hn_lt) (hbound n hn_lt) (hwidth n hn_lt)
        (hmean n hn_lt)).2.2
      have hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ Real.exp (|t| * w n) := habs.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_mul t (D n ω)).le.trans
          (mul_le_mul_of_nonneg_left hω (abs_nonneg t)))
      have hg_int : Integrable g μ := Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hD_sm n hn_lt).mono (ℱ.le (n + 1))).const_mul t)).aestronglyMeasurable
        (Real.exp (|t| * w n)) hg_bdd
      have hfg_eq : (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range (n + 1), D k ω)) =
          fun ω ↦ f ω * g ω := by
        ext ω; simp only [f, g, Finset.sum_range_succ, mul_add, Real.exp_add]
      have hfg_int : Integrable (fun ω ↦ f ω * g ω) μ := by
        refine Integrable.mono' (hSn_int.const_mul (Real.exp (|t| * w n)))
          (hSn_int.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
        filter_upwards [hg_bdd] with ω hω
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp (|t| * w n))]
        exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
      have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left
        hf_sm.aestronglyMeasurable hfg_int hg_int
      have hce_le := ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable (ℱ.le n)
        (ha n hn_lt) (hb n hn_lt) (hD_int n hn_lt) (hbound n hn_lt) (hwidth n hn_lt)
        (hmean n hn_lt) t hg_int
      have hint_step : ∫ ω, f ω * g ω ∂μ ≤ (∫ ω, f ω ∂μ) * Real.exp (w n ^ 2 * t ^ 2 / 8) :=
        calc ∫ ω, f ω * g ω ∂μ
            = ∫ ω, μ[fun ω' ↦ f ω' * g ω' | ℱ n] ω ∂μ := (integral_condExp (ℱ.le n)).symm
          _ = ∫ ω, f ω * μ[g | ℱ n] ω ∂μ := integral_congr_ae hpull
          _ ≤ ∫ ω, f ω * Real.exp (w n ^ 2 * t ^ 2 / 8) ∂μ := integral_mono_ae
                ((integrable_condExp (m := ℱ n) (μ := μ) (f := fun ω ↦ f ω * g ω)).congr hpull)
                (hSn_int.mul_const _)
                (hce_le.mono fun _ hω ↦ mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le)
          _ = (∫ ω, f ω ∂μ) * Real.exp (w n ^ 2 * t ^ 2 / 8) := integral_mul_const _ _
      rw [hfg_eq]
      refine ⟨hfg_int, hint_step.trans ?_⟩
      calc (∫ ω, f ω ∂μ) * Real.exp (w n ^ 2 * t ^ 2 / 8)
            ≤ Real.exp ((∑ k ∈ Finset.range n, w k ^ 2 / 4) * t ^ 2 / 2) *
                Real.exp (w n ^ 2 * t ^ 2 / 8) :=
              mul_le_mul_of_nonneg_right hSn_mgf (Real.exp_pos _).le
        _ = Real.exp ((∑ k ∈ Finset.range (n + 1), w k ^ 2 / 4) * t ^ 2 / 2) := by
              rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
  refine ⟨fun t ↦ (hstep N le_rfl t).1, fun t ↦ ?_⟩
  have hcoe : ((∑ k ∈ Finset.range N, Real.toNNReal (w k ^ 2 / 4) : ℝ≥0) : ℝ) =
      ∑ k ∈ Finset.range N, w k ^ 2 / 4 := by
    simp only [NNReal.coe_sum, Real.coe_toNNReal', max_eq_left (by positivity : 0 ≤ w _ ^ 2 / 4)]
  simpa [mgf, hcoe] using (hstep N le_rfl t).2

/-- Symmetric bounded martingale-difference Azuma–Hoeffding sub-Gaussianity: if `D k` is
`ℱ (k + 1)`-strongly measurable, `μ[D k | ℱ k] =ᵐ[μ] 0`, and `|D k ω| ≤ c k` a.s. for `k < N`,
then `∑ k ∈ Finset.range N, D k` is sub-Gaussian with proxy `∑ k ∈ Finset.range N, (c k) ^ 2`. -/
theorem hasSubgaussianMGF_sum_range_of_abs_le [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {D : ℕ → Ω → ℝ} {c : ℕ → ℝ} (N : ℕ)
    (hD_sm : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hmean : ∀ k < N, μ[D k | ℱ k] =ᵐ[μ] 0) (habs : ∀ k < N, ∀ᵐ ω ∂μ, |D k ω| ≤ c k) :
    HasSubgaussianMGF (fun ω ↦ ∑ k ∈ Finset.range N, D k ω)
      (∑ k ∈ Finset.range N, Real.toNNReal (c k ^ 2)) μ := by
  have hD_int : ∀ k < N, Integrable (D k) μ := fun k hk ↦
    Integrable.of_bound ((hD_sm k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable (c k)
      ((habs k hk).mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have h := hasSubgaussianMGF_sum_range_of_predictable_Icc ℱ N (w := fun k ↦ 2 * c k) hD_sm hD_int
    hmean (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun k hk ↦ (habs k hk).mono fun _ hω ↦ abs_le.mp hω)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ by linarith)
  exact (Finset.sum_congr rfl fun k _ ↦ by congr 1; ring :
    (∑ k ∈ Finset.range N, Real.toNNReal ((2 * c k) ^ 2 / 4)) =
      ∑ k ∈ Finset.range N, Real.toNNReal (c k ^ 2)) ▸ h

/-- Martingale endpoint difference specialization of
`hasSubgaussianMGF_sum_range_of_predictable_Icc`: `Z N - Z 0` has sub-Gaussian MGF with proxy
`∑ k ∈ Finset.range N, Real.toNNReal (w k ^ 2 / 4)`. -/
theorem hasSubgaussianMGF_martingale_sub_of_predictable_Icc [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ μ) (N : ℕ)
    {a b : ℕ → Ω → ℝ} {w : ℕ → ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂μ, b k ω - a k ω ≤ w k) :
    HasSubgaussianMGF (fun ω ↦ Z N ω - Z 0 ω)
      (∑ k ∈ Finset.range N, Real.toNNReal (w k ^ 2 / 4)) μ := by
  refine (hasSubgaussianMGF_sum_range_of_predictable_Icc ℱ N
    (fun k _ ↦ (hZ.stronglyMeasurable (k + 1)).sub ((hZ.stronglyMeasurable k).mono
      (ℱ.mono (Nat.le_succ k))))
    (fun k _ ↦ (hZ.integrable (k + 1)).sub (hZ.integrable k))
    (fun k _ ↦ ?_) ha hb hbound hwidth).congr
    (ae_of_all _ fun ω ↦ Finset.sum_range_sub (fun k ↦ Z k ω) N)
  have hsub := condExp_sub (hZ.integrable (k + 1)) (hZ.integrable k) (ℱ k)
  have hZk := condExp_of_stronglyMeasurable (ℱ.le k) (hZ.stronglyMeasurable k) (hZ.integrable k)
  filter_upwards [hsub, hZ.condExp_ae_eq (Nat.le_succ k)] with ω hs hmg
  change μ[Z (k + 1) - Z k | ℱ k] ω = 0
  rw [hs, Pi.sub_apply, hmg, hZk, sub_self]

/-- Two-sided Azuma–Hoeffding tail bound for sums of predictable-interval martingale differences,
valid for all `0 ≤ ε` and including the zero-variance case. -/
theorem measureReal_abs_sum_range_ge_le_of_predictable_Icc [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {D a b : ℕ → Ω → ℝ} {w : ℕ → ℝ} (N : ℕ)
    (hD_sm : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < N, Integrable (D k) μ) (hmean : ∀ k < N, μ[D k | ℱ k] =ᵐ[μ] 0)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂μ, b k ω - a k ω ≤ w k) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ k ∈ Finset.range N, D k ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, w k ^ 2 / 4)) := by
  let v : ℝ≥0 := ∑ k ∈ Finset.range N, Real.toNNReal (w k ^ 2 / 4)
  have hsub : HasSubgaussianMGF (fun ω ↦ ∑ k ∈ Finset.range N, D k ω) v μ :=
    hasSubgaussianMGF_sum_range_of_predictable_Icc ℱ N hD_sm hD_int hmean ha hb hbound hwidth
  have hv_coe : (v : ℝ) = ∑ k ∈ Finset.range N, w k ^ 2 / 4 := by
    simp only [v, NNReal.coe_sum, Real.coe_toNNReal',
      max_eq_left (by positivity : 0 ≤ w _ ^ 2 / 4)]
  rw [← hv_coe]
  rcases eq_zero_or_pos v with hv0 | hv_pos
  · rw [hv0, NNReal.coe_zero, mul_zero, div_zero, Real.exp_zero, mul_one]
    rcases hε.eq_or_lt with rfl | hε_pos
    · exact measureReal_le_one.trans (by norm_num)
    · have hsub0 : HasSubgaussianMGF (fun ω ↦ ∑ k ∈ Finset.range N, D k ω) 0 μ := by rwa [← hv0]
      rw [hsub0.measure_abs_ge_eq_zero_of_zero hε_pos]; norm_num
  · exact hsub.measure_abs_ge_le hv_pos hε

end AzumaSubgaussian

/-! ### 3. Geometric Series Variance Bounds and Logarithmic Iteration Count -/

section GeometricAndLogBounds

/-- Geometric bound on discounted squared coefficients:
$\sum_{l=0}^{t-1} (c \gamma^l)^2 \le c^2 / (1 - \gamma^2)$ for $0 \le \gamma < 1$. -/
theorem sum_range_sq_mul_pow_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) (t : ℕ) :
    ∑ l ∈ Finset.range t, (c * γ ^ l) ^ 2 ≤ c ^ 2 / (1 - γ ^ 2) := by
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith
  have hrewrite : (∑ l ∈ Finset.range t, (c * γ ^ l) ^ 2) =
      c ^ 2 * ∑ l ∈ Finset.range t, (γ ^ 2) ^ l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
  have hgeom : ∑ l ∈ Finset.range t, (γ ^ 2) ^ l ≤ 1 / (1 - γ ^ 2) := by
    rw [geom_sum_eq hγ2_lt.ne, ← neg_sub 1 ((γ ^ 2) ^ t), ← neg_sub 1 (γ ^ 2), neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg γ) t])
      (sub_pos.mpr hγ2_lt).le
  rw [hrewrite, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hgeom (sq_nonneg c)

/-- Shifted geometric bound:
$\sum_{l=0}^{t-1} (c \gamma^{l+1})^2 \le \gamma^2 c^2 / (1 - \gamma^2)$ for $0 \le \gamma < 1$. -/
theorem sum_range_sq_mul_pow_succ_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) (t : ℕ) :
    ∑ l ∈ Finset.range t, (c * γ ^ (l + 1)) ^ 2 ≤ γ ^ 2 * c ^ 2 / (1 - γ ^ 2) := by
  have hfactor : (∑ l ∈ Finset.range t, (c * γ ^ (l + 1)) ^ 2) =
      γ ^ 2 * ∑ l ∈ Finset.range t, (c * γ ^ l) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]; ring
  rw [hfactor, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sum_range_sq_mul_pow_le hγ₀ hγ₁ c t) (sq_nonneg γ)

/-- Batch-averaged geometric variance bound for $0 \le \gamma < 1$ and $k \ge 0$. -/
theorem sum_range_mul_sq_div_pow_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ)
    {k : ℝ} (hk : 0 ≤ k) (t : ℕ) :
    ∑ l ∈ Finset.range t, k * (c * γ ^ l / k) ^ 2 ≤ c ^ 2 / (k * (1 - γ ^ 2)) := by
  rcases hk.eq_or_lt with rfl | hk_pos; · simp
  have hrewrite : (∑ l ∈ Finset.range t, k * (c * γ ^ l / k) ^ 2) =
      (∑ l ∈ Finset.range t, (c * γ ^ l) ^ 2) / k := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ by field_simp [hk_pos.ne']
  rw [hrewrite, show c ^ 2 / (k * (1 - γ ^ 2)) = (c ^ 2 / (1 - γ ^ 2)) / k by
    rw [div_div, mul_comm]]
  exact div_le_div_of_nonneg_right (sum_range_sq_mul_pow_le hγ₀ hγ₁ c t) hk_pos.le

/-- Flattened $t \cdot k$-step geometric variance bound over batches of size $k$. -/
theorem sum_range_mul_div_sq_pow_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) (t k : ℕ) :
    ∑ j ∈ Finset.range (t * k), (c * γ ^ (j / k) / k) ^ 2 ≤ c ^ 2 / (k * (1 - γ ^ 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp
  have hflat : ∀ n : ℕ, (∑ j ∈ Finset.range (n * k), (c * γ ^ (j / k) / k) ^ 2) =
      ∑ l ∈ Finset.range n, (k : ℝ) * (c * γ ^ l / k) ^ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Nat.succ_mul, Finset.sum_range_add, ihn, Finset.sum_range_succ]; congr 1
      have hconst : ∀ i ∈ Finset.range k,
          (c * γ ^ ((n * k + i) / k) / k) ^ 2 = (c * γ ^ n / k) ^ 2 := fun i hi ↦ by
        rw [mul_comm n k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hi),
          add_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (hflat t).symm ▸ sum_range_mul_sq_div_pow_le hγ₀ hγ₁ c (Nat.cast_nonneg k) t

/-- `ℝ≥0` proxy form of `sum_range_mul_div_sq_pow_le` matching `HasSubgaussianMGF` sums. -/
theorem sum_range_mul_div_sq_pow_nnreal_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ)
    (t k : ℕ) :
    ∑ j ∈ Finset.range (t * k), Real.toNNReal ((c * γ ^ (j / k) / k) ^ 2) ≤
      Real.toNNReal (c ^ 2 / (k * (1 - γ ^ 2))) := by
  rw [← Real.toNNReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact Real.toNNReal_le_toNNReal (sum_range_mul_div_sq_pow_le hγ₀ hγ₁ c t k)

/-- Logarithmic iteration-count estimate for geometric contraction: if $0 \le \gamma < 1$,
$0 \le a$, $0 < b$, and $t \ge \frac{1}{1 - \gamma} \log\frac{a}{b}$, then $a \gamma^t \le b$. -/
theorem mul_pow_le_of_log_div_one_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {t : ℕ}
    (ht : Real.log (a / b) / (1 - γ) ≤ (t : ℝ)) :
    a * γ ^ t ≤ b := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [hb.le]
  rcases hγ₀.eq_or_lt with rfl | hγ_pos
  · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp only [Nat.cast_zero, sub_zero, div_one, pow_zero, mul_one] at ht ⊢
      exact (div_le_one hb).mp ((Real.log_nonpos_iff (div_pos ha_pos hb).le).mp ht)
    · simp [ht_pos.ne', hb.le]
  · have hlog_le : Real.log (a / b) ≤ (t : ℝ) * (1 - γ) := (div_le_iff₀ (sub_pos.mpr hγ₁)).mp ht
    have hlog_neg : 1 - γ ≤ -Real.log γ := by linarith [Real.log_le_sub_one_of_pos hγ_pos]
    have hstep : Real.log (a / b) ≤ -((t : ℝ) * Real.log γ) :=
      hlog_le.trans ((mul_le_mul_of_nonneg_left hlog_neg (Nat.cast_nonneg t)).trans_eq (by ring))
    have hlog_inv : -Real.log (a / b) = Real.log (b / a) := by
      rw [Real.log_div ha_pos.ne' hb.ne', Real.log_div hb.ne' ha_pos.ne']; ring
    have hpow_le : γ ^ t ≤ b / a := by
      have h1 := Real.exp_le_exp.mpr (show (t : ℝ) * Real.log γ ≤ Real.log (b / a) by linarith)
      rwa [Real.exp_nat_mul, Real.exp_log hγ_pos, Real.exp_log (div_pos hb ha_pos)] at h1
    rw [mul_comm]; exact (le_div_iff₀ ha_pos).mp hpow_le

end GeometricAndLogBounds

end Papers.arxiv_2407_06712
