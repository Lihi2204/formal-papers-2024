module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Harary, "Efficient algorithms for the
   sensitivities of the Pearson correlation coefficient and its statistical significance to
   online data", arXiv:2405.14686 (v3), https://arxiv.org/abs/2405.14686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14686.Sensitivity
public import Papers.arxiv_2405_14686.OnlineWelford

/-!
# End-to-End Algorithm Correctness, Non-Vacuity, and Discrepancy Counterexamples

Establishes end-to-end correctness of `sensitivitiesFromMoments` and
`computePrimarySensitivities` under standard Lean axioms, verifies joint satisfiability of all
standing hypotheses on an explicit non-degenerate dataset, and provides compiling counterexamples
for the two statement and pseudocode discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2405.14686».momentsCandidates_eq_feasibleCandidates`,
  `Papers.«arxiv-2405.14686».sensitivitiesFromMoments_fst_correct`,
  `Papers.«arxiv-2405.14686».sensitivitiesFromMoments_correct`: exact agreement of the
  constant-time moment evaluator with `primarySensitivityR` and `primarySensitivityP`.
* `Papers.«arxiv-2405.14686».computePrimarySensitivities_fst_correct`,
  `Papers.«arxiv-2405.14686».computePrimarySensitivities_correct`,
  `Papers.«arxiv-2405.14686».computePrimarySensitivitiesTimed_correct`: end-to-end correctness
  and linear step-count bound for single-pass Welford sensitivity computation.
* `Papers.«arxiv-2405.14686».benchmarkDataset`,
  `Papers.«arxiv-2405.14686».benchmarkDataset_nonvacuity`: explicit 4-point dataset jointly
  satisfying all domain, variance, interior-correlation, and positive-sensitivity properties.
* `Papers.«arxiv-2405.14686».interYLowerLiteral`,
  `Papers.«arxiv-2405.14686».intersectionPointsLiteral`,
  `Papers.«arxiv-2405.14686».counterexample_def_inter_literal`: counterexample to
  `\label{lem:8point}` under the literal `\ell_y` formula in `\label{def:inter}`.
* `Papers.«arxiv-2405.14686».computePrimarySensitivitiesLiteral`,
  `Papers.«arxiv-2405.14686».orthogonalDataset`,
  `Papers.«arxiv-2405.14686».counterexample_algorithm_literal`: counterexample to literal
  `\label{alg}` pseudocode on a balanced 4-point orthogonal sample.

## Source correspondence

From `main.tex` (`arXiv:2405.14686v3`):
* `\label{sec:algo}` (`ComputePrimarySensitivities` correctness):
  `sensitivitiesFromMoments_correct`, `computePrimarySensitivities_correct`,
  `computePrimarySensitivitiesTimed_correct`.
* `\label{def:inter}`, `\label{lem:8point}`, `\label{alg}` errata counterexamples:
  `counterexample_def_inter_literal`, `counterexample_algorithm_literal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_14686

/-! ### 1. End-to-End Correctness of `sensitivitiesFromMoments` and `computePrimarySensitivities` -/

section AlgorithmCorrectness

private lemma finset_sup'_congr_eq {α β : Type*} [SemilatticeSup β] {s₁ s₂ : Finset α}
    {h₁ : s₁.Nonempty} {h₂ : s₂.Nonempty} {f₁ f₂ : α → β} (hs : s₁ = s₂)
    (hf : ∀ a, f₁ a = f₂ a) : s₁.sup' h₁ f₁ = s₂.sup' h₂ f₂ := by subst hs; simp_rw [hf]

private lemma finset_inf'_congr_eq {α β : Type*} [SemilatticeInf β] {s₁ s₂ : Finset α}
    {h₁ : s₁.Nonempty} {h₂ : s₂.Nonempty} {f₁ f₂ : α → β} (hs : s₁ = s₂)
    (hf : ∀ a, f₁ a = f₂ a) : s₁.inf' h₁ f₁ = s₂.inf' h₂ f₂ := by subst hs; simp_rw [hf]

/-- When `m` equals `datasetMoments x y`, the candidate set `momentsCandidates` coincides with
`feasibleCandidates`. -/
theorem momentsCandidates_eq_feasibleCandidates {ι : Type*} [Fintype ι] {m : BivariateMoments}
    {x y : ι → ℝ} (hm : m = datasetMoments x y) (lx ux ly uy : ℝ) :
    momentsCandidates m lx ux ly uy = feasibleCandidates x y lx ux ly uy := by
  rw [momentsCandidates_def, feasibleCandidates_def, momentsFeasibleIntersections_def,
    feasibleIntersections_def, momentsIntersections_eq_intersectionPoints hm]

/-- First-component correctness of `sensitivitiesFromMoments`: for any dataset `(x, y)` in
`feasibleRegion lx ux ly uy` with positive coordinate variances, `(sensitivitiesFromMoments ...).1`
equals `primarySensitivityR`. -/
theorem sensitivitiesFromMoments_fst_correct {ι : Type*} [Fintype ι] {m : BivariateMoments}
    {x y : ι → ℝ} {lx ux ly uy : ℝ} (hm : m = datasetMoments x y)
    (hD : ∀ i, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    (sensitivitiesFromMoments m lx ux ly uy).1 =
      primarySensitivityR x y (feasibleRegion lx ux ly uy) := by
  rw [sensitivitiesFromMoments_def, primarySensitivityR_eq_sup'_feasibleCandidates hD hx hy]
  dsimp only
  exact finset_sup'_congr_eq (momentsCandidates_eq_feasibleCandidates hm lx ux ly uy) fun q ↦ by
    rw [momentsCorr_eq_empiricalCorrelation hm, momentsRNext_eq_rNext hm hx hy q]

/-- Joint correctness of `sensitivitiesFromMoments`: when `3 ≤ |D|`, both coordinates of
`sensitivitiesFromMoments` match `(primarySensitivityR, primarySensitivityP)`. -/
theorem sensitivitiesFromMoments_correct {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    {m : BivariateMoments} {x y : ι → ℝ} {lx ux ly uy : ℝ} (hm : m = datasetMoments x y)
    (hD : ∀ i, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    sensitivitiesFromMoments m lx ux ly uy =
      (primarySensitivityR x y (feasibleRegion lx ux ly uy),
       primarySensitivityP x y (feasibleRegion lx ux ly uy)) := by
  refine Prod.ext (sensitivitiesFromMoments_fst_correct hm hD hx hy) ?_
  have hc := momentsCandidates_eq_feasibleCandidates hm lx ux ly uy
  have hraw : (momentsCandidates m lx ux ly uy).sup' (momentsCandidates_nonempty m lx ux ly uy)
        (fun q ↦ |momentsPValue m - momentsPNext m q|) =
      (feasibleCandidates x y lx ux ly uy).sup' (feasibleCandidates_nonempty x y lx ux ly uy)
        (fun q ↦ |datasetPValue x y - pNext x y q|) :=
    finset_sup'_congr_eq hc fun q ↦ by
      rw [momentsPValue_eq_datasetPValue hm, momentsPNext_eq_pNext hm hx hy q]
  have hmin := finset_inf'_congr_eq (h₁ := momentsCandidates_nonempty m lx ux ly uy)
    (h₂ := feasibleCandidates_nonempty x y lx ux ly uy) hc (momentsRNext_eq_rNext hm hx hy)
  have hmax := finset_sup'_congr_eq (h₁ := momentsCandidates_nonempty m lx ux ly uy)
    (h₂ := feasibleCandidates_nonempty x y lx ux ly uy) hc (momentsRNext_eq_rNext hm hx hy)
  have hp := primarySensitivityP_eq_feasibleCandidates hcard hD hx hy
  dsimp only at hp
  rw [sensitivitiesFromMoments_def]; dsimp only
  rw [hraw, hmin, hmax, momentsPValue_eq_datasetPValue hm, ← hp]

private lemma listXY_mem_feasibleRegion {D : List (ℝ × ℝ)} {lx ux ly uy : ℝ}
    (hD : ∀ p ∈ D, p ∈ feasibleRegion lx ux ly uy) (i : Fin D.length) :
    (listX D i, listY D i) ∈ feasibleRegion lx ux ly uy := by
  rw [listX_apply, listY_apply, Prod.mk.eta]; exact hD (D.get i) (List.get_mem D i)

/-- First-component correctness of `computePrimarySensitivities` on any nonempty observation list
`D` in `feasibleRegion lx ux ly uy` with positive coordinate variances. -/
theorem computePrimarySensitivities_fst_correct {D : List (ℝ × ℝ)} {lx ux ly uy : ℝ}
    (hne : D ≠ []) (hD : ∀ p ∈ D, p ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance (listX D)) (hy : 0 < sampleVariance (listY D)) :
    (computePrimarySensitivities D lx ux ly uy).1 =
      primarySensitivityR (listX D) (listY D) (feasibleRegion lx ux ly uy) := by
  rw [computePrimarySensitivities_def]
  exact sensitivitiesFromMoments_fst_correct (welfordOnline_eq_datasetMoments hne)
    (listXY_mem_feasibleRegion hD) hx hy

/-- End-to-end correctness of `computePrimarySensitivities`: for any dataset `D` of length at
least `3` in `feasibleRegion lx ux ly uy` with positive coordinate variances, single-pass Welford
summation followed by 8-candidate evaluation returns the exact primary sensitivities
`(\Delta_1 r, \Delta_1 p)`. -/
theorem computePrimarySensitivities_correct {D : List (ℝ × ℝ)} {lx ux ly uy : ℝ}
    (hcard : 3 ≤ D.length) (hD : ∀ p ∈ D, p ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance (listX D)) (hy : 0 < sampleVariance (listY D)) :
    computePrimarySensitivities D lx ux ly uy =
      (primarySensitivityR (listX D) (listY D) (feasibleRegion lx ux ly uy),
       primarySensitivityP (listX D) (listY D) (feasibleRegion lx ux ly uy)) := by
  have hne : D ≠ [] := by rintro rfl; simp at hcard
  have hfin : 3 ≤ Fintype.card (Fin D.length) := by simpa using hcard
  rw [computePrimarySensitivities_def]
  exact sensitivitiesFromMoments_correct hfin (welfordOnline_eq_datasetMoments hne)
    (listXY_mem_feasibleRegion hD) hx hy

/-- Combined output correctness and linear elementary-operation bound for the traced procedure
`computePrimarySensitivitiesTimed`. -/
theorem computePrimarySensitivitiesTimed_correct {D : List (ℝ × ℝ)} {lx ux ly uy : ℝ}
    (hcard : 3 ≤ D.length) (hD : ∀ p ∈ D, p ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance (listX D)) (hy : 0 < sampleVariance (listY D)) :
    (computePrimarySensitivitiesTimed D lx ux ly uy).1 =
      (primarySensitivityR (listX D) (listY D) (feasibleRegion lx ux ly uy),
       primarySensitivityP (listX D) (listY D) (feasibleRegion lx ux ly uy)) ∧
      (computePrimarySensitivitiesTimed D lx ux ly uy).2 ≤ welfordStepOps * D.length + 170 :=
  ⟨(computePrimarySensitivitiesTimed_fst D lx ux ly uy).trans
      (computePrimarySensitivities_correct hcard hD hx hy),
    (computePrimarySensitivitiesTimed_steps_bounds D lx ux ly uy).2⟩

end AlgorithmCorrectness

/-! ### 2. Non-Vacuity Witness and `\label{def:inter}` Discrepancy Counterexample -/

section NonVacuityAndInterCounterexample

private lemma sampleMean_fin4 (z : Fin 4 → ℝ) :
    sampleMean z = (z 0 + z 1 + z 2 + z 3) / 4 := by
  rw [sampleMean_apply, Fintype.card_fin, Fin.sum_univ_four]; norm_num

private lemma sampleVariance_fin4 (z : Fin 4 → ℝ) :
    sampleVariance z =
      ((z 0 - sampleMean z) ^ 2 + (z 1 - sampleMean z) ^ 2 +
       (z 2 - sampleMean z) ^ 2 + (z 3 - sampleMean z) ^ 2) / 4 := by
  rw [sampleVariance_def, sampleCentralMoment_def, Fintype.card_fin, Fin.sum_univ_four]; norm_num

private lemma sampleCovariance_fin4 (x y : Fin 4 → ℝ) :
    sampleCovariance x y =
      ((x 0 - sampleMean x) * (y 0 - sampleMean y) +
       (x 1 - sampleMean x) * (y 1 - sampleMean y) +
       (x 2 - sampleMean x) * (y 2 - sampleMean y) +
       (x 3 - sampleMean x) * (y 3 - sampleMean y)) / 4 := by
  rw [sampleCovariance_def, Fintype.card_fin, Fin.sum_univ_four]; norm_num

private lemma list_four_mem_feasibleRegion {p₀ p₁ p₂ p₃ : ℝ × ℝ} {lx ux ly uy : ℝ}
    (h₀ : p₀ ∈ feasibleRegion lx ux ly uy) (h₁ : p₁ ∈ feasibleRegion lx ux ly uy)
    (h₂ : p₂ ∈ feasibleRegion lx ux ly uy) (h₃ : p₃ ∈ feasibleRegion lx ux ly uy) :
    ∀ p ∈ [p₀, p₁, p₂, p₃], p ∈ feasibleRegion lx ux ly uy := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-- Four-observation benchmark dataset `[(0, 10), (3, 12), (3, 14), (4, 14)]` in `[0, 4] × [8, 14]`
witnessing joint non-vacuity of all standing hypotheses and separating `\ell_x = 0` from
`\ell_y = 8`. -/
def benchmarkDataset : List (ℝ × ℝ) := [(0, 10), (3, 12), (3, 14), (4, 14)]

lemma benchmarkDataset_def : benchmarkDataset = [(0, 10), (3, 12), (3, 14), (4, 14)] := by rfl

private lemma benchmark_mem_feasibleRegion :
    ∀ p ∈ benchmarkDataset, p ∈ feasibleRegion 0 4 8 14 := by
  rw [benchmarkDataset_def]
  refine list_four_mem_feasibleRegion ?_ ?_ ?_ ?_ <;> (rw [mem_feasibleRegion]; norm_num)

private lemma benchmark_moments :
    let xB := listX benchmarkDataset; let yB := listY benchmarkDataset
    sampleMean xB = 5 / 2 ∧ sampleMean yB = 25 / 2 ∧
      sampleVariance xB = 9 / 4 ∧ sampleVariance yB = 11 / 4 ∧
      sampleCovariance xB yB = 9 / 4 ∧
      olsSlope xB yB = 1 ∧ olsIntercept xB yB = 10 ∧
      olsSlope yB xB = 9 / 11 ∧ olsIntercept yB xB = -85 / 11 := by
  dsimp only
  have hmx : sampleMean (listX benchmarkDataset) = 5 / 2 := by
    rw [benchmarkDataset_def, sampleMean_fin4]
    simp only [listX_apply]; norm_num
  have hmy : sampleMean (listY benchmarkDataset) = 25 / 2 := by
    rw [benchmarkDataset_def, sampleMean_fin4]
    simp only [listY_apply]; norm_num
  have hvx : sampleVariance (listX benchmarkDataset) = 9 / 4 := by
    rw [benchmarkDataset_def] at hmx ⊢; rw [sampleVariance_fin4, hmx]
    simp only [listX_apply]; norm_num
  have hvy : sampleVariance (listY benchmarkDataset) = 11 / 4 := by
    rw [benchmarkDataset_def] at hmy ⊢; rw [sampleVariance_fin4, hmy]
    simp only [listY_apply]; norm_num
  have hcov : sampleCovariance (listX benchmarkDataset) (listY benchmarkDataset) = 9 / 4 := by
    rw [benchmarkDataset_def] at hmx hmy ⊢; rw [sampleCovariance_fin4, hmx, hmy]
    simp only [listX_apply, listY_apply]; norm_num
  have hbx : olsSlope (listX benchmarkDataset) (listY benchmarkDataset) = 1 := by
    rw [olsSlope_def, hcov, hvx]; norm_num
  have hax : olsIntercept (listX benchmarkDataset) (listY benchmarkDataset) = 10 := by
    rw [olsIntercept_def, hmy, hbx, hmx]; norm_num
  have hby : olsSlope (listY benchmarkDataset) (listX benchmarkDataset) = 9 / 11 := by
    rw [olsSlope_def, sampleCovariance_comm, hcov, hvy]; norm_num
  have hay : olsIntercept (listY benchmarkDataset) (listX benchmarkDataset) = -85 / 11 := by
    rw [olsIntercept_def, hmx, hby, hmy]; norm_num
  exact ⟨hmx, hmy, hvx, hvy, hcov, hbx, hax, hby, hay⟩

private lemma benchmark_corr :
    0 < empiricalCorrelation (listX benchmarkDataset) (listY benchmarkDataset) ∧
      |empiricalCorrelation (listX benchmarkDataset) (listY benchmarkDataset)| < 1 := by
  obtain ⟨_, _, hvx, hvy, hcov, _⟩ := benchmark_moments
  have hsx : sampleStdDev (listX benchmarkDataset) = 3 / 2 := by
    rw [sampleStdDev_def, hvx, show (9 : ℝ) / 4 = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsy_pos : 0 < sampleStdDev (listY benchmarkDataset) := by
    rw [sampleStdDev_def, hvy]; positivity
  have hr_eq : empiricalCorrelation (listX benchmarkDataset) (listY benchmarkDataset) =
      (3 / 2) / sampleStdDev (listY benchmarkDataset) := by
    rw [empiricalCorrelation_def, hcov, hsx]; ring
  have hr_pos : 0 < empiricalCorrelation (listX benchmarkDataset) (listY benchmarkDataset) := by
    rw [hr_eq]; positivity
  have hsy_gt : 3 / 2 < sampleStdDev (listY benchmarkDataset) := by
    rw [sampleStdDev_def, hvy, show (3 : ℝ) / 2 = Real.sqrt (9 / 4) by
      rw [show (9 : ℝ) / 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hr_pos, by rw [abs_of_pos hr_pos, hr_eq, div_lt_one hsy_pos]; exact hsy_gt⟩

private lemma benchmark_rNext_formula (q : ℝ × ℝ) :
    rNext (listX benchmarkDataset) (listY benchmarkDataset) q =
      (45 / 4 + (q.1 - 5 / 2) * (q.2 - 25 / 2)) /
        Real.sqrt ((45 / 4 + (q.1 - 5 / 2) ^ 2) * (55 / 4 + (q.2 - 25 / 2) ^ 2)) := by
  have : Nonempty (Fin benchmarkDataset.length) := ⟨⟨0, by simp [benchmarkDataset_def]⟩⟩
  have hcard : (Fintype.card (Fin benchmarkDataset.length) : ℝ) + 1 = 5 := by
    rw [Fintype.card_fin, benchmarkDataset_def]; norm_num
  obtain ⟨hmx, hmy, hvx, hvy, hcov, _⟩ := benchmark_moments
  have hr := rNext_eq_welford_cov (listX benchmarkDataset) (listY benchmarkDataset) q
  dsimp only at hr; rw [hr, hcard, hmx, hmy, hvx, hvy, hcov]; ring_nf

private lemma benchmark_rNext_lt_opt {q : ℝ × ℝ}
    (h : 77 * (45 / 4 + (q.1 - 5 / 2) * (q.2 - 25 / 2)) ^ 2 <
        68 * ((45 / 4 + (q.1 - 5 / 2) ^ 2) * (55 / 4 + (q.2 - 25 / 2) ^ 2))) :
    rNext (listX benchmarkDataset) (listY benchmarkDataset) q <
      rNext (listX benchmarkDataset) (listY benchmarkDataset) (0, 85 / 9) := by
  have hopt_eq := benchmark_rNext_formula (0, 85 / 9)
  have hq_eq := benchmark_rNext_formula q
  set numQ := 45 / 4 + (q.1 - 5 / 2) * (q.2 - 25 / 2)
  set denQ := (45 / 4 + (q.1 - 5 / 2) ^ 2) * (55 / 4 + (q.2 - 25 / 2) ^ 2)
  have hdenQ : 0 < denQ := by positivity
  have hsqrtQ : 0 < Real.sqrt denQ := Real.sqrt_pos.mpr hdenQ
  have hnumOpt : (45 : ℝ) / 4 + (0 - 5 / 2) * (85 / 9 - 25 / 2) = 170 / 9 := by norm_num
  have hdenOpt : ((45 : ℝ) / 4 + (0 - 5 / 2) ^ 2) * (55 / 4 + (85 / 9 - 25 / 2) ^ 2) =
      32725 / 81 := by norm_num
  have hopt_pos : 0 < rNext (listX benchmarkDataset) (listY benchmarkDataset) (0, 85 / 9) := by
    rw [hopt_eq, hnumOpt, hdenOpt]; positivity
  have hopt_sq :
      rNext (listX benchmarkDataset) (listY benchmarkDataset) (0, 85 / 9) ^ 2 = 68 / 77 := by
    rw [hopt_eq, hnumOpt, hdenOpt, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases le_or_gt numQ 0 with hle | hgt
  · exact (hq_eq ▸ div_nonpos_of_nonpos_of_nonneg hle hsqrtQ.le).trans_lt hopt_pos
  · have hq_pos : 0 < rNext (listX benchmarkDataset) (listY benchmarkDataset) q :=
      hq_eq ▸ div_pos hgt hsqrtQ
    have hlt_sq : rNext (listX benchmarkDataset) (listY benchmarkDataset) q ^ 2 <
        rNext (listX benchmarkDataset) (listY benchmarkDataset) (0, 85 / 9) ^ 2 := by
      rw [hq_eq, div_pow, Real.sq_sqrt hdenQ.le, hopt_sq, div_lt_div_iff₀ hdenQ (by norm_num)]
      linarith
    nlinarith [hq_pos, hopt_pos]

private lemma max_abs_sub_pos_of_ne {a b : ℝ} (hab : a ≠ b) (c : ℝ) :
    0 < max |c - a| |c - b| := by
  by_contra hle; push Not at hle
  have ha := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
  have hb := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
  exact hab (by linarith)

/-- Joint intended-domain non-vacuity verification on `benchmarkDataset` and
`feasibleRegion 0 4 8 14`: all dataset-size, box-membership, positive-variance, and interior
correlation hypotheses hold simultaneously, both primary sensitivities are strictly positive, and
`computePrimarySensitivities` returns `(primarySensitivityR, primarySensitivityP)`. -/
theorem benchmarkDataset_nonvacuity :
    let xB := listX benchmarkDataset; let yB := listY benchmarkDataset
    let FB := feasibleRegion 0 4 8 14
    3 ≤ benchmarkDataset.length ∧
      (∀ p ∈ benchmarkDataset, p ∈ FB) ∧
      (∀ i, (xB i, yB i) ∈ FB) ∧
      sampleVariance xB = 9 / 4 ∧ 0 < sampleVariance xB ∧
      sampleVariance yB = 11 / 4 ∧ 0 < sampleVariance yB ∧
      0 < empiricalCorrelation xB yB ∧ |empiricalCorrelation xB yB| < 1 ∧
      0 < primarySensitivityR xB yB FB ∧ 0 < primarySensitivityP xB yB FB ∧
      computePrimarySensitivities benchmarkDataset 0 4 8 14 =
        (primarySensitivityR xB yB FB, primarySensitivityP xB yB FB) := by
  dsimp only
  set xB := listX benchmarkDataset; set yB := listY benchmarkDataset
  set FB := feasibleRegion 0 4 8 14
  have hlen : 3 ≤ benchmarkDataset.length := by rw [benchmarkDataset_def]; decide
  have hmem := benchmark_mem_feasibleRegion
  have hD := listXY_mem_feasibleRegion hmem
  obtain ⟨_, _, hvx, hvy, _⟩ := benchmark_moments
  have hx_pos : 0 < sampleVariance xB := by rw [hvx]; norm_num
  have hy_pos : 0 < sampleVariance yB := by rw [hvy]; norm_num
  obtain ⟨hr_pos, hr_abs⟩ := benchmark_corr
  have hcard3 : 3 ≤ Fintype.card (Fin benchmarkDataset.length) := by
    rw [Fintype.card_fin, benchmarkDataset_def]; decide
  have hc1 : ((0 : ℝ), (8 : ℝ)) ∈ feasibleCandidates xB yB 0 4 8 14 := by
    rw [feasibleCandidates_def, Finset.mem_union, cornerPoints_def]; simp
  have hc2 : ((0 : ℝ), (14 : ℝ)) ∈ feasibleCandidates xB yB 0 4 8 14 := by
    rw [feasibleCandidates_def, Finset.mem_union, cornerPoints_def]; simp
  have hr1_eq := benchmark_rNext_formula (0, 8)
  have hr2_eq := benchmark_rNext_formula (0, 14)
  have hr1_pos : 0 < rNext xB yB (0, 8) := by
    rw [hr1_eq, show (45 : ℝ) / 4 + (0 - 5 / 2) * (8 - 25 / 2) = 45 / 2 by norm_num,
      show ((45 : ℝ) / 4 + (0 - 5 / 2) ^ 2) * (55 / 4 + (8 - 25 / 2) ^ 2) = 595 by norm_num]
    positivity
  have hr2_pos : 0 < rNext xB yB (0, 14) := by
    rw [hr2_eq, show (45 : ℝ) / 4 + (0 - 5 / 2) * (14 - 25 / 2) = 15 / 2 by norm_num,
      show ((45 : ℝ) / 4 + (0 - 5 / 2) ^ 2) * (55 / 4 + (14 - 25 / 2) ^ 2) = 280 by norm_num]
    positivity
  have hr_sq_lt : rNext xB yB (0, 14) ^ 2 < rNext xB yB (0, 8) ^ 2 := by
    rw [hr1_eq, hr2_eq, div_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
        (45 / 4 + (0 - 5 / 2) ^ 2) * (55 / 4 + (14 - 25 / 2) ^ 2)),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
        (45 / 4 + (0 - 5 / 2) ^ 2) * (55 / 4 + (8 - 25 / 2) ^ 2))]
    norm_num
  have hr2_lt_r1 : rNext xB yB (0, 14) < rNext xB yB (0, 8) := by nlinarith
  have hsensR_pos : 0 < primarySensitivityR xB yB FB := by
    rw [primarySensitivityR_eq_sup'_feasibleCandidates hD hx_pos hy_pos]
    exact (max_abs_sub_pos_of_ne hr2_lt_r1.ne (empiricalCorrelation xB yB)).trans_le (max_le
      (Finset.le_sup' (f := fun q ↦ |empiricalCorrelation xB yB - rNext xB yB q|) hc2)
      (Finset.le_sup' (f := fun q ↦ |empiricalCorrelation xB yB - rNext xB yB q|) hc1))
  have hp_lt : pNext xB yB (0, 8) < pNext xB yB (0, 14) := by
    rw [pNext_lt_iff_abs_gt (by omega : 2 ≤ Fintype.card (Fin benchmarkDataset.length)),
      abs_of_pos hr2_pos, abs_of_pos hr1_pos]
    exact hr2_lt_r1
  have hsensP_pos : 0 < primarySensitivityP xB yB FB := by
    have hp_eq := primarySensitivityP_eq_feasibleCandidates hcard3 hD hx_pos hy_pos
    dsimp only at hp_eq
    have hraw_pos : 0 < (feasibleCandidates xB yB 0 4 8 14).sup'
        (feasibleCandidates_nonempty xB yB 0 4 8 14)
        (fun q ↦ |datasetPValue xB yB - pNext xB yB q|) :=
      (max_abs_sub_pos_of_ne hp_lt.ne (datasetPValue xB yB)).trans_le
        (max_le (Finset.le_sup' (f := fun q ↦ |datasetPValue xB yB - pNext xB yB q|) hc1)
          (Finset.le_sup' (f := fun q ↦ |datasetPValue xB yB - pNext xB yB q|) hc2))
    rw [hp_eq]; split_ifs
    · exact hraw_pos.trans_le (le_max_left _ _)
    · exact hraw_pos
  exact ⟨hlen, hmem, hD, hvx, hx_pos, hvy, hy_pos, hr_pos, hr_abs, hsensR_pos, hsensP_pos,
    computePrimarySensitivities_correct hlen hmem hx_pos hy_pos⟩

/-- Unrepaired lower-left vertical intersection point `(\ell_x, \hat{\beta}_{y,n}^{-1}
(\ell_y - \hat{\alpha}_{y,n}))` evaluating `\ell_y - \hat{\alpha}_{y,n}` instead of
`\ell_x - \hat{\alpha}_{y,n}`. -/
def interYLowerLiteral {ι : Type*} [Fintype ι] (x y : ι → ℝ) (lx ly : ℝ) : ℝ × ℝ :=
  (lx, (olsSlope y x)⁻¹ * (ly - olsIntercept y x))

lemma interYLowerLiteral_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) (lx ly : ℝ) :
    interYLowerLiteral x y lx ly = (lx, (olsSlope y x)⁻¹ * (ly - olsIntercept y x)) := by rfl

/-- Intersection candidate set `\mathcal{I}_{n-1}` substituting `interYLowerLiteral` for
`interYLower`. -/
def intersectionPointsLiteral {ι : Type*} [Fintype ι] (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    Finset (ℝ × ℝ) :=
  (if olsSlope x y = 0 then ∅ else {interXLower x y ly, interXUpper x y uy}) ∪
    (if olsSlope y x = 0 then ∅ else {interYLowerLiteral x y lx ly, interYUpper x y ux})

lemma intersectionPointsLiteral_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    intersectionPointsLiteral x y lx ux ly uy =
      (if olsSlope x y = 0 then ∅ else {interXLower x y ly, interXUpper x y uy}) ∪
        (if olsSlope y x = 0 then ∅ else {interYLowerLiteral x y lx ly, interYUpper x y ux}) := by
  rfl

/-- On `benchmarkDataset` over `feasibleRegion 0 4 8 14`, `(0, 85 / 9) = interYLower xB yB 0` is
the unique global maximizer of `rNext` on `feasibleRegion 0 4 8 14`, yet lies outside
`cornerPoints 0 4 8 14 ∪ intersectionPointsLiteral`. -/
theorem counterexample_def_inter_literal :
    let xB := listX benchmarkDataset; let yB := listY benchmarkDataset
    let FB := feasibleRegion 0 4 8 14
    interYLower xB yB 0 = (0, (85 : ℝ) / 9) ∧
      (0, (85 : ℝ) / 9) ∈ FB ∧
      IsMaxOn (rNext xB yB) FB (0, (85 : ℝ) / 9) ∧
      (∀ q ∈ FB, IsMaxOn (rNext xB yB) FB q → q = (0, (85 : ℝ) / 9)) ∧
      (0, (85 : ℝ) / 9) ∉
        cornerPoints 0 4 8 14 ∪ intersectionPointsLiteral xB yB 0 4 8 14 ∧
      ¬ ∃ q ∈ ((cornerPoints 0 4 8 14 ∪
          intersectionPointsLiteral xB yB 0 4 8 14 : Finset (ℝ × ℝ)) :
          Set (ℝ × ℝ)) ∩ FB,
        IsMaxOn (rNext xB yB) FB q := by
  dsimp only
  set xB := listX benchmarkDataset; set yB := listY benchmarkDataset
  set FB := feasibleRegion 0 4 8 14
  have hD := listXY_mem_feasibleRegion benchmark_mem_feasibleRegion
  obtain ⟨_, _, hvx, hvy, _, hbx, hax, hby, hay⟩ := benchmark_moments
  have hx_pos : 0 < sampleVariance xB := by rw [hvx]; norm_num
  have hy_pos : 0 < sampleVariance yB := by rw [hvy]; norm_num
  obtain ⟨_, hr_abs⟩ := benchmark_corr
  have hinterY : interYLower xB yB 0 = (0, (85 : ℝ) / 9) := by
    rw [interYLower_def, hby, hay]; norm_num
  have hopt_mem : ((0 : ℝ), (85 : ℝ) / 9) ∈ FB := by rw [mem_feasibleRegion]; norm_num
  have hinter_eq : intersectionPoints xB yB 0 4 8 14 =
      {(-2, 8), (4, 14), (0, 85 / 9), (4, 43 / 3)} := by
    rw [intersectionPoints_eq_of_slopes_ne_zero (by rw [hbx]; norm_num) (by rw [hby]; norm_num),
      interXLower_def, interXUpper_def, interYLower_def, interYUpper_def, hbx, hax, hby, hay]
    norm_num
  have hlt1 : rNext xB yB (0, 8) < rNext xB yB (0, 85 / 9) := benchmark_rNext_lt_opt (by norm_num)
  have hlt2 : rNext xB yB (0, 14) < rNext xB yB (0, 85 / 9) := benchmark_rNext_lt_opt (by norm_num)
  have hlt3 : rNext xB yB (4, 8) < rNext xB yB (0, 85 / 9) := benchmark_rNext_lt_opt (by norm_num)
  have hlt4 : rNext xB yB (4, 14) < rNext xB yB (0, 85 / 9) := benchmark_rNext_lt_opt (by norm_num)
  have huniq : ∀ q ∈ FB, IsMaxOn (rNext xB yB) FB q → q = (0, 85 / 9) := by
    intro q hqF hmax
    have hcand := isMaxOn_rNext_mem_candidates_of_abs_lt_one hD hx_pos hy_pos hr_abs hqF hmax
    have hge : rNext xB yB (0, 85 / 9) ≤ rNext xB yB q := hmax hopt_mem
    rw [cornerPoints_def, hinter_eq] at hcand
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcand
    rcases hcand with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · linarith
    · linarith
    · linarith
    · linarith
    · exfalso; rw [mem_feasibleRegion] at hqF; norm_num at hqF
    · linarith
    · rfl
    · exfalso; rw [mem_feasibleRegion] at hqF; norm_num at hqF
  obtain ⟨q₀, hq₀C, hmax₀⟩ := exists_isMaxOn_feasibleCandidates_rNext hD hx_pos hy_pos
  have hq₀F : q₀ ∈ FB := feasibleCandidates_subset_feasibleRegion (by norm_num) (by norm_num)
    (Finset.mem_coe.mpr hq₀C)
  have hopt_max : IsMaxOn (rNext xB yB) FB (0, 85 / 9) := huniq q₀ hq₀F hmax₀ ▸ hmax₀
  have hinterLit_eq : intersectionPointsLiteral xB yB 0 4 8 14 =
      {(-2, 8), (4, 14), (0, 173 / 9), (4, 43 / 3)} := by
    rw [intersectionPointsLiteral_def, ite_eq_right (by rw [hbx]; norm_num),
      ite_eq_right (by rw [hby]; norm_num), interXLower_def, interXUpper_def,
      interYLowerLiteral_def, interYUpper_def, hbx, hax, hby, hay]
    ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; norm_num; tauto
  have hnot_mem : ((0 : ℝ), (85 : ℝ) / 9) ∉
      cornerPoints 0 4 8 14 ∪ intersectionPointsLiteral xB yB 0 4 8 14 := by
    rw [cornerPoints_def, hinterLit_eq]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; norm_num
  have hno_cand : ¬ ∃ q ∈ ((cornerPoints 0 4 8 14 ∪
        intersectionPointsLiteral xB yB 0 4 8 14 : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ∩ FB,
      IsMaxOn (rNext xB yB) FB q := by
    rintro ⟨q, ⟨hqLit, hqF⟩, hmax⟩
    rw [Finset.mem_coe, huniq q hqF hmax] at hqLit; exact hnot_mem hqLit
  exact ⟨hinterY, hopt_mem, hopt_max, huniq, hnot_mem, hno_cand⟩

end NonVacuityAndInterCounterexample

/-! ### 3. Discrepancy Counterexample for Unrepaired Pseudocode -/

section LiteralAlgorithmCounterexample

private lemma sup'_four {s : Finset (ℝ × ℝ)} {hne : s.Nonempty} {a b c d : ℝ × ℝ}
    (hs : s = {a, b, c, d}) (f : ℝ × ℝ → ℝ) :
    s.sup' hne f = max (f a) (max (f b) (max (f c) (f d))) := by subst hs; simp

/-- Direct transcription of the unrepaired pseudocode, retaining standard-deviation denominators
for `\hat{\beta}_{x,n}, \hat{\beta}_{y,n}`, omitted `\bar{x}_n` factor in `\hat{\alpha}_{x,n}`,
conjunctive boundary guards `y = \ell_y \land y = u_y` and `x = \ell_x \land x = u_x`, omitted
`r_n` factor in the numerator of `r_{n+1}`, and identical sample-size argument `n`
(`\mathrm{df} = n - 2`) in both Student's t evaluations. -/
def computePrimarySensitivitiesLiteral (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) : ℝ × ℝ :=
  let m := welfordOnline D
  let betaX := m.covXY / m.stdX; let betaY := m.covXY / m.stdY
  let alphaX := m.meanY - betaX; let alphaY := m.meanX - betaY * m.meanY
  let iX : Finset (ℝ × ℝ) := if ly = uy then {((betaX)⁻¹ * (ly - alphaX), ly)} else ∅
  let iY : Finset (ℝ × ℝ) := if lx = ux then {(lx, (betaY)⁻¹ * (lx - alphaY))} else ∅
  let interFeas := (iX ∪ iY).filter fun q ↦ (lx ≤ q.1 ∧ q.1 ≤ ux) ∧ (ly ≤ q.2 ∧ q.2 ≤ uy)
  let cands := cornerPoints lx ux ly uy ∪ interFeas
  let hne : cands.Nonempty :=
    ⟨(lx, ly), Finset.mem_union_left _ (cornerPoints_def lx ux ly uy ▸ Finset.mem_insert_self _ _)⟩
  let rNextLit := fun q : ℝ × ℝ ↦
    (((m.count : ℝ) + 1) * m.stdX * m.stdY + (q.1 - m.meanX) * (q.2 - m.meanY)) /
      Real.sqrt ((((m.count : ℝ) + 1) * m.stdX ^ 2 + (q.1 - m.meanX) ^ 2) *
        (((m.count : ℝ) + 1) * m.stdY ^ 2 + (q.2 - m.meanY) ^ 2))
  let pNextLit := fun q : ℝ × ℝ ↦ corrPValue ((m.count : ℝ) - 2) (rNextLit q)
  let rCur := m.covXY / (m.stdX * m.stdY)
  let pCur := corrPValue ((m.count : ℝ) - 2) rCur
  let deltaR := cands.sup' hne (fun q ↦ |rCur - rNextLit q|)
  let rawDeltaP := cands.sup' hne (fun q ↦ |pCur - pNextLit q|)
  let minR := cands.inf' hne rNextLit; let maxR := cands.sup' hne rNextLit
  let deltaP := if minR ≤ 0 ∧ 0 ≤ maxR then max rawDeltaP (1 - pCur) else rawDeltaP
  (deltaR, deltaP)

lemma computePrimarySensitivitiesLiteral_def (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) :
    computePrimarySensitivitiesLiteral D lx ux ly uy =
      let m := welfordOnline D
      let betaX := m.covXY / m.stdX; let betaY := m.covXY / m.stdY
      let alphaX := m.meanY - betaX; let alphaY := m.meanX - betaY * m.meanY
      let iX : Finset (ℝ × ℝ) := if ly = uy then {((betaX)⁻¹ * (ly - alphaX), ly)} else ∅
      let iY : Finset (ℝ × ℝ) := if lx = ux then {(lx, (betaY)⁻¹ * (lx - alphaY))} else ∅
      let interFeas := (iX ∪ iY).filter fun q ↦ (lx ≤ q.1 ∧ q.1 ≤ ux) ∧ (ly ≤ q.2 ∧ q.2 ≤ uy)
      let cands := cornerPoints lx ux ly uy ∪ interFeas
      let hne : cands.Nonempty :=
        ⟨(lx, ly),
          Finset.mem_union_left _ (cornerPoints_def lx ux ly uy ▸ Finset.mem_insert_self _ _)⟩
      let rNextLit := fun q : ℝ × ℝ ↦
        (((m.count : ℝ) + 1) * m.stdX * m.stdY + (q.1 - m.meanX) * (q.2 - m.meanY)) /
          Real.sqrt ((((m.count : ℝ) + 1) * m.stdX ^ 2 + (q.1 - m.meanX) ^ 2) *
            (((m.count : ℝ) + 1) * m.stdY ^ 2 + (q.2 - m.meanY) ^ 2))
      let pNextLit := fun q : ℝ × ℝ ↦ corrPValue ((m.count : ℝ) - 2) (rNextLit q)
      let rCur := m.covXY / (m.stdX * m.stdY)
      let pCur := corrPValue ((m.count : ℝ) - 2) rCur
      let deltaR := cands.sup' hne (fun q ↦ |rCur - rNextLit q|)
      let rawDeltaP := cands.sup' hne (fun q ↦ |pCur - pNextLit q|)
      let minR := cands.inf' hne rNextLit; let maxR := cands.sup' hne rNextLit
      let deltaP := if minR ≤ 0 ∧ 0 ≤ maxR then max rawDeltaP (1 - pCur) else rawDeltaP
      (deltaR, deltaP) := by rfl

/-- Balanced 4-point orthogonal dataset `[(-1, -1), (-1, 1), (1, -1), (1, 1)]` in `[-1, 1]^2`
with zero sample means, unit sample variances, and zero sample covariance. -/
def orthogonalDataset : List (ℝ × ℝ) := [(-1, -1), (-1, 1), (1, -1), (1, 1)]

lemma orthogonalDataset_def :
    orthogonalDataset = [(-1, -1), (-1, 1), (1, -1), (1, 1)] := by rfl

private lemma orthogonal_mem_feasibleRegion :
    ∀ p ∈ orthogonalDataset, p ∈ feasibleRegion (-1) 1 (-1) 1 := by
  rw [orthogonalDataset_def]
  refine list_four_mem_feasibleRegion ?_ ?_ ?_ ?_ <;> (rw [mem_feasibleRegion]; norm_num)

private lemma orthogonal_moments :
    let xO := listX orthogonalDataset; let yO := listY orthogonalDataset
    sampleMean xO = 0 ∧ sampleMean yO = 0 ∧
      sampleVariance xO = 1 ∧ sampleVariance yO = 1 ∧
      sampleStdDev xO = 1 ∧ sampleStdDev yO = 1 ∧
      sampleCovariance xO yO = 0 ∧ empiricalCorrelation xO yO = 0 := by
  dsimp only
  have hmx : sampleMean (listX orthogonalDataset) = 0 := by
    rw [orthogonalDataset_def, sampleMean_fin4]; simp only [listX_apply]; norm_num
  have hmy : sampleMean (listY orthogonalDataset) = 0 := by
    rw [orthogonalDataset_def, sampleMean_fin4]; simp only [listY_apply]; norm_num
  have hvx : sampleVariance (listX orthogonalDataset) = 1 := by
    rw [orthogonalDataset_def] at hmx ⊢; rw [sampleVariance_fin4, hmx]
    simp only [listX_apply]; norm_num
  have hvy : sampleVariance (listY orthogonalDataset) = 1 := by
    rw [orthogonalDataset_def] at hmy ⊢; rw [sampleVariance_fin4, hmy]
    simp only [listY_apply]; norm_num
  have hsx : sampleStdDev (listX orthogonalDataset) = 1 := by
    rw [sampleStdDev_def, hvx, Real.sqrt_one]
  have hsy : sampleStdDev (listY orthogonalDataset) = 1 := by
    rw [sampleStdDev_def, hvy, Real.sqrt_one]
  have hcov : sampleCovariance (listX orthogonalDataset) (listY orthogonalDataset) = 0 := by
    rw [orthogonalDataset_def] at hmx hmy ⊢; rw [sampleCovariance_fin4, hmx, hmy]
    simp only [listX_apply, listY_apply]; norm_num
  have hcorr : empiricalCorrelation (listX orthogonalDataset) (listY orthogonalDataset) = 0 := by
    rw [empiricalCorrelation_def, hcov, zero_div]
  exact ⟨hmx, hmy, hvx, hvy, hsx, hsy, hcov, hcorr⟩

private lemma orthogonal_rNext_formula (q : ℝ × ℝ) :
    rNext (listX orthogonalDataset) (listY orthogonalDataset) q =
      (q.1 * q.2) / Real.sqrt ((5 + q.1 ^ 2) * (5 + q.2 ^ 2)) := by
  have : Nonempty (Fin orthogonalDataset.length) := ⟨⟨0, by simp [orthogonalDataset_def]⟩⟩
  have hcard : (Fintype.card (Fin orthogonalDataset.length) : ℝ) + 1 = 5 := by
    rw [Fintype.card_fin, orthogonalDataset_def]; norm_num
  obtain ⟨hmx, hmy, hvx, hvy, _, _, hcov, _⟩ := orthogonal_moments
  have hr := rNext_eq_welford_cov (listX orthogonalDataset) (listY orthogonalDataset) q
  dsimp only at hr; rw [hr, hcard, hmx, hmy, hvx, hvy, hcov]; ring_nf

/-- Counterexample showing that the literal pseudocode `computePrimarySensitivitiesLiteral` fails
on `orthogonalDataset` over `feasibleRegion (-1) 1 (-1) 1`: under all standing assumptions, the
true primary sensitivities are `primarySensitivityR = 1 / 6` and
`primarySensitivityP = 1 - corrPValue 3 (1 / 6) < 1`, whereas `computePrimarySensitivitiesLiteral`
returns `(1, 1)`. -/
theorem counterexample_algorithm_literal :
    let xO := listX orthogonalDataset; let yO := listY orthogonalDataset
    let FO := feasibleRegion (-1) 1 (-1) 1
    3 ≤ orthogonalDataset.length ∧
      (∀ p ∈ orthogonalDataset, p ∈ FO) ∧
      0 < sampleVariance xO ∧ 0 < sampleVariance yO ∧
      |empiricalCorrelation xO yO| < 1 ∧ (-1 : ℝ) < 1 ∧
      primarySensitivityR xO yO FO = 1 / 6 ∧
      primarySensitivityP xO yO FO = 1 - corrPValue 3 (1 / 6) ∧
      primarySensitivityP xO yO FO < 1 ∧
      computePrimarySensitivitiesLiteral orthogonalDataset (-1) 1 (-1) 1 = (1, 1) ∧
      (computePrimarySensitivitiesLiteral orthogonalDataset (-1) 1 (-1) 1).1 ≠
        primarySensitivityR xO yO FO ∧
      (computePrimarySensitivitiesLiteral orthogonalDataset (-1) 1 (-1) 1).2 ≠
        primarySensitivityP xO yO FO := by
  dsimp only
  set xO := listX orthogonalDataset; set yO := listY orthogonalDataset
  set FO := feasibleRegion (-1) 1 (-1) 1
  have hlen : 3 ≤ orthogonalDataset.length := by rw [orthogonalDataset_def]; decide
  have hne : orthogonalDataset ≠ [] := by rw [orthogonalDataset_def]; simp
  have hmem := orthogonal_mem_feasibleRegion
  have hD := listXY_mem_feasibleRegion hmem
  obtain ⟨hmx, hmy, hvx, hvy, hsx, hsy, hcov, hcorr⟩ := orthogonal_moments
  have hx_pos : 0 < sampleVariance xO := by rw [hvx]; norm_num
  have hy_pos : 0 < sampleVariance yO := by rw [hvy]; norm_num
  have hr_abs : |empiricalCorrelation xO yO| < 1 := by rw [hcorr]; norm_num
  have hcands_eq : feasibleCandidates xO yO (-1) 1 (-1) 1 =
      {(-1, -1), (-1, 1), (1, -1), (1, 1)} := by
    have hbx : olsSlope xO yO = 0 := by rw [olsSlope_def, hcov, zero_div]
    have hby : olsSlope yO xO = 0 := by rw [olsSlope_def, sampleCovariance_comm, hcov, zero_div]
    rw [feasibleCandidates_def, feasibleIntersections_def, intersectionPoints_def,
      ite_eq_left hbx, ite_eq_left hby, Finset.empty_union, Finset.filter_empty, Finset.union_empty,
      cornerPoints_def]
  have hsqrt36 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr_corners :
      rNext xO yO (-1, -1) = 1 / 6 ∧ rNext xO yO (-1, 1) = -(1 / 6) ∧
      rNext xO yO (1, -1) = -(1 / 6) ∧ rNext xO yO (1, 1) = 1 / 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [orthogonal_rNext_formula]; norm_num [hsqrt36])
  have hsensR : primarySensitivityR xO yO FO = 1 / 6 := by
    rw [primarySensitivityR_eq_sup'_feasibleCandidates hD hx_pos hy_pos, sup'_four hcands_eq,
      hcorr, hr_corners.1, hr_corners.2.1, hr_corners.2.2.1, hr_corners.2.2.2]
    norm_num
  have hcard3 : 3 ≤ Fintype.card (Fin orthogonalDataset.length) := by
    rw [Fintype.card_fin, orthogonalDataset_def]; decide
  have hcard_val : (Fintype.card (Fin orthogonalDataset.length) : ℝ) = 4 := by
    rw [Fintype.card_fin, orthogonalDataset_def]; norm_num
  have hpCur : datasetPValue xO yO = 1 := by
    rw [datasetPValue_def, hcard_val, hcorr, show (4 : ℝ) - 2 = 2 by norm_num]
    exact corrPValue_zero (by norm_num)
  have hp_pos : 0 < corrPValue 3 (1 / 6) := by
    have hlt := corrPValue_strictAnti_abs (ν := 3) (r₁ := 1 / 6) (r₂ := 1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [corrPValue_one] using hlt
  have hp_le1 : corrPValue 3 (1 / 6) ≤ 1 := corrPValue_le_one (by norm_num) (1 / 6)
  have hsensP : primarySensitivityP xO yO FO = 1 - corrPValue 3 (1 / 6) := by
    have hp_eq := primarySensitivityP_eq_feasibleCandidates hcard3 hD hx_pos hy_pos
    dsimp only at hp_eq
    have hraw : (feasibleCandidates xO yO (-1) 1 (-1) 1).sup'
          (feasibleCandidates_nonempty xO yO (-1) 1 (-1) 1)
          (fun q ↦ |datasetPValue xO yO - pNext xO yO q|) = 1 - corrPValue 3 (1 / 6) := by
      rw [sup'_four hcands_eq]
      simp only [pNext_def, hcard_val, show (4 : ℝ) - 1 = 3 by norm_num, hpCur, hr_corners.1,
        hr_corners.2.1, hr_corners.2.2.1, hr_corners.2.2.2, corrPValue_neg,
        abs_of_nonneg (sub_nonneg.mpr hp_le1), max_self]
    rw [hp_eq, hraw, hpCur, sub_self]; split_ifs
    · exact max_eq_left (sub_nonneg.mpr hp_le1)
    · rfl
  have hsensP_lt : primarySensitivityP xO yO FO < 1 := by linarith
  have hlit : computePrimarySensitivitiesLiteral orthogonalDataset (-1) 1 (-1) 1 = (1, 1) := by
    have hw := welfordOnline_correct hne
    have hlen4 : orthogonalDataset.length = 4 := by rw [orthogonalDataset_def]; rfl
    rw [hmx, hmy, hsx, hsy, hcov] at hw; rw [hlen4] at hw
    rw [computePrimarySensitivitiesLiteral_def, hw]; dsimp only
    set iX : Finset (ℝ × ℝ) := if (-1 : ℝ) = 1 then
      {(((0 : ℝ) / 1)⁻¹ * (-1 - (0 - 0 / 1)), (-1 : ℝ))} else ∅
    set iY : Finset (ℝ × ℝ) := if (-1 : ℝ) = 1 then
      {((-1 : ℝ), ((0 : ℝ) / 1)⁻¹ * (-1 - (0 - 0 / 1 * 0)))} else ∅
    have hiX : iX = ∅ := ite_eq_right (by norm_num)
    have hiY : iY = ∅ := ite_eq_right (by norm_num)
    set cLit := cornerPoints (-1) 1 (-1) 1 ∪
      (iX ∪ iY).filter (fun q : ℝ × ℝ ↦ ((-1 ≤ q.1 ∧ q.1 ≤ 1) ∧ -1 ≤ q.2 ∧ q.2 ≤ 1))
    have hcLit_eq : cLit = {(-1, -1), (-1, 1), (1, -1), (1, 1)} := by
      rw [show cLit = cornerPoints (-1) 1 (-1) 1 ∪ _ from rfl, hiX, hiY, Finset.empty_union,
        Finset.filter_empty, Finset.union_empty, cornerPoints_def]
    set rLit : ℝ × ℝ → ℝ := fun q ↦
      (((4 : ℕ) + 1) * (1 : ℝ) * 1 + (q.1 - 0) * (q.2 - 0)) /
        Real.sqrt ((((4 : ℕ) + 1) * (1 : ℝ) ^ 2 + (q.1 - 0) ^ 2) *
          (((4 : ℕ) + 1) * (1 : ℝ) ^ 2 + (q.2 - 0) ^ 2))
    have hrLit_vals : rLit (-1, -1) = 1 ∧ rLit (-1, 1) = 2 / 3 ∧
        rLit (1, -1) = 2 / 3 ∧ rLit (1, 1) = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [rLit]; norm_num [hsqrt36])
    have hp0 : corrPValue (((4 : ℕ) : ℝ) - 2) ((0 : ℝ) / (1 * 1)) = 1 := by
      rw [show ((4 : ℕ) : ℝ) - 2 = 2 by norm_num, show (0 : ℝ) / (1 * 1) = 0 by norm_num]
      exact corrPValue_zero (by norm_num)
    have hp23 : corrPValue 2 (2 / 3) ∈ Set.Icc 0 1 := corrPValue_mem_Icc (by norm_num) (2 / 3)
    set hneLit : cLit.Nonempty :=
      ⟨(-1, -1), Finset.mem_union_left _ (cornerPoints_def (-1) 1 (-1) 1 ▸
        Finset.mem_insert_self _ _)⟩
    have hdeltaR : cLit.sup' hneLit (fun q ↦ |(0 : ℝ) / (1 * 1) - rLit q|) = 1 := by
      rw [sup'_four hcLit_eq, hrLit_vals.1, hrLit_vals.2.1, hrLit_vals.2.2.1, hrLit_vals.2.2.2]
      norm_num
    have hrawP : cLit.sup' hneLit
        (fun q ↦ |corrPValue (((4 : ℕ) : ℝ) - 2) ((0 : ℝ) / (1 * 1)) -
          corrPValue (((4 : ℕ) : ℝ) - 2) (rLit q)|) = 1 := by
      have habs : |1 - corrPValue 2 (2 / 3)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hp23.2], by linarith [hp23.1]⟩
      rw [sup'_four hcLit_eq, hp0, show ((4 : ℕ) : ℝ) - 2 = 2 by norm_num, hrLit_vals.1,
        hrLit_vals.2.1, hrLit_vals.2.2.1, hrLit_vals.2.2.2, corrPValue_one, sub_zero, abs_one]
      exact max_eq_left (max_le habs (max_le habs le_rfl))
    rw [hdeltaR, hrawP, hp0, sub_self]; split_ifs <;> norm_num
  refine ⟨hlen, hmem, hx_pos, hy_pos, hr_abs, by norm_num, hsensR, hsensP, hsensP_lt, hlit, ?_, ?_⟩
  · rw [hlit, hsensR]; norm_num
  · rw [hlit]; exact hsensP_lt.ne'

end LiteralAlgorithmCounterexample

end Papers.arxiv_2405_14686
