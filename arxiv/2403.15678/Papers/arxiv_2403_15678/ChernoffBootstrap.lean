module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2403_15678.Bisection

/-!
# Chernoff Conservativeness Tail Bounds and Bootstrap Probability Estimation

Probabilistic upper-tail Chernoff bounds, centered two-sided conservativeness criteria, and
nonparametric bootstrap positivity estimators from Sections 3.2–3.4 of `arXiv:2403.15678v1`,
formalized in Lean under standard Lean axioms.

## Main declarations

* `Chernoff.integrablePosRates`, `Chernoff.chernoffBoundReal`,
  `Chernoff.measureReal_gt_le_mgf_mul_exp`, `Chernoff.measureReal_ge_le_chernoffBoundReal`,
  `Chernoff.measureReal_gt_le_chernoffBoundReal`, `Chernoff.measureReal_gt_le_sInf_mgf_Ioi`,
  `Chernoff.measureReal_gt_le_sInf_mgf_of_mem_Icc`, `Chernoff.measure_gt_le_iInf_lintegral_exp`.
* `Chernoff.centeredChernoffPop`, `Chernoff.centeredChernoffEmp`,
  `Chernoff.centeredChernoffEmp_eq_chernoffBoundReal_empiricalMeasure`,
  `Chernoff.measureReal_abs_sub_gt_le_centeredChernoffPop`,
  `Chernoff.one_sub_centeredChernoffPop_le_measureReal_abs_sub_lt`,
  `Chernoff.one_sub_centeredChernoffPop_le_measureReal_pos`,
  `Chernoff.one_sub_centeredChernoffPop_integral_le_measureReal_pos`,
  `Chernoff.centeredChernoffEmp_anti`,
  `Chernoff.centeredChernoffEmp_eq_zero_of_forall_lt`,
  `Chernoff.tendsto_one_sub_centeredChernoffEmp_atTop`,
  `Chernoff.casmTailIter_centeredChernoffEmp_eq_bisectionIter`.
* `Chernoff.empiricalPosProb`, `Chernoff.bootstrapPosProb`,
  `Chernoff.integral_empiricalPosProb_bootstrapSampleLaw`,
  `Chernoff.integral_bootstrapPosProb_pi_bootstrapSampleLaw`,
  `Chernoff.integral_empiricalPosProb_pi`.

## Source correspondence

* Section 3.2 (`draft.tex:361-366`): `Chernoff.integrablePosRates`, `Chernoff.chernoffBoundReal`,
  `Chernoff.measureReal_gt_le_chernoffBoundReal`, `Chernoff.measureReal_gt_le_sInf_mgf_Ioi`,
  `Chernoff.measureReal_gt_le_sInf_mgf_of_mem_Icc`, `Chernoff.measure_gt_le_iInf_lintegral_exp`.
* Section 3.2 (`\label{eq:approxMoment}`, `\label{algo:casm}`, `draft.tex:369-405`):
  `Chernoff.centeredChernoffPop`, `Chernoff.centeredChernoffEmp`,
  `Chernoff.centeredChernoffEmp_eq_chernoffBoundReal_empiricalMeasure`,
  `Chernoff.one_sub_centeredChernoffPop_le_measureReal_pos`,
  `Chernoff.one_sub_centeredChernoffPop_integral_le_measureReal_pos`,
  `Chernoff.centeredChernoffEmp_anti`,
  `Chernoff.centeredChernoffEmp_eq_zero_of_forall_lt`,
  `Chernoff.tendsto_one_sub_centeredChernoffEmp_atTop`,
  `Chernoff.casmTailIter_centeredChernoffEmp_eq_bisectionIter`.
* Sections 3.3 and 3.4 (`draft.tex:407-419, 445-454`): `Chernoff.empiricalPosProb`,
  `Chernoff.bootstrapPosProb`, `Chernoff.integral_empiricalPosProb_bootstrapSampleLaw`,
  `Chernoff.integral_bootstrapPosProb_pi_bootstrapSampleLaw`,
  `Chernoff.integral_empiricalPosProb_pi`.
-/

@[expose] public section

open MeasureTheory Filter _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_15678

namespace Chernoff

/-! ### Upper-Tail Chernoff Bounds and Integrable Positive Tilt Rates -/

section ChernoffBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Positive exponential tilt rates $u > 0$ at which $\omega \mapsto e^{u X(\omega)}$ is
Bochner-integrable with respect to $P$. Restricting real moment-generating-function infima to this
domain prevents degenerate zero values from non-integrable tilts. -/
def integrablePosRates (X : Ω → ℝ) (P : Measure Ω) : Set ℝ :=
  {u : ℝ | 0 < u ∧ Integrable (fun ω ↦ Real.exp (u * X ω)) P}

/-- Defining set-builder expression for `Chernoff.integrablePosRates`. -/
lemma integrablePosRates_def (X : Ω → ℝ) (P : Measure Ω) :
    integrablePosRates X P = {u : ℝ | 0 < u ∧ Integrable (fun ω ↦ Real.exp (u * X ω)) P} := rfl

@[simp, grind =]
lemma mem_integrablePosRates_iff {X : Ω → ℝ} {P : Measure Ω} {u : ℝ} :
    u ∈ integrablePosRates X P ↔ 0 < u ∧ Integrable (fun ω ↦ Real.exp (u * X ω)) P := Iff.rfl

/-- Every rate in `Chernoff.integrablePosRates` is strictly positive. -/
lemma integrablePosRates_subset_Ioi (X : Ω → ℝ) (P : Measure Ω) :
    integrablePosRates X P ⊆ Set.Ioi 0 := fun _ hu ↦ hu.1

/-- Real upper-tail Chernoff bound $\inf_{u \in \mathcal{U}_+(X, P)} M_X(u) e^{-u t}$ over all
positive exponential-moment integrable tilts $u \in \mathrm{integrablePosRates}(X, P)$. -/
noncomputable def chernoffBoundReal (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  sInf ((fun u ↦ mgf X P u * Real.exp (-(u * t))) '' integrablePosRates X P)

/-- Defining formula for `Chernoff.chernoffBoundReal`. -/
lemma chernoffBoundReal_def (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    chernoffBoundReal X P t =
      sInf ((fun u ↦ mgf X P u * Real.exp (-(u * t))) '' integrablePosRates X P) := rfl

private lemma bddBelow_image_mgf_mul_exp (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) (S : Set ℝ) :
    BddBelow ((fun u ↦ mgf X P u * Real.exp (-(u * t))) '' S) :=
  ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ mul_nonneg mgf_nonneg (Real.exp_pos _).le⟩

/-- `Chernoff.chernoffBoundReal` is always nonnegative. -/
theorem chernoffBoundReal_nonneg (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    0 ≤ chernoffBoundReal X P t := by
  rw [chernoffBoundReal_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ mul_nonneg mgf_nonneg (Real.exp_pos _).le

/-- Evaluation at any positive integrable tilt $u > 0$ upper-bounds
`Chernoff.chernoffBoundReal`. -/
theorem chernoffBoundReal_le_mgf_mul_exp {X : Ω → ℝ} {P : Measure Ω} (t : ℝ) {u : ℝ} (hu : 0 < u)
    (hint : Integrable (fun ω ↦ Real.exp (u * X ω)) P) :
    chernoffBoundReal X P t ≤ mgf X P u * Real.exp (-(u * t)) := by
  rw [chernoffBoundReal_def]
  exact csInf_le (bddBelow_image_mgf_mul_exp X P t _) ⟨u, ⟨hu, hint⟩, rfl⟩

/-- Monotonicity of real measure from the strict upper tail $\{X > t\}$ to $\{X \ge t\}$. -/
theorem measureReal_gt_le_measureReal_ge (X : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℝ) :
    P.real {ω | t < X ω} ≤ P.real {ω | t ≤ X ω} :=
  measureReal_mono (fun _ (h : t < X _) ↦ h.le) (measure_ne_top P _)

/-- Single-tilt weak upper-tail Chernoff inequality: for any finite measure $P$, threshold $t \in
\mathbb{R}$, and positive tilt $u > 0$ with $\omega \mapsto e^{u X(\omega)}$ integrable,
$P(X \ge t) \le M_X(u) e^{-u t}$. -/
theorem measureReal_ge_le_mgf_mul_exp {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (t : ℝ)
    {u : ℝ} (hu : 0 < u) (hint : Integrable (fun ω ↦ Real.exp (u * X ω)) P) :
    P.real {ω | t ≤ X ω} ≤ mgf X P u * Real.exp (-(u * t)) := by
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := X) t hu.le hint
  rwa [neg_mul, mul_comm] at h

/-- Single-tilt strict upper-tail Chernoff inequality: for any finite measure $P$, threshold $t \in
\mathbb{R}$, and positive tilt $u > 0$ with $\omega \mapsto e^{u X(\omega)}$ integrable,
$P(X > t) \le M_X(u) e^{-u t}$. -/
theorem measureReal_gt_le_mgf_mul_exp {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (t : ℝ)
    {u : ℝ} (hu : 0 < u) (hint : Integrable (fun ω ↦ Real.exp (u * X ω)) P) :
    P.real {ω | t < X ω} ≤ mgf X P u * Real.exp (-(u * t)) :=
  (measureReal_gt_le_measureReal_ge X P t).trans (measureReal_ge_le_mgf_mul_exp t hu hint)

/-- Infimum weak upper-tail Chernoff inequality when $X$ admits at least one positive exponential
tilt rate under a finite measure $P$. -/
theorem measureReal_ge_le_chernoffBoundReal {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (t : ℝ) (hne : (integrablePosRates X P).Nonempty) :
    P.real {ω | t ≤ X ω} ≤ chernoffBoundReal X P t := by
  rw [chernoffBoundReal_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨u, ⟨hu, hint⟩, rfl⟩
  exact measureReal_ge_le_mgf_mul_exp t hu hint

/-- Infimum strict upper-tail Chernoff inequality when $X$ admits at least one positive exponential
tilt rate under a finite measure $P$. -/
theorem measureReal_gt_le_chernoffBoundReal {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (t : ℝ) (hne : (integrablePosRates X P).Nonempty) :
    P.real {ω | t < X ω} ≤ chernoffBoundReal X P t :=
  (measureReal_gt_le_measureReal_ge X P t).trans (measureReal_ge_le_chernoffBoundReal t hne)

/-- Strict upper-tail Chernoff bound over $(0, \infty)$ whenever $e^{u X}$ is integrable for
every $u > 0$: $P(X > t) \le \inf_{u > 0} M_X(u) e^{-u t}$. -/
theorem measureReal_gt_le_sInf_mgf_Ioi {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hmom : ∀ u > 0, Integrable (fun ω ↦ Real.exp (u * X ω)) P) (t : ℝ) :
    P.real {ω | t < X ω} ≤ sInf ((fun u ↦ mgf X P u * Real.exp (-(u * t))) '' Set.Ioi 0) := by
  have hrates : integrablePosRates X P = Set.Ioi 0 := by
    ext u; simp only [mem_integrablePosRates_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, hmom u hu⟩⟩
  have hne : (integrablePosRates X P).Nonempty := hrates.symm ▸ Set.nonempty_Ioi
  simpa only [chernoffBoundReal_def, hrates] using measureReal_gt_le_chernoffBoundReal t hne

/-- For an almost everywhere measurable random variable $X$ valued almost surely in $[a, b]$ under
a finite measure $P$, every positive rate $u > 0$ has an integrable exponential moment. -/
theorem integrablePosRates_eq_Ioi_of_mem_Icc {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    integrablePosRates X P = Set.Ioi 0 := by
  ext u
  simp only [mem_integrablePosRates_iff, Set.mem_Ioi, integrable_exp_mul_of_mem_Icc hX hb,
    and_true]

/-- Unconditional weak upper-tail Chernoff bound over $(0, \infty)$ for an almost surely bounded
random variable on a finite measure space. -/
theorem measureReal_ge_le_sInf_mgf_of_mem_Icc {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (t : ℝ) :
    P.real {ω | t ≤ X ω} ≤ sInf ((fun u ↦ mgf X P u * Real.exp (-(u * t))) '' Set.Ioi 0) := by
  have hrates := integrablePosRates_eq_Ioi_of_mem_Icc hX hb
  have hne : (integrablePosRates X P).Nonempty := hrates.symm ▸ Set.nonempty_Ioi
  simpa only [chernoffBoundReal_def, hrates] using measureReal_ge_le_chernoffBoundReal t hne

/-- Unconditional strict upper-tail Chernoff bound over $(0, \infty)$ for an almost surely bounded
random variable on a finite measure space, requiring no separate integrability hypotheses. -/
theorem measureReal_gt_le_sInf_mgf_of_mem_Icc {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (t : ℝ) :
    P.real {ω | t < X ω} ≤ sInf ((fun u ↦ mgf X P u * Real.exp (-(u * t))) '' Set.Ioi 0) :=
  (measureReal_gt_le_measureReal_ge X P t).trans (measureReal_ge_le_sInf_mgf_of_mem_Icc hX hb t)

/-- Unconditional extended-nonnegative-real weak upper-tail Chernoff inequality for any almost
everywhere measurable $X : \Omega \to \mathbb{R}$, arbitrary measure $P$, and $t \in \mathbb{R}$. -/
theorem measure_ge_le_iInf_lintegral_exp {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P)
    (t : ℝ) :
    P {ω | t ≤ X ω} ≤
      ⨅ u : Set.Ioi (0 : ℝ),
        (∫⁻ ω, ENNReal.ofReal (Real.exp (u.1 * X ω)) ∂P) *
          ENNReal.ofReal (Real.exp (-(u.1 * t))) := by
  refine le_iInf fun u ↦ ?_
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (u.1 * X ω))
  have hf : AEMeasurable f P :=
    ((Real.measurable_exp.comp (measurable_const_mul u.1)).ennreal_ofReal).comp_aemeasurable hX
  let ε : ℝ≥0∞ := ENNReal.ofReal (Real.exp (u.1 * t))
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos (u.1 * t))).ne'
  have hsub : {ω | t ≤ X ω} ⊆ {ω | ε ≤ f ω} := fun ω (hω : t ≤ X ω) ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω u.2.le))
  calc P {ω | t ≤ X ω}
      ≤ P {ω | ε ≤ f ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ∂P) / ε := meas_ge_le_lintegral_div hf hε0 ENNReal.ofReal_ne_top
    _ = (∫⁻ ω, f ω ∂P) * ENNReal.ofReal (Real.exp (-(u.1 * t))) := by
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos (u.1 * t)), ← Real.exp_neg]

/-- Unconditional extended-nonnegative-real strict upper-tail Chernoff inequality for any almost
everywhere measurable $X : \Omega \to \mathbb{R}$, arbitrary measure $P$, and $t \in \mathbb{R}$. -/
theorem measure_gt_le_iInf_lintegral_exp {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P)
    (t : ℝ) :
    P {ω | t < X ω} ≤
      ⨅ u : Set.Ioi (0 : ℝ),
        (∫⁻ ω, ENNReal.ofReal (Real.exp (u.1 * X ω)) ∂P) *
          ENNReal.ofReal (Real.exp (-(u.1 * t))) :=
  (measure_mono (show {ω | t < X ω} ⊆ {ω | t ≤ X ω} from fun _ (h : t < X _) ↦ h.le)).trans
    (measure_ge_le_iInf_lintegral_exp hX t)

end ChernoffBounds

/-! ### Centered Two-Sided Chernoff Criterion and Conservativeness Underestimation -/

section CenteredChernoff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population centered two-sided Chernoff upper bound
$\chi_{\mathrm{pop}}(\varepsilon) = \inf_{u \in \mathcal{U}_+} \mathbb{E}[e^{u |S - \mathbb{E}[S]|}]
e^{-u \varepsilon}$ on the absolute deviation $|S - \mathbb{E}[S]|$. -/
noncomputable def centeredChernoffPop (S : Ω → ℝ) (P : Measure Ω) (ε : ℝ) : ℝ :=
  chernoffBoundReal (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P ε

/-- Defining formula for `Chernoff.centeredChernoffPop`. -/
lemma centeredChernoffPop_def (S : Ω → ℝ) (P : Measure Ω) (ε : ℝ) :
    centeredChernoffPop S P ε = chernoffBoundReal (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P ε := rfl

/-- `Chernoff.centeredChernoffPop` is always nonnegative. -/
theorem centeredChernoffPop_nonneg (S : Ω → ℝ) (P : Measure Ω) (ε : ℝ) :
    0 ≤ centeredChernoffPop S P ε := chernoffBoundReal_nonneg _ P ε

/-- Empirical centered two-sided Chernoff criterion
$\chi(\varepsilon) = \inf_{u > 0} n^{-1} \sum_{k=1}^n \exp(u (|s_k - \widehat{\mu}| - \varepsilon))$
associated with a sample $s : \mathrm{Fin}\,n \to \mathbb{R}$ and mean estimate $\widehat{\mu}$. -/
noncomputable def centeredChernoffEmp {n : ℕ} (s : Fin n → ℝ) (meanEst ε : ℝ) : ℝ :=
  sInf ((fun u : ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε))) '' Set.Ioi 0)

/-- Defining formula for `Chernoff.centeredChernoffEmp`. -/
lemma centeredChernoffEmp_def {n : ℕ} (s : Fin n → ℝ) (meanEst ε : ℝ) :
    centeredChernoffEmp s meanEst ε =
      sInf ((fun u : ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε))) ''
        Set.Ioi 0) := rfl

/-- For any nonempty sample $s : \mathrm{Fin}\,n \to \mathbb{R}$, `centeredChernoffEmp s meanEst ε`
coincides with `chernoffBoundReal (fun x ↦ |x - meanEst|) μ̂_s ε` under the empirical measure. -/
theorem centeredChernoffEmp_eq_chernoffBoundReal_empiricalMeasure {n : ℕ} [NeZero n]
    (s : Fin n → ℝ) (meanEst ε : ℝ) :
    centeredChernoffEmp s meanEst ε =
      chernoffBoundReal (fun x : ℝ ↦ |x - meanEst|)
        (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ) ε := by
  let μs : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ)
  have hsm : ∀ u : ℝ, StronglyMeasurable (fun x : ℝ ↦ Real.exp (u * |x - meanEst|)) := fun u ↦
    (Real.measurable_exp.comp
      ((measurable_id.sub_const meanEst).norm.const_mul u)).stronglyMeasurable
  have hrates : integrablePosRates (fun x : ℝ ↦ |x - meanEst|) μs = Set.Ioi 0 := by
    ext u
    have hint : Integrable (fun x : ℝ ↦ Real.exp (u * |x - meanEst|)) μs := by
      dsimp only [μs]
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, integrable_finsetSum_measure]
      intro k _
      exact (integrable_dirac' (hsm u) (by simp)).smul_measure (by simp [NeZero.ne n])
    simp only [mem_integrablePosRates_iff, Set.mem_Ioi, hint, and_true]
  have hfun : (fun u : ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε))) =
      fun u : ℝ ↦ mgf (fun x : ℝ ↦ |x - meanEst|) μs u * Real.exp (-(u * ε)) := by
    ext u
    rw [mgf, TauCeti.Probability.integral_empiricalMeasureOfFintype (hsm u), Fintype.card_fin,
      smul_eq_mul, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  rw [chernoffBoundReal_def, hrates, centeredChernoffEmp_def, hfun]

/-- Weak centered two-sided Chernoff tail bound under a finite measure $P$. -/
theorem measureReal_abs_sub_ge_le_centeredChernoffPop {S : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (ε : ℝ)
    (hne : (integrablePosRates (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P).Nonempty) :
    P.real {ω | ε ≤ |S ω - ∫ ω', S ω' ∂P|} ≤ centeredChernoffPop S P ε := by
  rw [centeredChernoffPop_def]
  exact measureReal_ge_le_chernoffBoundReal ε hne

/-- Strict centered two-sided Chernoff tail bound under a finite measure $P$. -/
theorem measureReal_abs_sub_gt_le_centeredChernoffPop {S : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (ε : ℝ)
    (hne : (integrablePosRates (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P).Nonempty) :
    P.real {ω | ε < |S ω - ∫ ω', S ω' ∂P|} ≤ centeredChernoffPop S P ε := by
  rw [centeredChernoffPop_def]
  exact measureReal_gt_le_chernoffBoundReal ε hne

/-- Lower bound on the centered concentration probability: for an almost everywhere measurable
random variable $S$ on a probability space $(\Omega, P)$ with nonempty positive exponential-moment
domain for $|S - \mathbb{E}[S]|$,
$1 - \mathrm{centeredChernoffPop}(S, P, \varepsilon) \le P(|S - \mathbb{E}[S]| < \varepsilon)$. -/
theorem one_sub_centeredChernoffPop_le_measureReal_abs_sub_lt {S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : AEMeasurable S P) (ε : ℝ)
    (hne : (integrablePosRates (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P).Nonempty) :
    1 - centeredChernoffPop S P ε ≤ P.real {ω | |S ω - ∫ ω', S ω' ∂P| < ε} := by
  let A : Set Ω := {ω | |S ω - ∫ ω', S ω' ∂P| < ε}
  have hA : NullMeasurableSet A P := ((hS.sub_const _).norm).nullMeasurable measurableSet_Iio
  have hcompl : Aᶜ = {ω | ε ≤ |S ω - ∫ ω', S ω' ∂P|} := by ext ω; simp [A]
  have hprob : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub₀ hA
  have htail : P.real Aᶜ ≤ centeredChernoffPop S P ε :=
    hcompl ▸ measureReal_abs_sub_ge_le_centeredChernoffPop ε hne
  linarith

/-- Conservativeness probability underestimation: whenever $\varepsilon \le \mathbb{E}[S]$ on a
probability space $(\Omega, P)$ and $|S - \mathbb{E}[S]|$ admits a positive exponential-moment rate,
$1 - \mathrm{centeredChernoffPop}(S, P, \varepsilon) \le P(S > 0)$. -/
theorem one_sub_centeredChernoffPop_le_measureReal_pos {S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : AEMeasurable S P) {ε : ℝ} (hε : ε ≤ ∫ ω, S ω ∂P)
    (hne : (integrablePosRates (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P).Nonempty) :
    1 - centeredChernoffPop S P ε ≤ P.real {ω | 0 < S ω} := by
  refine (one_sub_centeredChernoffPop_le_measureReal_abs_sub_lt hS ε hne).trans ?_
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  have habs := abs_lt.mp (show |S ω - ∫ ω', S ω' ∂P| < ε from hω)
  change 0 < S ω
  linarith

/-- Specialization of `Chernoff.one_sub_centeredChernoffPop_le_measureReal_pos` at
$\varepsilon = \mathbb{E}[S]$: $1 - \mathrm{centeredChernoffPop}(S, P, \mathbb{E}[S]) \le
P(S > 0)$. -/
theorem one_sub_centeredChernoffPop_integral_le_measureReal_pos {S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : AEMeasurable S P)
    (hne : (integrablePosRates (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P).Nonempty) :
    1 - centeredChernoffPop S P (∫ ω, S ω ∂P) ≤ P.real {ω | 0 < S ω} :=
  one_sub_centeredChernoffPop_le_measureReal_pos hS le_rfl hne

/-- When $\varepsilon \le 0$ on a probability space $(\Omega, P)$ with nonempty positive tilt
domain for $|S - \mathbb{E}[S]|$, the population centered Chernoff bound is at least $1$. -/
theorem one_le_centeredChernoffPop_of_nonpos {S : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℝ} (hε : ε ≤ 0)
    (hne : (integrablePosRates (fun ω ↦ |S ω - ∫ ω', S ω' ∂P|) P).Nonempty) :
    1 ≤ centeredChernoffPop S P ε := by
  have huniv : {ω : Ω | ε ≤ |S ω - ∫ ω', S ω' ∂P|} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ hε.trans (abs_nonneg _)
  have h := measureReal_abs_sub_ge_le_centeredChernoffPop (S := S) (P := P) ε hne
  rwa [huniv, probReal_univ] at h

/-- When $\varepsilon \le 0$ and the sample size $n$ is nonzero, `centeredChernoffEmp s meanEst ε`
is at least $1$. -/
theorem one_le_centeredChernoffEmp_of_nonpos {n : ℕ} [NeZero n] (s : Fin n → ℝ) (meanEst : ℝ)
    {ε : ℝ} (hε : ε ≤ 0) :
    1 ≤ centeredChernoffEmp s meanEst ε := by
  rw [centeredChernoffEmp_def]
  refine le_csInf (Set.nonempty_Ioi.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm : ∀ k : Fin n, (1 : ℝ) ≤ Real.exp (u * (|s k - meanEst| - ε)) := fun k ↦
    Real.one_le_exp (mul_nonneg (Set.mem_Ioi.mp hu).le (sub_nonneg.mpr (hε.trans (abs_nonneg _))))
  calc (1 : ℝ)
      = (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hn]
    _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)

/-- `Chernoff.centeredChernoffEmp` is always nonnegative. -/
theorem centeredChernoffEmp_nonneg {n : ℕ} (s : Fin n → ℝ) (meanEst ε : ℝ) :
    0 ≤ centeredChernoffEmp s meanEst ε := by
  rw [centeredChernoffEmp_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦
    h ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Whenever $\varepsilon$ strictly exceeds every centered absolute sample deviation
$|s_k - \widehat{\mu}|$, sending $u \to +\infty$ drives all exponential summands to $0$, so
`centeredChernoffEmp s meanEst ε = 0`. -/
theorem centeredChernoffEmp_eq_zero_of_forall_lt {n : ℕ} {s : Fin n → ℝ} {meanEst ε : ℝ}
    (h : ∀ k : Fin n, |s k - meanEst| < ε) :
    centeredChernoffEmp s meanEst ε = 0 := by
  apply le_antisymm _ (centeredChernoffEmp_nonneg s meanEst ε)
  have hbdd :
      BddBelow ((fun u : ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε))) ''
        Set.Ioi 0) :=
    ⟨0, fun _ ⟨_, _, hu⟩ ↦ hu ▸ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [centeredChernoffEmp_def]
    exact (csInf_le hbdd ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩).trans (by simp)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add, centeredChernoffEmp_def]
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn_pos)
    let c : ℝ := Finset.univ.sup' huniv (fun k : Fin n ↦ |s k - meanEst| - ε)
    have hmc_pos : 0 < -c :=
      neg_pos.mpr ((Finset.sup'_lt_iff huniv).mpr fun k _ ↦ sub_neg.mpr (h k))
    let u : ℝ := (δ * (-c))⁻¹ + 1
    have hu_pos : 0 < u := add_pos (inv_pos.mpr (mul_pos hδ hmc_pos)) zero_lt_one
    refine (csInf_le hbdd ⟨u, hu_pos, rfl⟩).trans ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsum_le :
        (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε)) ≤ Real.exp (u * c) := by
      calc (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε))
          ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, Real.exp (u * c) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun j : Fin n ↦ |s j - meanEst| - ε) (Finset.mem_univ k))
                hu_pos.le)) (by positivity)
        _ = Real.exp (u * c) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn_ne, one_mul]
    have h1 : δ⁻¹ ≤ u * (-c) := by
      have hmul : (δ * (-c))⁻¹ * (-c) = δ⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hmc_pos.ne', mul_one]
      calc δ⁻¹ = (δ * (-c))⁻¹ * (-c) := hmul.symm
        _ ≤ ((δ * (-c))⁻¹ + 1) * (-c) := by nlinarith
    have h2 : δ⁻¹ ≤ Real.exp (u * (-c)) :=
      h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (u * (-c))))
    have hexp_le : Real.exp (u * c) ≤ δ := by
      have hrew : (Real.exp (u * (-c)))⁻¹ = Real.exp (u * c) := by
        rw [← Real.exp_neg, ← mul_neg, neg_neg]
      rw [← hrew, ← inv_inv δ]
      exact inv_anti₀ (inv_pos.mpr hδ) h2
    exact hsum_le.trans hexp_le

/-- As $\varepsilon \to +\infty$, $1 - \mathrm{centeredChernoffEmp}(s, \widehat{\mu}, \varepsilon)$
is eventually identically $1$ and therefore converges to $1$. -/
theorem tendsto_one_sub_centeredChernoffEmp_atTop {n : ℕ} (s : Fin n → ℝ) (meanEst : ℝ) :
    Tendsto (fun ε : ℝ ↦ 1 - centeredChernoffEmp s meanEst ε) atTop (𝓝 1) := by
  let B : ℝ := ∑ k : Fin n, |s k - meanEst|
  have hB : ∀ k : Fin n, |s k - meanEst| ≤ B := fun k ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j - meanEst)) (Finset.mem_univ k)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop B] with ε hε
  rw [centeredChernoffEmp_eq_zero_of_forall_lt fun k ↦ (hB k).trans_lt hε, sub_zero]

/-- Antitonicity of `Chernoff.centeredChernoffEmp` in the margin threshold $\varepsilon$. -/
theorem centeredChernoffEmp_anti {n : ℕ} (s : Fin n → ℝ) (meanEst : ℝ) :
    Antitone (centeredChernoffEmp s meanEst) := by
  intro ε₁ ε₂ hε
  rw [centeredChernoffEmp_def, centeredChernoffEmp_def]
  have hbdd :
      BddBelow ((fun u : ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, Real.exp (u * (|s k - meanEst| - ε₂))) ''
        Set.Ioi 0) :=
    ⟨0, fun _ ⟨_, _, hu⟩ ↦ hu ▸ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)⟩
  refine le_csInf (Set.nonempty_Ioi.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine (csInf_le hbdd ⟨u, hu, rfl⟩).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity))
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hε _) (Set.mem_Ioi.mp hu).le)

/-- Exact identification of `Bisection.casmTailIter` with `Bisection.bisectionIter` on the
empirical centered Chernoff criterion $1 - \chi(\widehat{\mu}(\beta))$ for any nonempty sample
family ($n \ge 1$) and nonnegative tolerance $\tau \ge 0$. -/
theorem casmTailIter_centeredChernoffEmp_eq_bisectionIter {n : ℕ} [NeZero n]
    (s : ℝ → Fin n → ℝ) (meanFn : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (βm : ℝ) (k : ℕ) :
    Bisection.casmTailIter meanFn
        (fun β ↦ centeredChernoffEmp (s β) (meanFn β) (meanFn β)) τ βm k =
      Bisection.bisectionIter
        (fun β ↦ 1 - centeredChernoffEmp (s β) (meanFn β) (meanFn β)) τ βm k :=
  Bisection.casmTailIter_eq_bisectionIter_one_sub hτ
    (fun β hm ↦ one_le_centeredChernoffEmp_of_nonpos (s β) (meanFn β) hm) βm k

end CenteredChernoff

/-! ### Nonparametric Bootstrap Conservativeness Probability Estimator -/

section BootstrapConservativeness

/-- Empirical positivity proportion
$\widehat{p}_+(s) = K^{-1} \sum_{k=1}^K \mathbf{1}_{\{s_k > 0\}}$ of $s : \mathrm{Fin}\,K \to
\mathbb{R}$. -/
noncomputable def empiricalPosProb {K : ℕ} (s : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, if 0 < s k then (1 : ℝ) else 0

/-- Defining formula for `Chernoff.empiricalPosProb`. -/
lemma empiricalPosProb_def {K : ℕ} (s : Fin K → ℝ) :
    empiricalPosProb s = (K : ℝ)⁻¹ * ∑ k : Fin K, if 0 < s k then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma empiricalPosProb_zero (s : Fin 0 → ℝ) : empiricalPosProb s = 0 := by
  simp [empiricalPosProb_def]

/-- Multi-resample bootstrap conservativeness estimator
$\widehat{E}_{\mathrm{boot}} = B^{-1} \sum_{b=1}^B \widehat{p}_+(s^{(b)})$ averaging
`Chernoff.empiricalPosProb` across $B$ resamples. -/
noncomputable def bootstrapPosProb {B K : ℕ} (resamples : Fin B → Fin K → ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, empiricalPosProb (resamples b)

/-- Defining formula for `Chernoff.bootstrapPosProb`. -/
lemma bootstrapPosProb_def {B K : ℕ} (resamples : Fin B → Fin K → ℝ) :
    bootstrapPosProb resamples = (B : ℝ)⁻¹ * ∑ b : Fin B, empiricalPosProb (resamples b) := rfl

@[simp, grind =]
lemma bootstrapPosProb_zero_left {K : ℕ} (resamples : Fin 0 → Fin K → ℝ) :
    bootstrapPosProb resamples = 0 := by
  simp [bootstrapPosProb_def]

/-- `Chernoff.empiricalPosProb` is always nonnegative. -/
theorem empiricalPosProb_nonneg {K : ℕ} (s : Fin K → ℝ) : 0 ≤ empiricalPosProb s := by
  rw [empiricalPosProb_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs <;> norm_num

/-- `Chernoff.empiricalPosProb` never exceeds $1$. -/
theorem empiricalPosProb_le_one {K : ℕ} (s : Fin K → ℝ) : empiricalPosProb s ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [empiricalPosProb_def]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    calc (K : ℝ)⁻¹ * ∑ k : Fin K, (if 0 < s k then (1 : ℝ) else 0)
        ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ ?_) (by positivity)
          split_ifs <;> norm_num
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hKne]

/-- If every coordinate of a nonempty sample $s : \mathrm{Fin}\,K \to \mathbb{R}$ is strictly
positive, then `empiricalPosProb s = 1`. -/
theorem empiricalPosProb_eq_one_of_forall_pos {K : ℕ} [NeZero K] {s : Fin K → ℝ}
    (h : ∀ k : Fin K, 0 < s k) :
    empiricalPosProb s = 1 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hite : ∀ k : Fin K, (if 0 < s k then (1 : ℝ) else 0) = 1 :=
    fun k ↦ ite_eq_left_iff.mpr fun hk ↦ absurd (h k) hk
  rw [empiricalPosProb_def]
  simp_rw [hite]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hKne]

/-- If every coordinate of $s : \mathrm{Fin}\,K \to \mathbb{R}$ is nonpositive, then
`empiricalPosProb s = 0`. -/
theorem empiricalPosProb_eq_zero_of_forall_nonpos {K : ℕ} {s : Fin K → ℝ}
    (h : ∀ k : Fin K, s k ≤ 0) :
    empiricalPosProb s = 0 := by
  have hite : ∀ k : Fin K, (if 0 < s k then (1 : ℝ) else 0) = 0 :=
    fun k ↦ ite_eq_right_iff.mpr fun hk ↦ absurd hk (not_lt.mpr (h k))
  rw [empiricalPosProb_def]
  simp_rw [hite]
  simp

/-- `Chernoff.bootstrapPosProb` is always nonnegative. -/
theorem bootstrapPosProb_nonneg {B K : ℕ} (resamples : Fin B → Fin K → ℝ) :
    0 ≤ bootstrapPosProb resamples := by
  rw [bootstrapPosProb_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun b _ ↦ empiricalPosProb_nonneg (resamples b))

/-- `Chernoff.bootstrapPosProb` never exceeds $1$. -/
theorem bootstrapPosProb_le_one {B K : ℕ} (resamples : Fin B → Fin K → ℝ) :
    bootstrapPosProb resamples ≤ 1 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · rw [bootstrapPosProb_def]
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    calc (B : ℝ)⁻¹ * ∑ b : Fin B, empiricalPosProb (resamples b)
        ≤ (B : ℝ)⁻¹ * ∑ _b : Fin B, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun b _ ↦ empiricalPosProb_le_one (resamples b)) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hBne]

private lemma posIndicator_eq_ite (x : ℝ) :
    Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) x = if 0 < x then (1 : ℝ) else 0 := by
  simp [Set.indicator_apply]

/-- Conditional unbiasedness of `Chernoff.empiricalPosProb` under
`ProbabilityTheory.bootstrapSampleLaw`: for any nonempty observed sample $s : \mathrm{Fin}\,K \to
\mathbb{R}$, the bootstrap expectation of $\widehat{p}_+(s^*)$ equals $\widehat{p}_+(s)$. -/
theorem integral_empiricalPosProb_bootstrapSampleLaw {K : ℕ} [NeZero K] (s : Fin K → ℝ) :
    ∫ sStar : Fin K → ℝ, empiricalPosProb sStar ∂bootstrapSampleLaw (Fin K) s =
      empiricalPosProb s := by
  let g : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hrewrite : ∀ y : Fin K → ℝ,
      empiricalPosProb y = (((Fintype.card (Fin K) : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, g (y k)) := by
    intro y
    rw [empiricalPosProb_def, Fintype.card_fin]
    simp_rw [g, posIndicator_eq_ite]
  simp_rw [hrewrite]
  exact integral_sampleMean_bootstrapSampleLaw hg s

private lemma integral_eval_pi_real {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (i : ι) :
    ∫ y : ι → α, f (y i) ∂Measure.pi (fun _ : ι ↦ μ) = ∫ a : α, f a ∂μ := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ μ) i
  calc ∫ y : ι → α, f (y i) ∂Measure.pi (fun _ : ι ↦ μ)
      = ∫ a : α, f a ∂(Measure.pi (fun _ : ι ↦ μ)).map (Function.eval i) :=
        (integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ a : α, f a ∂μ := by rw [hmp.map_eq]

/-- Conditional unbiasedness of the $B$-resample estimator `Chernoff.bootstrapPosProb`
under $B$ independent draws from `ProbabilityTheory.bootstrapSampleLaw (Fin K) s`. -/
theorem integral_bootstrapPosProb_pi_bootstrapSampleLaw {B K : ℕ} [NeZero B] [NeZero K]
    (s : Fin K → ℝ) :
    ∫ resamples : Fin B → Fin K → ℝ, bootstrapPosProb resamples
        ∂Measure.pi (fun _ : Fin B ↦ bootstrapSampleLaw (Fin K) s) =
      empiricalPosProb s := by
  let μB : Measure (Fin B → Fin K → ℝ) :=
    Measure.pi fun _ : Fin B ↦ bootstrapSampleLaw (Fin K) s
  have hemp_meas : Measurable (empiricalPosProb : (Fin K → ℝ) → ℝ) := by
    unfold empiricalPosProb
    refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun k _ ↦ ?_)
    have hstep : (fun y : Fin K → ℝ ↦ if 0 < y k then (1 : ℝ) else 0) =
        (Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))) ∘ Function.eval k := by
      ext y; simp [Set.indicator_apply]
    rw [hstep]
    exact (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply k)
  have hcoord_int : ∀ b : Fin B,
      Integrable (fun resamples : Fin B → Fin K → ℝ ↦ empiricalPosProb (resamples b)) μB :=
    fun b ↦ Integrable.of_mem_Icc 0 1 (hemp_meas.comp (measurable_pi_apply b)).aemeasurable
      (ae_of_all _ fun r ↦ ⟨empiricalPosProb_nonneg (r b), empiricalPosProb_le_one (r b)⟩)
  have hcoord_eq : ∀ b : Fin B,
      ∫ resamples : Fin B → Fin K → ℝ, empiricalPosProb (resamples b) ∂μB =
        empiricalPosProb s := fun b ↦
    (integral_eval_pi_real (bootstrapSampleLaw (Fin K) s) hemp_meas b).trans
      (integral_empiricalPosProb_bootstrapSampleLaw s)
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  simp_rw [bootstrapPosProb_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun b _ ↦ hcoord_int b)]
  simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hBne]

/-- Population unbiasedness of `Chernoff.empiricalPosProb`: under $K \ge 1$ independent and
identically distributed draws from a probability measure $P$ on $\mathbb{R}$,
$\mathbb{E}_{s \sim P^{\otimes K}}[\widehat{p}_+(s)] = P((0, \infty))$. -/
theorem integral_empiricalPosProb_pi (P : Measure ℝ) [IsProbabilityMeasure P] {K : ℕ} [NeZero K] :
    ∫ s : Fin K → ℝ, empiricalPosProb s ∂(Measure.pi fun _ : Fin K ↦ P) =
      P.real {x : ℝ | 0 < x} := by
  let πP : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ P
  let g : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hg_val : ∫ x : ℝ, g x ∂P = P.real {x : ℝ | 0 < x} := by
    change ∫ x : ℝ, Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) x ∂P = P.real (Set.Ioi 0)
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
  have hcoord_int : ∀ k : Fin K, Integrable (fun s : Fin K → ℝ ↦ g (s k)) πP := fun k ↦
    Integrable.of_mem_Icc 0 1 (hg_meas.comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun s ↦ by
        simp only [g, posIndicator_eq_ite]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩)
  have hcoord_val : ∀ k : Fin K, ∫ s : Fin K → ℝ, g (s k) ∂πP = P.real {x : ℝ | 0 < x} :=
    fun k ↦ (integral_eval_pi_real P hg_meas k).trans hg_val
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hrewrite : ∀ s : Fin K → ℝ, empiricalPosProb s = (K : ℝ)⁻¹ * ∑ k : Fin K, g (s k) := by
    intro s; rw [empiricalPosProb_def]; simp_rw [g, posIndicator_eq_ite]
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ ↦ hcoord_int k)]
  simp_rw [hcoord_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKne]

end BootstrapConservativeness

end Chernoff

end Papers.arxiv_2403_15678
