module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, Maria
   Prandini, "Finite sample learning of moving targets", arXiv:2408.04406,
   https://arxiv.org/abs/2408.04406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04406.ConcentrationAndPAC

/-!
# Finite-Sample Probabilistic Certificates for Moving and Constant Targets

Formalization of the main probabilistic tracking guarantees in Section 3 and the Appendix of
`arXiv:2408.04406` (`3-FiniteSampleProbabilisticCertificates.tex` and `Appendix.tex`):

- **Moving-target sample complexity threshold** (`movingTargetSampleBound`, Eq. (10)):
  $m_0(\varepsilon, \delta) = \max\Big\{\frac{1}{2\underline{\mu}^2}\ln\frac{2}{\delta},\
  \frac{5(4\overline{\mu} + \varepsilon)}{\varepsilon^2}\Big(\ln\frac{8}{\delta} +
  d\ln\frac{40(4\overline{\mu} + \varepsilon)}{\varepsilon^2}\Big)\Big\}$.
- **Approximation and error events** (`approxEvent`, `errorEvent`, Eqs. (12)–(16)):
  Hoeffding bound $\mathbb{P}^m\{A\} \le e^{-2m\mu^2} \le e^{-2m\underline{\mu}^2} \le \delta / 2$
  for the target-drift approximation event $A$, and reduction of $E \cap \overline{A}$ via the
  triangle inequality and empirical risk minimization ($h_m \in M_m$) to Theorem 1 with
  $\rho = 4\overline{\mu}$ and confidence $\delta / 2$.
- **Main moving-target PAC theorem** (`movingTarget_pac_error_le`, `movingTarget_pac_certificate`,
  Theorem 2 / Eq. (11)): for $\overline{\mu} < 1 / 4$ and $m \ge m_0(\varepsilon, \delta)$,
  every $h_m \in M_m$ satisfies
  $\mathbb{P}^m\{\mathrm{er}(f_{m+1}, h_m) \le 4\overline{\mu} + \varepsilon\} \ge 1 - \delta$.
- **Constant-target specialization** (`constantTargetSampleBound`, `constantTarget_pac_error_le`,
  `constantTarget_pac_certificate`, Appendix Theorem / Eqs. (32)–(33)): when
  $f_1 = \dots = f_m = f_{m+1} = f$, $\widehat{\mathrm{er}}_m(f, h_m) = 0$ identically and
  $m \ge \frac{5}{\varepsilon}(\ln\frac{4}{\delta} + d\ln\frac{40}{\varepsilon})$ yields
  $\mathbb{P}^m\{\mathrm{er}(f, h_m) \le \varepsilon\} \ge 1 - \delta$.

## Main declarations

- `Papers.arxiv_2408_04406.movingTargetSampleBound`
- `Papers.arxiv_2408_04406.approxEvent`, `Papers.arxiv_2408_04406.errorEvent`
- `Papers.arxiv_2408_04406.measureReal_approxEvent_le_exp`,
  `Papers.arxiv_2408_04406.measureReal_approxEvent_le_half_delta`
- `Papers.arxiv_2408_04406.sampleDisagreement_le_of_mem_minDisagreementSet`,
  `Papers.arxiv_2408_04406.empDisagreement_le_two_mul_sampleDisagreement`
- `Papers.arxiv_2408_04406.movingTarget_pac_error_le`,
  `Papers.arxiv_2408_04406.movingTarget_pac_certificate`
- `Papers.arxiv_2408_04406.constantTargetSampleBound`,
  `Papers.arxiv_2408_04406.constantTarget_pac_error_le`,
  `Papers.arxiv_2408_04406.constantTarget_pac_certificate`

## Source correspondence

Corresponds to `3-FiniteSampleProbabilisticCertificates.tex` and
`Appendix.tex` (`arXiv:2408.04406`):
- `\label{thm:main}`: `movingTargetSampleBound`,
  `movingTarget_pac_error_le`, `movingTarget_pac_certificate`.
- `\label{eqn:total}`,
  `\label{eqn:bound2}`: `approxEvent`, `errorEvent`, `measureReal_approxEvent_le_exp`,
  `measureReal_approxEvent_le_half_delta`, `sampleDisagreement_le_of_mem_minDisagreementSet`,
  `empDisagreement_le_two_mul_sampleDisagreement`.
- `\label{app_app_eqn:m0}`,
  `\label{app_eqn:bound2}`: `constantTargetSampleBound`, `constantTarget_pac_error_le`,
  `constantTarget_pac_certificate`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory symmDiff

namespace Papers.arxiv_2408_04406

/-! ### 1. Moving-Target Sample Complexity Bound and Events $A$ and $E$ -/

section MovingTargetEvents

/-- Sample complexity bound $m_0(\varepsilon, \delta) = \max\big\{
\frac{1}{2\underline{\mu}^2} \ln\frac{2}{\delta},\
\frac{5(4\overline{\mu} + \varepsilon)}{\varepsilon^2} \big(\ln\frac{8}{\delta} +
d \ln\frac{40(4\overline{\mu} + \varepsilon)}{\varepsilon^2}\big)\big\}$
in Theorem 2 (`arXiv:2408.04406`, Eq. (10)). -/
def movingTargetSampleBound (d : ℕ) (ε δ μUnder μBar : ℝ) : ℝ :=
  max ((1 / (2 * μUnder ^ 2)) * Real.log (2 / δ))
    ((5 * (4 * μBar + ε) / ε ^ 2) *
      (Real.log (8 / δ) + (d : ℝ) * Real.log (40 * (4 * μBar + ε) / ε ^ 2)))

/-- Definitional expansion of `movingTargetSampleBound`. -/
lemma movingTargetSampleBound_def (d : ℕ) (ε δ μUnder μBar : ℝ) :
    movingTargetSampleBound d ε δ μUnder μBar =
      max ((1 / (2 * μUnder ^ 2)) * Real.log (2 / δ))
        ((5 * (4 * μBar + ε) / ε ^ 2) *
          (Real.log (8 / δ) + (d : ℝ) * Real.log (40 * (4 * μBar + ε) / ε ^ 2))) := rfl

/-- The second branch of `movingTargetSampleBound` equals
`relativeVCSampleBound d ε (δ / 2) (4 * μBar)`. -/
lemma movingTargetSampleBound_ge_relativeVCSampleBound (d : ℕ) (ε δ μUnder μBar : ℝ) :
    relativeVCSampleBound d ε (δ / 2) (4 * μBar) ≤
      movingTargetSampleBound d ε δ μUnder μBar := by
  have hdiv : 4 / (δ / 2) = 8 / δ := by ring
  rw [relativeVCSampleBound_def, hdiv, movingTargetSampleBound_def]
  exact le_max_right _ _

/-- The first branch of `movingTargetSampleBound` bounds
`(1 / (2 * μUnder ^ 2)) * Real.log (2 / δ)`. -/
lemma movingTargetSampleBound_ge_driftTerm (d : ℕ) (ε δ μUnder μBar : ℝ) :
    (1 / (2 * μUnder ^ 2)) * Real.log (2 / δ) ≤
      movingTargetSampleBound d ε δ μUnder μBar :=
  le_max_left _ _

/-- Target-drift approximation event
$A = \{x \in X^m : \frac{1}{m}\sum_{i=1}^m |\mathbf{1}_{f_i}(x_i) - \mathbf{1}_{f_{m+1}}(x_i)| >
2\mu\}$ in the proof of Theorem 2 (`arXiv:2408.04406`). -/
def approxEvent {X : Type*} {m : ℕ} (fSeq : Fin m → Set X) (fNext : Set X) (μ : ℝ) :
    Set (Fin m → X) :=
  {x : Fin m → X | 2 * μ < sampleDisagreement fSeq fNext x}

/-- Hypothesis prediction error event
$E = \{x \in X^m : \mathrm{er}(f_{m+1}, h_m(x)) > 4\overline{\mu} + \varepsilon\}$
in the proof of Theorem 2 (`arXiv:2408.04406`). -/
def errorEvent {X : Type*} [MeasurableSpace X] (P : Measure X) {m : ℕ}
    (fNext : Set X) (hSeq : (Fin m → X) → Set X) (μBar ε : ℝ) : Set (Fin m → X) :=
  {x : Fin m → X | 4 * μBar + ε < probDisagreement P fNext (hSeq x)}

end MovingTargetEvents

/-! ### 2. Hoeffding Concentration on Event $A$ and ERM Reduction on $E \cap \overline{A}$ -/

section MovingTargetLemmas

variable {X : Type*} [MeasurableSpace X]

/-- Exponential Hoeffding bound on the approximation event $A$:
$\mathbb{P}^m\{A\} \le e^{-2m\mu^2} \le e^{-2m\underline{\mu}^2}$
(`arXiv:2408.04406`, Eq. (13)). -/
theorem measureReal_approxEvent_le_exp (P : Measure X) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) {fSeq : Fin m → Set X} (hfSeq : ∀ i, MeasurableSet (fSeq i))
    {fNext : Set X} (hfNext : MeasurableSet fNext) {μUnder μBar : ℝ}
    (hdrift : TargetDriftBounds P fSeq fNext μUnder μBar) :
    (Measure.pi fun _ : Fin m ↦ P).real
        (approxEvent fSeq fNext (avgTargetDrift P fSeq fNext)) ≤
      Real.exp (-2 * (m : ℝ) * μUnder ^ 2) := by
  let μ : ℝ := avgTargetDrift P fSeq fNext
  have hμ_pos : 0 < μ := lt_of_lt_of_le hdrift.μUnder_pos hdrift.μUnder_le
  let g : Fin m → X → ℝ := fun i a ↦
    |indicatorOfSupport (fSeq i) a - indicatorOfSupport fNext a|
  let Y : Fin m → (Fin m → X) → ℝ := fun i x ↦ g i (x i)
  let p : Fin m → ℝ := fun i ↦ probDisagreement P (fSeq i) fNext
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    have heq : g i = indicatorOfSupport (fSeq i ∆ fNext) :=
      funext (abs_indicatorOfSupport_sub_eq (fSeq i) fNext)
    rw [heq]
    exact measurable_one.indicator ((hfSeq i).symmDiff hfNext)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (hg_meas i).comp (measurable_pi_apply i)
  have hindep : ProbabilityTheory.iIndepFun Y (Measure.pi fun _ : Fin m ↦ P) :=
    ProbabilityTheory.iIndepFun_pi fun i ↦ (hg_meas i).aemeasurable
  have hber : ∀ i, ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦ P), Y i x = 0 ∨ Y i x = 1 := fun i ↦
    Filter.Eventually.of_forall fun x ↦ by
      dsimp [Y, g]
      rw [abs_indicatorOfSupport_sub_eq]
      exact indicatorOfSupport_zero_or_one (fSeq i ∆ fNext) (x i)
  have hexp : ∀ i, ∫ x, Y i x ∂(Measure.pi fun _ : Fin m ↦ P) = p i := fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin m ↦ P) P :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ P) i
    have hmap_eq : ∫ x, Y i x ∂(Measure.pi fun _ : Fin m ↦ P) =
        ∫ a, g i a ∂((Measure.pi fun _ : Fin m ↦ P).map (Function.eval i)) :=
      (MeasureTheory.integral_map (μ := Measure.pi fun _ : Fin m ↦ P)
        (φ := Function.eval i) (f := g i)
        (measurable_pi_apply i).aemeasurable (hg_meas i).aestronglyMeasurable).symm
    calc ∫ x, Y i x ∂(Measure.pi fun _ : Fin m ↦ P)
        = ∫ a, g i a ∂((Measure.pi fun _ : Fin m ↦ P).map (Function.eval i)) := hmap_eq
      _ = ∫ a, g i a ∂P := by rw [hmp.map_eq]
      _ = probDisagreement P (fSeq i) fNext :=
          (probDisagreement_eq_integral_abs_sub P (hfSeq i) hfNext).symm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsum_p : ∑ i : Fin m, p i = (m : ℝ) * μ := by
    dsimp [μ, p]
    rw [avgTargetDrift_def, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  let τ : ℝ := (m : ℝ) * μ
  have hτ_pos : 0 < τ := mul_pos hm_pos hμ_pos
  have hsub : approxEvent fSeq fNext μ ⊆
      {x : Fin m → X | τ < ∑ i : Fin m, Y i x - ∑ i : Fin m, p i} := by
    intro x hx
    rw [approxEvent, Set.mem_ofPred_eq, sampleDisagreement_def] at hx
    rw [Set.mem_ofPred_eq, hsum_p]
    have hmul : (m : ℝ) * (2 * μ) <
        (m : ℝ) * (((m : ℝ)⁻¹) * ∑ i : Fin m, Y i x) :=
      (mul_lt_mul_iff_of_pos_left hm_pos).mpr hx
    rw [← mul_assoc (m : ℝ) ((m : ℝ)⁻¹), mul_inv_cancel₀ hm_ne, one_mul] at hmul
    dsimp [τ]
    linarith
  have hhoeff := measureReal_sum_bernoulli_sub_gt_le_hoeffding hm hindep hY_meas hber hexp hτ_pos
  have hexp1 : -2 * τ ^ 2 / (m : ℝ) = -2 * (m : ℝ) * μ ^ 2 := by
    dsimp [τ]; field_simp [hm_ne]
  have hexp2 : -2 * (m : ℝ) * μ ^ 2 ≤ -2 * (m : ℝ) * μUnder ^ 2 := by
    have hsq : μUnder ^ 2 ≤ μ ^ 2 :=
      pow_le_pow_left₀ hdrift.μUnder_pos.le hdrift.μUnder_le 2
    nlinarith
  calc (Measure.pi fun _ : Fin m ↦ P).real (approxEvent fSeq fNext μ)
      ≤ (Measure.pi fun _ : Fin m ↦ P).real
          {x : Fin m → X | τ < ∑ i : Fin m, Y i x - ∑ i : Fin m, p i} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-2 * τ ^ 2 / (m : ℝ)) := hhoeff
    _ = Real.exp (-2 * (m : ℝ) * μ ^ 2) := by rw [hexp1]
    _ ≤ Real.exp (-2 * (m : ℝ) * μUnder ^ 2) := Real.exp_le_exp.mpr hexp2

/-- Confidence bound $\mathbb{P}^m\{A\} \le \delta / 2$ when
$m \ge \frac{1}{2\underline{\mu}^2} \ln\frac{2}{\delta}$ (`arXiv:2408.04406`, Eq. (14)). -/
theorem measureReal_approxEvent_le_half_delta (P : Measure X) [IsProbabilityMeasure P]
    {m : ℕ} {fSeq : Fin m → Set X} (hfSeq : ∀ i, MeasurableSet (fSeq i))
    {fNext : Set X} (hfNext : MeasurableSet fNext) {μUnder μBar δ : ℝ}
    (hdrift : TargetDriftBounds P fSeq fNext μUnder μBar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : (1 / (2 * μUnder ^ 2)) * Real.log (2 / δ) ≤ (m : ℝ)) :
    (Measure.pi fun _ : Fin m ↦ P).real
        (approxEvent fSeq fNext (avgTargetDrift P fSeq fNext)) ≤
      δ / 2 := by
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hμUnder_sq_pos : 0 < 2 * μUnder ^ 2 := by
    have := hdrift.μUnder_pos; positivity
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hm0)
    rw [hm_zero, Nat.cast_zero] at hm
    have hpos : 0 < (1 / (2 * μUnder ^ 2)) * Real.log (2 / δ) := by positivity
    linarith
  have h1 := measureReal_approxEvent_le_exp P hm_pos hfSeq hfNext hdrift
  have hexp_le : Real.exp (-2 * (m : ℝ) * μUnder ^ 2) ≤ δ / 2 := by
    have hmul : Real.log (2 / δ) ≤ 2 * (m : ℝ) * μUnder ^ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hμUnder_sq_pos] at hm
      linarith
    have hneg : -2 * (m : ℝ) * μUnder ^ 2 ≤ Real.log (δ / 2) := by
      have hlog_inv : Real.log (δ / 2) = -Real.log (2 / δ) := by
        rw [Real.log_div hδ0.ne' two_ne_zero, Real.log_div two_ne_zero hδ0.ne']
        ring
      linarith
    calc Real.exp (-2 * (m : ℝ) * μUnder ^ 2)
        ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr hneg
      _ = δ / 2 := Real.exp_log (half_pos hδ0)
  exact h1.trans hexp_le

omit [MeasurableSpace X] in
/-- Empirical optimality of $h_m \in M_m$ against $f_{m+1} \in \mathcal{H}$:
$\frac{1}{m}\sum_{i=1}^m |\mathbf{1}_{f_i}(x_i) - \mathbf{1}_{h_m}(x_i)| \le
\frac{1}{m}\sum_{i=1}^m |\mathbf{1}_{f_i}(x_i) - \mathbf{1}_{f_{m+1}}(x_i)|$
(`arXiv:2408.04406`, Eq. (17)). -/
theorem sampleDisagreement_le_of_mem_minDisagreementSet {m : ℕ}
    {ℋ : Set (Set X)} {fSeq : Fin m → Set X} {fNext h : Set X} {x : Fin m → X}
    (hh : h ∈ minDisagreementSet ℋ fSeq x) (hfNext : fNext ∈ ℋ) :
    sampleDisagreement fSeq h x ≤ sampleDisagreement fSeq fNext x :=
  hh.2 fNext hfNext

omit [MeasurableSpace X] in
/-- Triangle-inequality bound on empirical disagreement with $f_{m+1}$ for any $h_m \in M_m$:
$\widehat{\mathrm{er}}_m(f_{m+1}, h_m) \le
\frac{2}{m}\sum_{i=1}^m |\mathbf{1}_{f_i}(x_i) - \mathbf{1}_{f_{m+1}}(x_i)|$
(`arXiv:2408.04406`, Eq. (18)). -/
theorem empDisagreement_le_two_mul_sampleDisagreement {m : ℕ}
    {ℋ : Set (Set X)} {fSeq : Fin m → Set X} {fNext h : Set X} {x : Fin m → X}
    (hh : h ∈ minDisagreementSet ℋ fSeq x) (hfNext : fNext ∈ ℋ) :
    empDisagreement fNext h x ≤ 2 * sampleDisagreement fSeq fNext x := by
  have htri : empDisagreement fNext h x ≤
      sampleDisagreement fSeq fNext x + sampleDisagreement fSeq h x := by
    rw [empDisagreement_def, sampleDisagreement_def, sampleDisagreement_def,
      ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg m))
    calc |indicatorOfSupport fNext (x i) - indicatorOfSupport h (x i)|
        = |(indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport h (x i)) -
            (indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport fNext (x i))| := by
          congr 1; ring
      _ ≤ |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport h (x i)| +
            |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport fNext (x i)| :=
          abs_sub _ _
      _ = |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport fNext (x i)| +
            |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport h (x i)| :=
          add_comm _ _
  have hopt := sampleDisagreement_le_of_mem_minDisagreementSet hh hfNext
  linarith

end MovingTargetLemmas

/-! ### 3. Main Probabilistic Tracking Certificate (Theorem 2) -/

section MainTheorem

variable {X : Type*} [MeasurableSpace X]

/-- **Main moving-target error probability bound** (`arXiv:2408.04406`, Theorem 2 / Eq. (11)):
for accuracy $\varepsilon > 0$, confidence $\delta \in (0, 1)$, a countable measurable concept class
$\mathcal{H}$ with `HasVCDimLe ℋ d`, historical and next targets $f_1, \dots, f_m, f_{m+1} \in
\mathcal{H}$ satisfying `TargetDriftBounds P fSeq fNext μUnder μBar` (specializing in the paper
to $\overline{\mu} < 1 / 4$ and $\varepsilon \in (0, 1)$ so that $4\overline{\mu} < 1$), and
$m \ge m_0(\varepsilon, \delta)$, any selection $h_m(x) \in M_m(x)$ satisfies
$\mathbb{P}^m\{x \in X^m : \mathrm{er}(f_{m+1}, h_m(x)) > 4\overline{\mu} + \varepsilon\} \le
\delta$. -/
theorem movingTarget_pac_error_le (P : Measure X) [IsProbabilityMeasure P]
    {m d : ℕ} {ℋ : Set (Set X)} (hcount : ℋ.Countable)
    (hmeas : ∀ H ∈ ℋ, MeasurableSet H) (hvc : ProbabilityTheory.HasVCDimLe ℋ d)
    {fSeq : Fin m → Set X} (hfSeq : ∀ i, fSeq i ∈ ℋ)
    {fNext : Set X} (hfNext : fNext ∈ ℋ)
    {μUnder μBar ε δ : ℝ}
    (hdrift : TargetDriftBounds P fSeq fNext μUnder μBar)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : movingTargetSampleBound d ε δ μUnder μBar ≤ (m : ℝ))
    (hSeq : (Fin m → X) → Set X)
    (hh : ∀ x : Fin m → X, hSeq x ∈ minDisagreementSet ℋ fSeq x) :
    (Measure.pi fun _ : Fin m ↦ P).real (errorEvent P fNext hSeq μBar ε) ≤ δ := by
  let Pm : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  let μ : ℝ := avgTargetDrift P fSeq fNext
  let A : Set (Fin m → X) := approxEvent fSeq fNext μ
  let E_vc : Set (Fin m → X) :=
    {x : Fin m → X | ∃ H ∈ ℋ,
      empDisagreement fNext H x ≤ 4 * μBar ∧ 4 * μBar + ε < probDisagreement P fNext H}
  have hcover : errorEvent P fNext hSeq μBar ε ⊆ A ∪ E_vc := by
    intro x hx
    rw [errorEvent, Set.mem_ofPred_eq] at hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · refine Or.inr ⟨hSeq x, (hh x).1, ?_, hx⟩
      dsimp [A, approxEvent] at hxA
      rw [not_lt] at hxA
      have htri := empDisagreement_le_two_mul_sampleDisagreement (hh x) hfNext
      have hle_bar : sampleDisagreement fSeq fNext x ≤ 2 * μBar :=
        hxA.trans (mul_le_mul_of_nonneg_left hdrift.le_μBar (by norm_num))
      linarith
  have hA_le : Pm.real A ≤ δ / 2 :=
    measureReal_approxEvent_le_half_delta P (fun i ↦ hmeas _ (hfSeq i))
      (hmeas _ hfNext) hdrift hδ0 hδ1
      ((movingTargetSampleBound_ge_driftTerm d ε δ μUnder μBar).trans hm)
  have hμBar_nonneg : 0 ≤ 4 * μBar := by
    have : 0 < μBar := hdrift.μUnder_pos.trans_le (hdrift.μUnder_le.trans hdrift.le_μBar)
    linarith
  have hEvc_le : Pm.real E_vc ≤ δ / 2 :=
    measureReal_exists_empDisagreement_le_and_probDisagreement_gt_le P hcount hmeas hvc
      (hmeas _ hfNext) hε0 (half_pos hδ0) (by linarith) hμBar_nonneg
      ((movingTargetSampleBound_ge_relativeVCSampleBound d ε δ μUnder μBar).trans hm)
  calc Pm.real (errorEvent P fNext hSeq μBar ε)
      ≤ Pm.real (A ∪ E_vc) := measureReal_mono hcover
    _ ≤ Pm.real A + Pm.real E_vc := measureReal_union_le A E_vc
    _ ≤ δ / 2 + δ / 2 := add_le_add hA_le hEvc_le
    _ = δ := add_halves δ

/-- **Main finite-sample probabilistic tracking certificate** (`arXiv:2408.04406`,
Theorem 2 / Eq. (11)): under the assumptions of `movingTarget_pac_error_le`, for any measurable
minimal-disagreement hypothesis selection $h_m(x) \in M_m(x)$,
$\mathbb{P}^m\{x \in X^m : \mathrm{er}(f_{m+1}, h_m(x)) \le 4\overline{\mu} + \varepsilon\} \ge
1 - \delta$. -/
theorem movingTarget_pac_certificate (P : Measure X) [IsProbabilityMeasure P]
    {m d : ℕ} {ℋ : Set (Set X)} (hcount : ℋ.Countable)
    (hmeas : ∀ H ∈ ℋ, MeasurableSet H) (hvc : ProbabilityTheory.HasVCDimLe ℋ d)
    {fSeq : Fin m → Set X} (hfSeq : ∀ i, fSeq i ∈ ℋ)
    {fNext : Set X} (hfNext : fNext ∈ ℋ)
    {μUnder μBar ε δ : ℝ}
    (hdrift : TargetDriftBounds P fSeq fNext μUnder μBar)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : movingTargetSampleBound d ε δ μUnder μBar ≤ (m : ℝ))
    (hSeq : (Fin m → X) → Set X)
    (hh : ∀ x : Fin m → X, hSeq x ∈ minDisagreementSet ℋ fSeq x)
    (hmeas_err : Measurable fun x : Fin m → X ↦ probDisagreement P fNext (hSeq x)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {x : Fin m → X | probDisagreement P fNext (hSeq x) ≤ 4 * μBar + ε} := by
  let Pm : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  have herr_meas : MeasurableSet (errorEvent P fNext hSeq μBar ε) :=
    measurableSet_lt measurable_const hmeas_err
  have hcompl : (errorEvent P fNext hSeq μBar ε)ᶜ =
      {x : Fin m → X | probDisagreement P fNext (hSeq x) ≤ 4 * μBar + ε} := by
    ext x
    simp only [errorEvent, mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hsum := measureReal_add_measureReal_compl (μ := Pm) herr_meas
  rw [probReal_univ, hcompl] at hsum
  have herr_le := movingTarget_pac_error_le P hcount hmeas hvc hfSeq hfNext hdrift hε0
    hδ0 hδ1 hm hSeq hh
  linarith

end MainTheorem

/-! ### 4. Constant-Target Specialization (Appendix Theorem) -/

section ConstantTarget

variable {X : Type*} [MeasurableSpace X]

/-- Sample complexity bound
$m_0(\varepsilon, \delta) = \frac{5}{\varepsilon} \big(\ln\frac{4}{\delta} +
d \ln\frac{40}{\varepsilon}\big)$ for a constant target (`arXiv:2408.04406`, Appendix Eq. (32)). -/
def constantTargetSampleBound (d : ℕ) (ε δ : ℝ) : ℝ :=
  (5 / ε) * (Real.log (4 / δ) + (d : ℝ) * Real.log (40 / ε))

/-- `constantTargetSampleBound d ε δ` coincides with `relativeVCSampleBound d ε δ 0`. -/
lemma constantTargetSampleBound_eq_relativeVCSampleBound (d : ℕ) (ε δ : ℝ) :
    constantTargetSampleBound d ε δ = relativeVCSampleBound d ε δ 0 := by
  by_cases hε : ε = 0
  · simp [constantTargetSampleBound, relativeVCSampleBound_def, hε]
  · simp only [constantTargetSampleBound, relativeVCSampleBound_def, zero_add]
    have h1 : 5 * ε / ε ^ 2 = 5 / ε := by field_simp [hε]
    have h2 : 40 * ε / ε ^ 2 = 40 / ε := by field_simp [hε]
    rw [h1, h2]

omit [MeasurableSpace X] in
/-- On a constant target sequence `fun _ ↦ f` with `f ∈ ℋ`, every minimal-disagreement hypothesis
$h \in M_m$ achieves zero empirical disagreement $\widehat{\mathrm{er}}_m(f, h) = 0$
(`arXiv:2408.04406`, Appendix Eq. (33)). -/
theorem empDisagreement_eq_zero_of_mem_minDisagreementSet_const {m : ℕ}
    {ℋ : Set (Set X)} {f h : Set X} {x : Fin m → X}
    (hh : h ∈ minDisagreementSet ℋ (fun _ : Fin m ↦ f) x) (hf : f ∈ ℋ) :
    empDisagreement f h x = 0 := by
  have hle : empDisagreement f h x ≤ empDisagreement f f x := by
    simpa [sampleDisagreement_const] using hh.2 f hf
  rw [empDisagreement_self] at hle
  exact le_antisymm hle (empDisagreement_nonneg f h x)

/-- **Constant-target error probability bound** (`arXiv:2408.04406`, Appendix Theorem / Eq. (33)):
when all target concepts equal a fixed $f \in \mathcal{H}$ and
$m \ge \frac{5}{\varepsilon}(\ln\frac{4}{\delta} + d\ln\frac{40}{\varepsilon})$, every
$h_m(x) \in M_m(x)$ satisfies
$\mathbb{P}^m\{x \in X^m : \mathrm{er}(f, h_m(x)) > \varepsilon\} \le \delta$. -/
theorem constantTarget_pac_error_le (P : Measure X) [IsProbabilityMeasure P]
    {m d : ℕ} {ℋ : Set (Set X)} (hcount : ℋ.Countable)
    (hmeas : ∀ H ∈ ℋ, MeasurableSet H) (hvc : ProbabilityTheory.HasVCDimLe ℋ d)
    {f : Set X} (hf : f ∈ ℋ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : constantTargetSampleBound d ε δ ≤ (m : ℝ))
    (hSeq : (Fin m → X) → Set X)
    (hh : ∀ x : Fin m → X, hSeq x ∈ minDisagreementSet ℋ (fun _ : Fin m ↦ f) x) :
    (Measure.pi fun _ : Fin m ↦ P).real
      {x : Fin m → X | ε < probDisagreement P f (hSeq x)} ≤ δ := by
  let E_vc : Set (Fin m → X) :=
    {x : Fin m → X | ∃ H ∈ ℋ,
      empDisagreement f H x ≤ 0 ∧ 0 + ε < probDisagreement P f H}
  have hcover : {x : Fin m → X | ε < probDisagreement P f (hSeq x)} ⊆ E_vc := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    refine ⟨hSeq x, (hh x).1, ?_, by simpa using hx⟩
    rw [empDisagreement_eq_zero_of_mem_minDisagreementSet_const (hh x) hf]
  rw [constantTargetSampleBound_eq_relativeVCSampleBound] at hm
  exact (measureReal_mono hcover).trans
    (measureReal_exists_empDisagreement_le_and_probDisagreement_gt_le P hcount hmeas hvc
      (hmeas f hf) hε0 hδ0 hδ1 le_rfl hm)

/-- **Constant-target finite-sample PAC certificate** (`arXiv:2408.04406`, Appendix Theorem /
Eq. (33)): under the assumptions of `constantTarget_pac_error_le`, for any measurable
minimal-disagreement hypothesis selection $h_m(x) \in M_m(x)$,
$\mathbb{P}^m\{x \in X^m : \mathrm{er}(f, h_m(x)) \le \varepsilon\} \ge 1 - \delta$. -/
theorem constantTarget_pac_certificate (P : Measure X) [IsProbabilityMeasure P]
    {m d : ℕ} {ℋ : Set (Set X)} (hcount : ℋ.Countable)
    (hmeas : ∀ H ∈ ℋ, MeasurableSet H) (hvc : ProbabilityTheory.HasVCDimLe ℋ d)
    {f : Set X} (hf : f ∈ ℋ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : constantTargetSampleBound d ε δ ≤ (m : ℝ))
    (hSeq : (Fin m → X) → Set X)
    (hh : ∀ x : Fin m → X, hSeq x ∈ minDisagreementSet ℋ (fun _ : Fin m ↦ f) x)
    (hmeas_err : Measurable fun x : Fin m → X ↦ probDisagreement P f (hSeq x)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {x : Fin m → X | probDisagreement P f (hSeq x) ≤ ε} := by
  let Pm : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  have herr_meas : MeasurableSet {x : Fin m → X | ε < probDisagreement P f (hSeq x)} :=
    measurableSet_lt measurable_const hmeas_err
  have hcompl : {x : Fin m → X | ε < probDisagreement P f (hSeq x)}ᶜ =
      {x : Fin m → X | probDisagreement P f (hSeq x) ≤ ε} := by
    ext x
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hsum := measureReal_add_measureReal_compl (μ := Pm) herr_meas
  rw [probReal_univ, hcompl] at hsum
  have herr_le := constantTarget_pac_error_le P hcount hmeas hvc hf hε0 hδ0 hδ1 hm hSeq hh
  linarith

end ConstantTarget

end Papers.arxiv_2408_04406
