module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, H. Vincent Poor,
   "PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
   arXiv:2401.13202, https://arxiv.org/abs/2401.13202. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, and H. Vincent Poor,
"PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
arXiv:2401.13202 (v1), https://arxiv.org/abs/2401.13202.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2401.13202/README.md.
-/

public import Papers.arxiv_2401_13202.EntropyEstimation
public import Papers.arxiv_2401_13202.VirtualSample

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Virtual Sample and Entropy Estimation (VSEE) Algorithm and PAC Learnability of DMCs

Formalization of the $(\alpha, \beta)$-virtual sample and entropy estimation (VSEE) algorithm
(Definition 3), its explicit and existential PAC sample-complexity guarantees for simultaneous code
rate and decoding-metric learning over discrete memoryless channels (Theorem 3), and the concrete
Section IV-B evaluation channel instantiation from Sections III, IV-B, and Appendix B of Jiakun Liu,
Wenyi Zhang, and H. Vincent Poor, *PAC Learnability for Reliable Communication over Discrete
Memoryless Channels* (`arXiv:2401.13202v1`).

Specifically, this module develops:
- The $(\alpha, \beta)$-VSEE mutual information estimator `vseeMutualInfoEstimate`, code-rate
  selector `vseeRate`, and combined learning algorithm `vseeAlgorithm`.
- The mutual-information estimation error radius `vseeErrorRadius` ($\rho(n, \delta)$), the
  three-entropy decomposition `channelMutualInfo_eq_pmfEntropyBase_add_sub`, and the explicit
  sample-complexity guarantee `one_sub_lt_prob_vseeAlgorithm_of_bounds`.
- The explicit sample-complexity threshold `vseeSampleComplexity`, its PAC guarantee
  `one_sub_lt_prob_vseeAlgorithm_of_vseeSampleComplexity_le`, the existential PAC learnability
  theorem `exists_sampleComplexity_vseeAlgorithm`, and the concrete Section IV-B evaluation channel
  theorem `eval_prob_vseeAlgorithm`.

## Main declarations

- `Papers.«arxiv-2401.13202».vseeMutualInfoEstimate`, `Papers.«arxiv-2401.13202».vseeRate`,
  `Papers.«arxiv-2401.13202».vseeAlgorithm`, `Papers.«arxiv-2401.13202».vseeErrorRadius`,
  `Papers.«arxiv-2401.13202».channelMutualInfo_eq_pmfEntropyBase_add_sub`,
  `Papers.«arxiv-2401.13202».one_sub_lt_prob_vseeAlgorithm_of_bounds`,
  `Papers.«arxiv-2401.13202».vseeSampleComplexity`,
  `Papers.«arxiv-2401.13202».one_sub_lt_prob_vseeAlgorithm_of_vseeSampleComplexity_le`,
  `Papers.«arxiv-2401.13202».exists_sampleComplexity_vseeAlgorithm`,
  `Papers.«arxiv-2401.13202».eval_prob_vseeAlgorithm`.

## Source correspondence

In `arXiv:2401.13202v1`:
- `sections/results.tex` (`\label{def:results.vseea}`, `\label{thm:results.vseea}`),
  `subsections/theoremproofs-vseea.tex` (`\label{u:theoremproofs.vseea}`,
  `\label{e:theoremproofs.vseea.scac}`, `\label{e:theoremproofs.vseea.scpc}`,
  `\label{e:theoremproofs.vseea.xentropy}`, `\label{e:theoremproofs.vseea.yentropy}`,
  `\label{e:theoremproofs.vseea.jointentropy}`, `\label{e:theoremproofs.vseea.pvsa}`,
  `\label{e:theoremproofs.vseea.success}`), and `subsections/evaluations-vseea.tex`
  (`\label{u:evaluations.vseea}`, `\label{e:evaluations.vseea.success}`):
  `vseeMutualInfoEstimate`, `vseeMutualInfoEstimate_def`, `vseeRate`, `vseeRate_def`,
  `vseeAlgorithm`, `vseeAlgorithm_def`, `vseeAlgorithm_fst`, `vseeAlgorithm_snd`,
  `vseeErrorRadius`, `vseeErrorRadius_def`, `channelMutualInfo_eq_pmfEntropyBase_add_sub`,
  `one_sub_lt_prob_vseeAlgorithm_of_bounds`, `vseeSampleComplexity`, `vseeSampleComplexity_def`,
  `one_sub_lt_prob_vseeAlgorithm_of_vseeSampleComplexity_le`,
  `exists_sampleComplexity_vseeAlgorithm`, `eval_prob_vseeAlgorithm`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_13202

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### The $(\alpha, \beta)$-VSEE algorithm and PAC learnability of DMCs
(`def:results.vseea`, `thm:results.vseea`, `subsections/theoremproofs-vseea.tex`,
`subsections/evaluations-vseea.tex`) -/

section VSEEAlgorithm

variable {X Y : Type*}

private lemma log_two_pos_vsee : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_exp_one_vsee : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
  rw [Real.logb, Real.log_exp]

private lemma toMeasure_pmf_pi_eq_measure_pi_vsee {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  rw [(PMF.pi p).toMeasure_eq_iff_eq_toPMF (Measure.pi fun i ↦ (p i).toMeasure)]
  ext s
  rw [Measure.toPMF_apply, PMF.pi_apply]
  have hsing : ({s} : Set (∀ i, α i)) = Set.univ.pi fun i ↦ {s i} := by
    ext s'
    simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    ((p i).toMeasure_apply_singleton (s i) (measurableSet_singleton (s i))).symm

private lemma toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi_vsee {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i)) (E : Set (∀ i, α i)) :
    ((PMF.pi p).toOuterMeasure E).toReal =
      (Measure.pi fun i ↦ (p i).toMeasure).real E := by
  rw [← (PMF.pi p).toMeasure_apply_eq_toOuterMeasure E, toMeasure_pmf_pi_eq_measure_pi_vsee p,
    measureReal_def]

/-- Miller–Madow mutual information estimator
$$\hat{I}(s) = \hat{H}_{\mathrm{MM}}(\{x_i\}_{i=1}^n, |X|) +
  \hat{H}_{\mathrm{MM}}(\{y_i\}_{i=1}^n, |Y|) -
  \hat{H}_{\mathrm{MM}}(s, |X|\,|Y|)$$
computed by the VSEE algorithm on a training sequence `s : Fin n → X × Y`. -/
def vseeMutualInfoEstimate [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (s : Fin n → X × Y) : ℝ :=
  millerMadowEntropy (fun i ↦ (s i).1) (Fintype.card X) +
    millerMadowEntropy (fun i ↦ (s i).2) (Fintype.card Y) -
    millerMadowEntropy s (Fintype.card X * Fintype.card Y)

/-- Definitional unfolding of `vseeMutualInfoEstimate`. -/
lemma vseeMutualInfoEstimate_def [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (s : Fin n → X × Y) :
    vseeMutualInfoEstimate s =
      millerMadowEntropy (fun i ↦ (s i).1) (Fintype.card X) +
        millerMadowEntropy (fun i ↦ (s i).2) (Fintype.card Y) -
        millerMadowEntropy s (Fintype.card X * Fintype.card Y) := rfl

/-- Backoff communication rate $R(s) = \hat{I}(s) - n^{-\beta}$ selected by the
$(\alpha, \beta)$-VSEE algorithm on a training sequence `s : Fin n → X × Y`. -/
def vseeRate [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (β : ℝ) (s : Fin n → X × Y) : ℝ :=
  vseeMutualInfoEstimate s - (n : ℝ) ^ (-β)

/-- Definitional unfolding of `vseeRate`. -/
lemma vseeRate_def [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (β : ℝ) (s : Fin n → X × Y) :
    vseeRate β s = vseeMutualInfoEstimate s - (n : ℝ) ^ (-β) := rfl

/-- The $(\alpha, \beta)$-virtual sample and entropy estimation (VSEE) algorithm mapping a training
sequence `s : Fin n → X × Y` to the pair `(virtualSampleMetric α s, vseeRate β s)` consisting of
the $\alpha$-virtual sample decoding metric and the backoff Miller–Madow code rate. -/
def vseeAlgorithm [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (α β : ℝ) (s : Fin n → X × Y) : (X × Y → ℝ) × ℝ :=
  (virtualSampleMetric α s, vseeRate β s)

/-- Definitional unfolding of `vseeAlgorithm`. -/
lemma vseeAlgorithm_def [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (α β : ℝ) (s : Fin n → X × Y) :
    vseeAlgorithm α β s = (virtualSampleMetric α s, vseeRate β s) := rfl

/-- First projection of `vseeAlgorithm α β s`: the $\alpha$-virtual sample decoding metric. -/
@[simp, grind =]
theorem vseeAlgorithm_fst [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (α β : ℝ) (s : Fin n → X × Y) :
    (vseeAlgorithm α β s).1 = virtualSampleMetric α s := rfl

/-- Second projection of `vseeAlgorithm α β s`: the backoff Miller–Madow code rate
`vseeRate β s`. -/
@[simp, grind =]
theorem vseeAlgorithm_snd [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {n : ℕ} (α β : ℝ) (s : Fin n → X × Y) :
    (vseeAlgorithm α β s).2 = vseeRate β s := rfl

/-- Mutual-information estimation error radius
$$\rho(n, \delta) = \frac{|X|\,|Y| + |X| + |Y| - 3}{2 n} \log_2 e +
  3 \log_2 n \sqrt{\frac{2}{n} \ln \frac{8}{\delta}}$$
bounding $|\hat{I}(S) - I(p, w)|$ with probability at least $1 - 3 \delta / 4$. -/
def vseeErrorRadius (cardX cardY n : ℕ) (δ : ℝ) : ℝ :=
  (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ) - 3) / (2 * (n : ℝ))) *
    Real.logb 2 (Real.exp 1) +
    3 * Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (8 / δ))

/-- Definitional unfolding of `vseeErrorRadius`. -/
lemma vseeErrorRadius_def (cardX cardY n : ℕ) (δ : ℝ) :
    vseeErrorRadius cardX cardY n δ =
      (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ) - 3) / (2 * (n : ℝ))) *
        Real.logb 2 (Real.exp 1) +
        3 * Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (8 / δ)) := rfl

/-- Three-entropy decomposition of base-$2$ channel mutual information:
$$I(p, w) = H_2(p) + H_2(p w) - H_2(p \times w).$$ -/
theorem channelMutualInfo_eq_pmfEntropyBase_add_sub [Fintype X] [Fintype Y]
    (p : PMF X) (w : DiscreteChannel X Y) :
    channelMutualInfo p w =
      pmfEntropyBase 2 p + pmfEntropyBase 2 (channelOutputPMF p w) -
        pmfEntropyBase 2 (channelJointPMF p w) := by
  rw [channelMutualInfo_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
    Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_channelJointPMF]
  ring

/-- Pushing a finite product PMF `PMF.pi q` forward coordinatewise along `f : α → β` yields the
product PMF `PMF.pi (fun i ↦ (q i).map f)`. -/
private lemma pmf_pi_map_coord {ι α β : Type*} [Fintype ι] [Finite α] [Finite β]
    (q : ∀ _ : ι, PMF α) (f : α → β) :
    (PMF.pi q).map (fun (s : ι → α) (i : ι) ↦ f (s i)) =
      PMF.pi (fun i ↦ (q i).map f) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    toMeasure_pmf_pi_eq_measure_pi_vsee, toMeasure_pmf_pi_eq_measure_pi_vsee]
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi ht)]
  have hpre :
      (fun (s : ι → α) (i : ι) ↦ f (s i)) ⁻¹' Set.univ.pi t =
        Set.univ.pi fun i ↦ f ⁻¹' t i := by
    ext s; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (ht i)]

/-- **Explicit sample-complexity guarantee for the $(\alpha, \beta)$-VSEE algorithm**:
if $1 / 2 < \alpha < 1$, $0 < \delta < 1$, $n \ge 2$, and $n$ satisfies the
three sample-complexity bounds
$$\ln(2)\, n^{1 - \alpha}\bigl(n^{-\beta} - \rho(n, \delta)\bigr) \ge |X|\,|Y|, \quad
  n^{-\beta} + \rho(n, \delta) \le \epsilon, \quad
  \left(\frac{1}{2} \ln \frac{4 |X|\,|Y|}{\delta}\right)^{1 / (2 \alpha - 1)} \le n,$$
then under an i.i.d. training sample $S \sim (p \times w)^n$, the pair
$(K, R) = \mathrm{vseeAlgorithm}\,\alpha\,\beta\,S$ satisfies
$$\Pr\bigl(I(p, w) - \epsilon \le R \le I_{\mathrm{LM}}(p, w, K)\bigr) > 1 - \delta.$$ -/
theorem one_sub_lt_prob_vseeAlgorithm_of_bounds
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {α β ε δ : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    (hδ₁ : 0 < δ) (hδ₂ : δ < 1) (p : PMF X) (w : DiscreteChannel X Y) {n : ℕ} (hn : 2 ≤ n)
    (hscac₁ : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      Real.log 2 * (n : ℝ) ^ (1 - α) *
        ((n : ℝ) ^ (-β) - vseeErrorRadius (Fintype.card X) (Fintype.card Y) n δ))
    (hscac₂ : (n : ℝ) ^ (-β) + vseeErrorRadius (Fintype.card X) (Fintype.card Y) n δ ≤ ε)
    (hscpc : ((1 / 2 : ℝ) * Real.log
      ((4 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ)) ^
      (1 / (2 * α - 1)) ≤ (n : ℝ)) :
    1 - δ < ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y |
        channelMutualInfo p w - ε ≤ (vseeAlgorithm α β s).2 ∧
          (vseeAlgorithm α β s).2 ≤ lmRate p w (vseeAlgorithm α β s).1}).toReal := by
  let _ : MeasurableSpace (X × Y) := ⊤
  have _ : MeasurableSingletonClass (X × Y) := ⟨fun _ ↦ trivial⟩
  obtain ⟨x₀, _⟩ := p.support_nonempty
  obtain ⟨y₀, _⟩ := (w x₀).support_nonempty
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty Y := ⟨y₀⟩
  have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardXY_pos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
    mul_pos hcardX_pos hcardY_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ4_pos : 0 < δ / 4 := by linarith
  have hδ4_lt1 : δ / 4 < 1 := by linarith
  have h8divδ : 2 / (δ / 4) = 8 / δ := by ring
  set ρ : ℝ := vseeErrorRadius (Fintype.card X) (Fintype.card Y) n δ
  set ε' : ℝ := (n : ℝ) ^ (-β) - ρ
  have hε'_pos : 0 < ε' := by
    have hpos_prod : 0 < Real.log 2 * (n : ℝ) ^ (1 - α) * ε' :=
      hcardXY_pos.trans_le hscac₁
    have hpos_left : 0 < Real.log 2 * (n : ℝ) ^ (1 - α) :=
      mul_pos log_two_pos_vsee (Real.rpow_pos_of_pos hn_pos (1 - α))
    exact pos_of_mul_pos_right hpos_prod hpos_left.le
  have hscac_vsa :
      (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε' * Real.log 2)) ^
        (1 / (1 - α)) ≤ (n : ℝ) := by
    have h1_sub_α_pos : 0 < 1 - α := by linarith
    have hdiv_le :
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε' * Real.log 2) ≤
          (n : ℝ) ^ (1 - α) := by
      rw [div_le_iff₀ (mul_pos hε'_pos log_two_pos_vsee)]
      linarith
    have hpow := Real.rpow_le_rpow
      (div_nonneg hcardXY_pos.le (mul_pos hε'_pos log_two_pos_vsee).le)
      hdiv_le (one_div_nonneg.mpr h1_sub_α_pos.le)
    rwa [← Real.rpow_mul hn_pos.le, mul_one_div_cancel h1_sub_α_pos.ne', Real.rpow_one] at hpow
  have hscpc_vsa :
      ((1 / 2 : ℝ) * Real.log
        (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (δ / 4))) ^
        (1 / (2 * α - 1)) ≤ (n : ℝ) := by
    have hrew :
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (δ / 4) =
          (4 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ := by ring
    rw [hrew]
    exact hscpc
  -- Define the four high-probability events `EX`, `EY`, `EXY`, and `EVSA`.
  set rX : ℝ := ((Fintype.card X : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) +
    Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (8 / δ))
  set rY : ℝ := ((Fintype.card Y : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) +
    Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (8 / δ))
  set rXY : ℝ :=
    (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - 1) / (2 * (n : ℝ)) *
      Real.logb 2 (Real.exp 1) +
    Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (8 / δ))
  have hr_sum : rX + rY + rXY = ρ := by
    dsimp [rX, rY, rXY, ρ, vseeErrorRadius]
    ring
  let EX : Set (Fin n → X × Y) :=
    {s | |millerMadowEntropy (fun i ↦ (s i).1) (Fintype.card X) - pmfEntropyBase 2 p| ≤ rX}
  let EY : Set (Fin n → X × Y) :=
    {s | |millerMadowEntropy (fun i ↦ (s i).2) (Fintype.card Y) -
      pmfEntropyBase 2 (channelOutputPMF p w)| ≤ rY}
  let EXY : Set (Fin n → X × Y) :=
    {s | |millerMadowEntropy s (Fintype.card X * Fintype.card Y) -
      pmfEntropyBase 2 (channelJointPMF p w)| ≤ rXY}
  let EVSA : Set (Fin n → X × Y) :=
    {s | channelMutualInfo p w - ε' < lmRate p w (virtualSampleMetric α s)}
  let G : Set (Fin n → X × Y) :=
    {s | channelMutualInfo p w - ε ≤ (vseeAlgorithm α β s).2 ∧
      (vseeAlgorithm α β s).2 ≤ lmRate p w (vseeAlgorithm α β s).1}
  set μ : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ (channelJointPMF p w).toMeasure
  have _ : IsProbabilityMeasure μ := inferInstance
  -- Lower bounds on `μ.real EX`, `μ.real EY`, `μ.real EXY`, and `μ.real EVSA`.
  have hEX_prob : 1 - δ / 4 ≤ μ.real EX := by
    rw [← toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi_vsee]
    have hmap := pmf_pi_map_coord (fun _ : Fin n ↦ channelJointPMF p w) Prod.fst
    simp only [map_fst_channelJointPMF] at hmap
    have hpre :
        EX = (fun (s : Fin n → X × Y) (i : Fin n) ↦ (s i).1) ⁻¹'
          {x : Fin n → X | |millerMadowEntropy x (Fintype.card X) - pmfEntropyBase 2 p| ≤ rX} :=
      rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
    have hlem := one_sub_le_prob_abs_millerMadowEntropy_sub_le p hn hδ4_pos hδ4_lt1
    rwa [h8divδ] at hlem
  have hEY_prob : 1 - δ / 4 ≤ μ.real EY := by
    rw [← toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi_vsee]
    have hmap := pmf_pi_map_coord (fun _ : Fin n ↦ channelJointPMF p w) Prod.snd
    simp only [map_snd_channelJointPMF] at hmap
    have hpre :
        EY = (fun (s : Fin n → X × Y) (i : Fin n) ↦ (s i).2) ⁻¹'
          {y : Fin n → Y |
            |millerMadowEntropy y (Fintype.card Y) -
              pmfEntropyBase 2 (channelOutputPMF p w)| ≤ rY} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
    have hlem := one_sub_le_prob_abs_millerMadowEntropy_sub_le
      (channelOutputPMF p w) hn hδ4_pos hδ4_lt1
    rwa [h8divδ] at hlem
  have hEXY_prob : 1 - δ / 4 ≤ μ.real EXY := by
    rw [← toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi_vsee]
    have hlem := one_sub_le_prob_abs_millerMadowEntropy_sub_le
      (channelJointPMF p w) hn hδ4_pos hδ4_lt1
    rw [Fintype.card_prod, Nat.cast_mul, h8divδ] at hlem
    exact hlem
  have hEVSA_prob : 1 - δ / 4 < μ.real EVSA := by
    rw [← toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi_vsee]
    exact one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric
      hα₁ hα₂ hε'_pos hδ4_pos hδ4_lt1 p w hscac_vsa hscpc_vsa
  -- Inclusion `EX ∩ EY ∩ EXY ∩ EVSA ⊆ G`, hence `Gᶜ ⊆ EXᶜ ∪ EYᶜ ∪ EXYᶜ ∪ EVSAᶜ`.
  have hcompl_sub : Gᶜ ⊆ EXᶜ ∪ EYᶜ ∪ EXYᶜ ∪ EVSAᶜ := by
    intro s hs
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, Decidable.not_not] at hnot
    rcases hnot with ⟨⟨⟨hsX, hsY⟩, hsXY⟩, hsVSA⟩
    rw [Set.mem_ofPred_eq, abs_le] at hsX hsY hsXY
    rw [Set.mem_ofPred_eq] at hsVSA
    have hMI := channelMutualInfo_eq_pmfEntropyBase_add_sub p w
    have hI_low : channelMutualInfo p w - ρ ≤ vseeMutualInfoEstimate s := by
      rw [vseeMutualInfoEstimate_def, hMI, ← hr_sum]
      linarith [hsX.1, hsY.1, hsXY.2]
    have hI_high : vseeMutualInfoEstimate s ≤ channelMutualInfo p w + ρ := by
      rw [vseeMutualInfoEstimate_def, hMI, ← hr_sum]
      linarith [hsX.2, hsY.2, hsXY.1]
    have hsG : s ∈ G := by
      simp only [G, Set.mem_ofPred_eq, vseeAlgorithm_fst, vseeAlgorithm_snd, vseeRate_def]
      dsimp [ε'] at hsVSA
      exact ⟨by linarith, by linarith⟩
    exact hs hsG
  rw [toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi_vsee (fun _ : Fin n ↦ channelJointPMF p w) G]
  have hcompl_G : μ.real Gᶜ = 1 - μ.real G := by
    linarith [probReal_add_probReal_compl (μ := μ) G.toFinite.measurableSet]
  have hcompl_EX : μ.real EXᶜ = 1 - μ.real EX := by
    linarith [probReal_add_probReal_compl (μ := μ) EX.toFinite.measurableSet]
  have hcompl_EY : μ.real EYᶜ = 1 - μ.real EY := by
    linarith [probReal_add_probReal_compl (μ := μ) EY.toFinite.measurableSet]
  have hcompl_EXY : μ.real EXYᶜ = 1 - μ.real EXY := by
    linarith [probReal_add_probReal_compl (μ := μ) EXY.toFinite.measurableSet]
  have hcompl_EVSA : μ.real EVSAᶜ = 1 - μ.real EVSA := by
    linarith [probReal_add_probReal_compl (μ := μ) EVSA.toFinite.measurableSet]
  have hunion :
      μ.real Gᶜ ≤ μ.real EXᶜ + μ.real EYᶜ + μ.real EXYᶜ + μ.real EVSAᶜ := by
    have h0 := measureReal_mono hcompl_sub (measure_ne_top μ _)
    have h1 := measureReal_union_le (μ := μ) (EXᶜ ∪ EYᶜ ∪ EXYᶜ) EVSAᶜ
    have h2 := measureReal_union_le (μ := μ) (EXᶜ ∪ EYᶜ) EXYᶜ
    have h3 := measureReal_union_le (μ := μ) EXᶜ EYᶜ
    linarith
  linarith

/-- Explicit sample-complexity threshold $\nu(\alpha, \beta, \epsilon, \delta) \in \mathbb{N}$ for
the $(\alpha, \beta)$-VSEE algorithm on alphabets of cardinalities `cardX` and `cardY`. -/
def vseeSampleComplexity (cardX cardY : ℕ) (α β ε δ : ℝ) : ℕ :=
  let γ : ℝ := (1 / 2 - β) / 2
  let C : ℝ :=
    (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ)) / 2) * Real.logb 2 (Real.exp 1) +
      (3 / (γ * Real.log 2)) * Real.sqrt (2 * Real.log (8 / δ))
  let N₁ : ℝ := (2 * C) ^ (1 / γ)
  let N₂ : ℝ := (3 / (2 * ε)) ^ (1 / β)
  let N₃ : ℝ := (2 * (cardX : ℝ) * (cardY : ℝ) / Real.log 2) ^ (1 / (1 - α - β))
  let N₄ : ℝ :=
    ((1 / 2 : ℝ) * Real.log ((4 * (cardX : ℝ) * (cardY : ℝ)) / δ)) ^ (1 / (2 * α - 1))
  max 2 (Nat.ceil (max (max N₁ N₂) (max N₃ N₄)))

/-- Definitional unfolding of `vseeSampleComplexity`. -/
lemma vseeSampleComplexity_def (cardX cardY : ℕ) (α β ε δ : ℝ) :
    vseeSampleComplexity cardX cardY α β ε δ =
      let γ : ℝ := (1 / 2 - β) / 2
      let C : ℝ :=
        (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ)) / 2) *
          Real.logb 2 (Real.exp 1) +
          (3 / (γ * Real.log 2)) * Real.sqrt (2 * Real.log (8 / δ))
      let N₁ : ℝ := (2 * C) ^ (1 / γ)
      let N₂ : ℝ := (3 / (2 * ε)) ^ (1 / β)
      let N₃ : ℝ := (2 * (cardX : ℝ) * (cardY : ℝ) / Real.log 2) ^ (1 / (1 - α - β))
      let N₄ : ℝ :=
        ((1 / 2 : ℝ) * Real.log ((4 * (cardX : ℝ) * (cardY : ℝ)) / δ)) ^ (1 / (2 * α - 1))
      max 2 (Nat.ceil (max (max N₁ N₂) (max N₃ N₄))) := rfl

/-- Elementary power bound on the natural logarithm: for `0 < x` and `0 < γ`,
`Real.log x ≤ x ^ γ / γ`. -/
private lemma log_le_rpow_div {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    Real.log x ≤ x ^ γ / γ := by
  rw [le_div_iff₀ hγ, mul_comm, ← Real.log_rpow hx]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx γ)
  linarith

/-- Whenever `1 / 2 < α`, `0 < β`, `α + β < 1`, `0 < ε`, `0 < δ < 1`, and
`vseeSampleComplexity cardX cardY α β ε δ ≤ n`, `n` satisfies `2 ≤ n` and the three sample
complexity inequalities of `one_sub_lt_prob_vseeAlgorithm_of_bounds`. -/
private lemma vseeSampleComplexity_spec {cardX cardY : ℕ} {α β ε δ : ℝ}
    (hα₁ : 1 / 2 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hε : 0 < ε)
    (hδ₁ : 0 < δ) (hδ₂ : δ < 1) {n : ℕ}
    (hn : vseeSampleComplexity cardX cardY α β ε δ ≤ n) :
    2 ≤ n ∧
      (cardX : ℝ) * (cardY : ℝ) ≤
        Real.log 2 * (n : ℝ) ^ (1 - α) *
          ((n : ℝ) ^ (-β) - vseeErrorRadius cardX cardY n δ) ∧
      (n : ℝ) ^ (-β) + vseeErrorRadius cardX cardY n δ ≤ ε ∧
      ((1 / 2 : ℝ) * Real.log ((4 * (cardX : ℝ) * (cardY : ℝ)) / δ)) ^
        (1 / (2 * α - 1)) ≤ (n : ℝ) := by
  rw [vseeSampleComplexity_def] at hn
  dsimp only at hn
  set γ : ℝ := (1 / 2 - β) / 2
  set C : ℝ :=
    (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ)) / 2) * Real.logb 2 (Real.exp 1) +
      (3 / (γ * Real.log 2)) * Real.sqrt (2 * Real.log (8 / δ))
  set N₁ : ℝ := (2 * C) ^ (1 / γ)
  set N₂ : ℝ := (3 / (2 * ε)) ^ (1 / β)
  set N₃ : ℝ := (2 * (cardX : ℝ) * (cardY : ℝ) / Real.log 2) ^ (1 / (1 - α - β))
  set N₄ : ℝ :=
    ((1 / 2 : ℝ) * Real.log ((4 * (cardX : ℝ) * (cardY : ℝ)) / δ)) ^ (1 / (2 * α - 1))
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hceil : Nat.ceil (max (max N₁ N₂) (max N₃ N₄)) ≤ n := (le_max_right 2 _).trans hn
  have hmax : max (max N₁ N₂) (max N₃ N₄) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hN₁ : N₁ ≤ (n : ℝ) := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hmax
  have hN₂ : N₂ ≤ (n : ℝ) := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hmax
  have hN₃ : N₃ ≤ (n : ℝ) := ((le_max_left N₃ N₄).trans (le_max_right _ _)).trans hmax
  have hN₄ : N₄ ≤ (n : ℝ) := ((le_max_right N₃ N₄).trans (le_max_right _ _)).trans hmax
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have h1_sub_αβ_pos : 0 < 1 - α - β := by linarith
  have hlog8_pos : 0 < Real.log (8 / δ) := Real.log_pos ((one_lt_div hδ₁).mpr (by linarith))
  have hlog2e_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [logb_two_exp_one_vsee]; exact one_div_pos.mpr log_two_pos_vsee
  have hC_pos : 0 < C := by
    dsimp [C]
    refine add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg (by positivity) (by norm_num)) hlog2e_pos.le)
      (mul_pos (div_pos (by norm_num) (mul_pos hγ_pos log_two_pos_vsee))
        (Real.sqrt_pos.mpr (mul_pos (by norm_num) hlog8_pos)))
  -- Bound `vseeErrorRadius cardX cardY n δ ≤ C * n ^ (-β) * n ^ (-γ)`.
  set C₁ : ℝ :=
    (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ)) / 2) * Real.logb 2 (Real.exp 1)
  set C₂ : ℝ := (3 / (γ * Real.log 2)) * Real.sqrt (2 * Real.log (8 / δ))
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (div_nonneg (by positivity) (by norm_num)) hlog2e_pos.le
  have hρ_le :
      vseeErrorRadius cardX cardY n δ ≤ C * (n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ) := by
    rw [vseeErrorRadius_def]
    have hinv_n : (1 / (n : ℝ)) ≤ (n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp [γ]; linarith)
    have hterm1 :
        (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ) - 3) / (2 * (n : ℝ))) *
          Real.logb 2 (Real.exp 1) ≤ C₁ * ((n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ)) := by
      have h1 :
          (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ) - 3) / (2 * (n : ℝ))) ≤
          (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ)) / 2) * (1 / (n : ℝ)) := by
        rw [div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc
        (((cardX : ℝ) * (cardY : ℝ) + (cardX : ℝ) + (cardY : ℝ) - 3) / (2 * (n : ℝ))) *
            Real.logb 2 (Real.exp 1)
          ≤ C₁ * (1 / (n : ℝ)) := by
            dsimp [C₁]
            have := mul_le_mul_of_nonneg_right h1 hlog2e_pos.le
            linarith
        _ ≤ C₁ * ((n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ)) := mul_le_mul_of_nonneg_left hinv_n hC₁_nn
    have hterm2 :
        3 * Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (8 / δ)) ≤
          C₂ * ((n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ)) := by
      have hsqrt_split :
          Real.sqrt ((2 / (n : ℝ)) * Real.log (8 / δ)) =
            Real.sqrt (2 * Real.log (8 / δ)) * (n : ℝ) ^ (- (1 / 2 : ℝ)) := by
        rw [div_mul_eq_mul_div, Real.sqrt_div (mul_pos (by norm_num) hlog8_pos).le,
          div_eq_mul_inv, Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_neg hn_pos.le]
      have hlogb_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ γ / (γ * Real.log 2) := by
        rw [Real.logb, ← div_div]
        exact div_le_div_of_nonneg_right (log_le_rpow_div hn_pos hγ_pos) log_two_pos_vsee.le
      have hexp_id :
          (n : ℝ) ^ γ * (n : ℝ) ^ (- (1 / 2 : ℝ)) = (n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; dsimp [γ]; ring
      rw [hsqrt_split]
      calc
        3 * Real.logb 2 (n : ℝ) * (Real.sqrt (2 * Real.log (8 / δ)) * (n : ℝ) ^ (- (1 / 2 : ℝ)))
          ≤ 3 * ((n : ℝ) ^ γ / (γ * Real.log 2)) *
              (Real.sqrt (2 * Real.log (8 / δ)) * (n : ℝ) ^ (- (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogb_le (by norm_num))
              (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn_pos.le _))
        _ = C₂ * ((n : ℝ) ^ γ * (n : ℝ) ^ (- (1 / 2 : ℝ))) := by dsimp [C₂]; ring
        _ = C₂ * ((n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ)) := by rw [hexp_id]
    have hadd := add_le_add hterm1 hterm2
    have hC_eq : C₁ * ((n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ)) +
        C₂ * ((n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ)) = C * (n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ) := by
      dsimp [C, C₁, C₂]; ring
    linarith
  -- Deduce `C * (n : ℝ) ^ (-γ) ≤ 1 / 2` from `N₁ ≤ n`, hence `ρ ≤ (1 / 2) * n ^ (-β)`.
  have hC_nγ : C * (n : ℝ) ^ (-γ) ≤ 1 / 2 := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hN₁ hγ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hpow
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hn_pos γ)]
    linarith
  have hρ_half : vseeErrorRadius cardX cardY n δ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-β) := by
    calc
      vseeErrorRadius cardX cardY n δ ≤ C * (n : ℝ) ^ (-β) * (n : ℝ) ^ (-γ) := hρ_le
      _ = (C * (n : ℝ) ^ (-γ)) * (n : ℝ) ^ (-β) := by ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right hC_nγ (Real.rpow_nonneg hn_pos.le _)
  -- Deduce `(3 / 2) * n ^ (-β) ≤ ε` from `N₂ ≤ n`.
  have hscac₂ : (n : ℝ) ^ (-β) + vseeErrorRadius cardX cardY n δ ≤ ε := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hN₂ hβ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
    have hnβ : (3 / 2 : ℝ) * (n : ℝ) ^ (-β) ≤ ε := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos hn_pos β)]
      have h1 := mul_le_mul_of_nonneg_left hpow hε.le
      have h2 : ε * (3 / (2 * ε)) = 3 / 2 := by
        have := hε.ne'
        field_simp
      linarith
    linarith
  -- Deduce `hscac₁` from `N₃ ≤ n` and `hρ_half`.
  have hscac₁ :
      (cardX : ℝ) * (cardY : ℝ) ≤
        Real.log 2 * (n : ℝ) ^ (1 - α) *
          ((n : ℝ) ^ (-β) - vseeErrorRadius cardX cardY n δ) := by
    have hbase_nn : 0 ≤ 2 * (cardX : ℝ) * (cardY : ℝ) / Real.log 2 :=
      div_nonneg (by positivity) log_two_pos_vsee.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hN₃ h1_sub_αβ_pos.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel h1_sub_αβ_pos.ne', Real.rpow_one] at hpow
    rw [div_le_iff₀ log_two_pos_vsee] at hpow
    have hrpow_split : (n : ℝ) ^ (1 - α - β) = (n : ℝ) ^ (1 - α) * (n : ℝ) ^ (-β) := by
      rw [sub_eq_add_neg (1 - α) β, Real.rpow_add hn_pos]
    rw [hrpow_split] at hpow
    have hdiff_ge :
        (1 / 2 : ℝ) * (n : ℝ) ^ (-β) ≤ (n : ℝ) ^ (-β) - vseeErrorRadius cardX cardY n δ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge
      (mul_nonneg log_two_pos_vsee.le (Real.rpow_nonneg hn_pos.le (1 - α)))
    linarith
  exact ⟨hn2, hscac₁, hscac₂, hN₄⟩

/-- **Explicit PAC learnability guarantee for the $(\alpha, \beta)$-VSEE algorithm**:
whenever $1 / 2 < \alpha$, $0 < \beta$, $\alpha + \beta < 1$, $0 < \epsilon$, $0 < \delta < 1$,
and $n \ge \mathrm{vseeSampleComplexity}\,(|X|)\,(|Y|)\,\alpha\,\beta\,\epsilon\,\delta$, under an
i.i.d. training sample $S \sim (p \times w)^n$, the pair
$(K, R) = \mathrm{vseeAlgorithm}\,\alpha\,\beta\,S$ satisfies
$$\Pr\bigl(I(p, w) - \epsilon \le R \le I_{\mathrm{LM}}(p, w, K)\bigr) > 1 - \delta.$$ -/
theorem one_sub_lt_prob_vseeAlgorithm_of_vseeSampleComplexity_le
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {α β ε δ : ℝ} (hα₁ : 1 / 2 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hε : 0 < ε)
    (hδ₁ : 0 < δ) (hδ₂ : δ < 1) (p : PMF X) (w : DiscreteChannel X Y) {n : ℕ}
    (hn : vseeSampleComplexity (Fintype.card X) (Fintype.card Y) α β ε δ ≤ n) :
    1 - δ < ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y |
        channelMutualInfo p w - ε ≤ (vseeAlgorithm α β s).2 ∧
          (vseeAlgorithm α β s).2 ≤ lmRate p w (vseeAlgorithm α β s).1}).toReal := by
  have hα₂ : α < 1 := by linarith
  obtain ⟨hn2, hscac₁, hscac₂, hscpc⟩ :=
    vseeSampleComplexity_spec hα₁ hβ hαβ hε hδ₁ hδ₂ hn
  exact one_sub_lt_prob_vseeAlgorithm_of_bounds hα₁ hα₂ hδ₁ hδ₂ p w hn2 hscac₁ hscac₂ hscpc

/-- **PAC learnability of discrete memoryless channels via the $(\alpha, \beta)$-VSEE algorithm**:
for any finite alphabets `X` and `Y`, there exists a sample-complexity function
$\nu : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{N}$ such that whenever
$\alpha > 1 / 2$, $\beta > 0$, $\alpha + \beta < 1$, $\epsilon > 0$, $0 < \delta < 1$, $p$ is an
input PMF on $X$, $w$ is a discrete memoryless channel from $X$ to $Y$, and
$n \ge \nu(\alpha, \beta, \epsilon, \delta)$, the $(\alpha, \beta)$-VSEE algorithm on an i.i.d.
training sample $S \sim (p \times w)^n$ returns $(K, R) = \mathrm{vseeAlgorithm}\,\alpha\,\beta\,S$
satisfying
$$\Pr\bigl(I(p, w) - \epsilon \le R \le I_{\mathrm{LM}}(p, w, K)\bigr) > 1 - \delta.$$ -/
theorem exists_sampleComplexity_vseeAlgorithm
    (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    ∃ ν : ℝ → ℝ → ℝ → ℝ → ℕ,
      ∀ {α β ε δ : ℝ}, 1 / 2 < α → 0 < β → α + β < 1 → 0 < ε → 0 < δ → δ < 1 →
        ∀ (p : PMF X) (w : DiscreteChannel X Y) {n : ℕ}, ν α β ε δ ≤ n →
          1 - δ < ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
            {s : Fin n → X × Y |
              channelMutualInfo p w - ε ≤ (vseeAlgorithm α β s).2 ∧
                (vseeAlgorithm α β s).2 ≤ lmRate p w (vseeAlgorithm α β s).1}).toReal :=
  ⟨vseeSampleComplexity (Fintype.card X) (Fintype.card Y),
    fun hα₁ hβ hαβ hε hδ₁ hδ₂ p w _ hn ↦
      one_sub_lt_prob_vseeAlgorithm_of_vseeSampleComplexity_le hα₁ hβ hαβ hε hδ₁ hδ₂ p w hn⟩

/-- **Concrete Section IV-B PAC guarantee for the $(0.5325, 0.45)$-VSEE algorithm on the evaluation
DMC**: on `evalInputPMF` and `evalChannel` with hyperparameters $\alpha = 213 / 400$ ($0.5325$) and
$\beta = 9 / 20$ ($0.45$), accuracy $\epsilon = 1 / 20$ ($0.05$), and confidence
$\delta = 1 / 10$ ($0.1$), for every sample size
$n \ge \mathrm{vseeSampleComplexity}\,2\,3\,(213/400)\,(9/20)\,(1/20)\,(1/10)$, the
$(0.5325, 0.45)$-VSEE algorithm achieves
$$I(\mathrm{evalInputPMF}, \mathrm{evalChannel}) - \frac{1}{20} \le R \le
  I_{\mathrm{LM}}(\mathrm{evalInputPMF}, \mathrm{evalChannel}, K)$$
with probability strictly greater than $9 / 10$. -/
theorem eval_prob_vseeAlgorithm {n : ℕ}
    (hn : vseeSampleComplexity 2 3 (213 / 400) (9 / 20) (1 / 20) (1 / 10) ≤ n) :
    9 / 10 < ((PMF.pi fun _ : Fin n ↦ channelJointPMF evalInputPMF evalChannel).toOuterMeasure
      {s : Fin n → Fin 2 × Fin 3 |
        channelMutualInfo evalInputPMF evalChannel - 1 / 20 ≤
          (vseeAlgorithm (213 / 400) (9 / 20) s).2 ∧
        (vseeAlgorithm (213 / 400) (9 / 20) s).2 ≤
          lmRate evalInputPMF evalChannel (vseeAlgorithm (213 / 400) (9 / 20) s).1}).toReal := by
  have hn' :
      vseeSampleComplexity (Fintype.card (Fin 2)) (Fintype.card (Fin 3))
        (213 / 400) (9 / 20) (1 / 20) (1 / 10) ≤ n := by
    simpa only [Fintype.card_fin] using hn
  have hprob := one_sub_lt_prob_vseeAlgorithm_of_vseeSampleComplexity_le
    (by norm_num : (1 / 2 : ℝ) < 213 / 400) (by norm_num : (0 : ℝ) < 9 / 20)
    (by norm_num : (213 / 400 : ℝ) + 9 / 20 < 1) (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
    evalInputPMF evalChannel hn'
  linarith

end VSEEAlgorithm

end Papers.arxiv_2401_13202

end
