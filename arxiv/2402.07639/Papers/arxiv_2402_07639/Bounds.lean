module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Weingarten, Zohar Yakhini, Moshe
   Butman, Ran Gilad-Bachrach, "Tighter Bounds on the Information Bottleneck with Application to
   Deep Learning", arXiv:2402.07639 (v1), https://arxiv.org/abs/2402.07639. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Defs

import Mathlib.Tactic

/-!
# Information Bottleneck Objective and Component Bounds

Information Bottleneck (IB) joint Markov model $Z \leftrightarrow X \leftrightarrow Y$, rate
$I(Z; X)$, relevance $I(Z; Y)$, Lagrangian objective $L_{\mathrm{IB}} = \beta I(Z; X) - I(Z; Y)$,
variational prior KL upper bound on $I(Z; X)$, variational decoder cross-entropy and truncated
conditional entropy lower bounds on $I(Z; Y)$, and the resulting IB upper bound.

## Main declarations

- `Papers.«arxiv-2402.07639».ibJointPMF`, `Papers.«arxiv-2402.07639».ibSourceX`,
  `Papers.«arxiv-2402.07639».ibTargetY`, `Papers.«arxiv-2402.07639».ibMarginalYZ`,
  `Papers.«arxiv-2402.07639».ibMarginalZ`.
- `Papers.«arxiv-2402.07639».ibRate`, `Papers.«arxiv-2402.07639».ibRelevance`,
  `Papers.«arxiv-2402.07639».ibObjective`, `Papers.«arxiv-2402.07639».ibObjectiveTishby`.
- `Papers.«arxiv-2402.07639».priorKLExpectation`,
  `Papers.«arxiv-2402.07639».decoderCrossEntropy`,
  `Papers.«arxiv-2402.07639».decoderCondEntropy`.
- `Papers.«arxiv-2402.07639».measure_mutualInfo_le_klDiv_prior`,
  `Papers.«arxiv-2402.07639».ibRate_le_priorKLExpectation`,
  `Papers.«arxiv-2402.07639».ibRelevance_ge_neg_decoderCrossEntropy_add_entropy`,
  `Papers.«arxiv-2402.07639».ibRelevance_ge_truncated`,
  `Papers.«arxiv-2402.07639».ibRelevance_ge_markov_truncated`,
  `Papers.«arxiv-2402.07639».ibObjective_le_upperBound`.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2402.07639v1`):
- Section 1.1 (`arxiv_version.tex:214-231`): entropy, cross-entropy, KL divergence, and mutual
  information formulas on canonical `PaperLib.InformationTheory` carriers.
- Section 2.1 (`arxiv_version.tex:244-254`): Markov chain $Z \leftrightarrow X \leftrightarrow Y$
  (`ibJointPMF`) and Tishby Lagrangian `ibObjectiveTishby`.
- Section 3.1, equations `eq:i_z_x1`, `eq:d_kl`, `eq:i_z_x2` (`arxiv_version.tex:393-409`):
  `measure_mutualInfo_le_klDiv_prior`, `ibRate_le_priorKLExpectation`.
- Section 3.1, equations `eq:d_kl2`, `eq:i_z_y` (`arxiv_version.tex:413-426`):
  `ibRelevance_ge_neg_decoderCrossEntropy_add_entropy`.
- Section 3.1, equation `eq:i_z_y2` (`arxiv_version.tex:428-437`):
  `ibRelevance_ge_truncated`.
- Section 3.1, equation `eq:i_z_y3` (`arxiv_version.tex:439-446`):
  `ibRelevance_ge_markov_truncated`.
- Section 3.1, equation `eq:l_ub` (`arxiv_version.tex:448-460`):
  `ibObjective_le_upperBound` (formalizing the mathematically consistent bound with $\beta \ge 0$
  and $-\min\{H_{p^*}(Y), H_c(Y \mid Z)\}$; see `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2402_07639

section MarkovModel

variable {X Y Z : Type*}

/-- Source input marginal $p^*(x) = \sum_{y} p^*(x, y)$ of a joint source law `pXY`. -/
def ibSourceX (pXY : PMF (X × Y)) : PMF X := pXY.map Prod.fst

/-- Definitional unfolding of `ibSourceX`. -/
lemma ibSourceX_def (pXY : PMF (X × Y)) : ibSourceX pXY = pXY.map Prod.fst := rfl

/-- Target label marginal $p^*(y) = \sum_{x} p^*(x, y)$ of a joint source law `pXY`. -/
def ibTargetY (pXY : PMF (X × Y)) : PMF Y := pXY.map Prod.snd

/-- Definitional unfolding of `ibTargetY`. -/
lemma ibTargetY_def (pXY : PMF (X × Y)) : ibTargetY pXY = pXY.map Prod.snd := rfl

/-- Joint probability mass function $p(x, y, z) = p^*(x, y) e(z \mid x)$ encoding the
Information Bottleneck Markov chain $Z \leftrightarrow X \leftrightarrow Y$. -/
def ibJointPMF (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) : PMF (X × Y × Z) :=
  pXY.bind fun xy ↦ (e xy.1).map fun z ↦ (xy.1, xy.2, z)

/-- Definitional unfolding of `ibJointPMF`. -/
lemma ibJointPMF_def (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibJointPMF pXY e = pXY.bind fun xy ↦ (e xy.1).map fun z ↦ (xy.1, xy.2, z) := rfl

/-- Pointwise evaluation of `ibJointPMF pXY e` at `(x, y, z)` equals `pXY (x, y) * e x z`. -/
@[simp, grind =]
theorem ibJointPMF_apply (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (x : X) (y : Y) (z : Z) :
    ibJointPMF pXY e (x, y, z) = pXY (x, y) * e x z := by
  classical
  rw [ibJointPMF_def, PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'
      simp [hz'.symm]
  · intro xy' hxy'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro z'
    have hne : (x, y, z) ≠ (xy'.1, xy'.2, z') := fun h ↦ hxy' (by cases h; rfl)
    simp [hne]

/-- Joint `(Y, Z)` marginal $p(y, z) = \sum_{x} p^*(x, y) e(z \mid x)$ induced by `pXY` and
encoder `e`. -/
def ibMarginalYZ (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) : PMF (Y × Z) :=
  (ibJointPMF pXY e).map fun t ↦ (t.2.1, t.2.2)

/-- Definitional unfolding of `ibMarginalYZ`. -/
lemma ibMarginalYZ_def (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibMarginalYZ pXY e = (ibJointPMF pXY e).map fun t ↦ (t.2.1, t.2.2) := rfl

/-- Latent representation marginal $p_e(z) = \sum_{x} p^*(x) e(z \mid x)$. -/
def ibMarginalZ (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) : PMF Z :=
  channelOutputPMF (ibSourceX pXY) e

/-- Definitional unfolding of `ibMarginalZ`. -/
lemma ibMarginalZ_def (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibMarginalZ pXY e = channelOutputPMF (ibSourceX pXY) e := rfl

private lemma fin_tsum_eq_sum {α : Type*} [Fintype α] (f : α → ℝ≥0∞) :
    ∑' a : α, f a = ∑ a : α, f a :=
  tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha

/-- On a finite input alphabet `X`, `ibMarginalYZ pXY e (y, z) = ∑ x : X, pXY (x, y) * e x z`. -/
theorem ibMarginalYZ_apply [Fintype X] (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (y : Y) (z : Z) :
    ibMarginalYZ pXY e (y, z) = ∑ x : X, pXY (x, y) * e x z := by
  classical
  rw [ibMarginalYZ_def, PMF.map_apply]
  have hprod :
      (∑' a : X × Y × Z, if (y, z) = (a.2.1, a.2.2) then ibJointPMF pXY e a else 0) =
        ∑' (x : X) (yz : Y × Z), if (y, z) = yz then ibJointPMF pXY e (x, yz.1, yz.2) else 0 :=
    tsum_prod (f := fun (x : X) (yz : Y × Z) ↦
      if (y, z) = yz then ibJointPMF pXY e (x, yz.1, yz.2) else 0)
  convert hprod.trans ?_
  rw [fin_tsum_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_eq_single (y, z)]
  · simp
  · intro yz hyz
    simp [hyz.symm]

/-- Pointwise evaluation of `ibSourceX pXY` on a finite target alphabet `Y`. -/
theorem ibSourceX_apply [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    ibSourceX pXY x = ∑ y : Y, pXY (x, y) := by
  classical
  rw [ibSourceX_def, PMF.map_apply,
    tsum_prod (f := fun (x' : X) (y : Y) ↦ if x = x' then pXY (x', y) else 0),
    tsum_eq_single x]
  · rw [fin_tsum_eq_sum]
    simp
  · intro x' hx'
    exact tsum_eq_zero_iff.mpr fun y ↦ by simp [hx'.symm]

/-- Pointwise evaluation of `ibTargetY pXY` on a finite input alphabet `X`. -/
theorem ibTargetY_apply [Fintype X] (pXY : PMF (X × Y)) (y : Y) :
    ibTargetY pXY y = ∑ x : X, pXY (x, y) := by
  classical
  rw [ibTargetY_def, PMF.map_apply,
    tsum_prod (f := fun (x : X) (y' : Y) ↦ if y = y' then pXY (x, y') else 0),
    fin_tsum_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_eq_single y]
  · simp
  · intro y' hy'
    simp [hy'.symm]

/-- First coordinate marginal of `ibMarginalYZ pXY e` equals `ibTargetY pXY`. -/
@[simp, grind =]
theorem map_fst_ibMarginalYZ (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    (ibMarginalYZ pXY e).map Prod.fst = ibTargetY pXY := by
  rw [ibMarginalYZ_def, PMF.map_comp, ibJointPMF_def, PMF.map_bind, ibTargetY_def]
  have hrow :
      (fun xy : X × Y ↦ ((e xy.1).map fun z ↦ (xy.1, xy.2, z)).map
        (Prod.fst ∘ fun t : X × Y × Z ↦ (t.2.1, t.2.2))) = fun xy ↦ PMF.pure xy.2 :=
    funext fun xy ↦ by
      rw [PMF.map_comp]
      exact PMF.map_const (e xy.1) xy.2
  rw [hrow]
  exact PMF.bind_pure_comp Prod.snd pXY

/-- Second coordinate marginal of `ibMarginalYZ pXY e` equals `ibMarginalZ pXY e`. -/
@[simp, grind =]
theorem map_snd_ibMarginalYZ (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    (ibMarginalYZ pXY e).map Prod.snd = ibMarginalZ pXY e := by
  rw [ibMarginalYZ_def, PMF.map_comp, ibJointPMF_def, PMF.map_bind, ibMarginalZ_def,
    ibSourceX_def, channelOutputPMF_def, PMF.bind_map]
  refine congrArg (pXY.bind ·) (funext fun xy ↦ ?_)
  rw [PMF.map_comp]
  exact PMF.map_id (e xy.1)

end MarkovModel

section ObjectivesAndBounds

variable {X Y Z : Type*}

/-- General measure-theoretic upper bound on mutual information $I(X; Z) \le
D_{\mathrm{KL}}(P_{X,Z} \Vert P_X \otimes R)$ in terms of any variational prior probability
measure $R$, corresponding to `eq:i_z_x2` in `arxiv_version.tex:408`. -/
theorem measure_mutualInfo_le_klDiv_prior [MeasurableSpace X] [MeasurableSpace Z]
    (ρ : Measure (X × Z)) (r : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure r] :
    mutualInfo ρ ≤ klDiv ρ (ρ.fst.prod r) :=
  mutualInfo_le_klDiv_fst_prod ρ r

/-- Information Bottleneck rate term $I(Z; X) = I_{\mathrm{nat}}(p_X, e)$ measured in nats. -/
def ibRate [Fintype X] [Fintype Z] (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) : ℝ :=
  channelMutualInfoNat (ibSourceX pXY) e

/-- Definitional unfolding of `ibRate`. -/
lemma ibRate_def [Fintype X] [Fintype Z] (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibRate pXY e = channelMutualInfoNat (ibSourceX pXY) e := rfl

/-- Information Bottleneck relevance term $I(Z; Y)$ measured in nats via
`InformationTheory.mutualInfo` on the induced `(Y, Z)` marginal law. -/
def ibRelevance [MeasurableSpace Y] [MeasurableSpace Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) : ℝ :=
  (mutualInfo (ibMarginalYZ pXY e).toMeasure).toReal

/-- Definitional unfolding of `ibRelevance`. -/
lemma ibRelevance_def [MeasurableSpace Y] [MeasurableSpace Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibRelevance pXY e = (mutualInfo (ibMarginalYZ pXY e).toMeasure).toReal := rfl

/-- Information Bottleneck Lagrangian objective $L_{\mathrm{IB}}(\beta) = \beta I(Z; X) - I(Z; Y)$
(`arxiv_version.tex:460`). -/
def ibObjective [Fintype X] [Fintype Z] [MeasurableSpace Y] [MeasurableSpace Z]
    (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) : ℝ :=
  β * ibRate pXY e - ibRelevance pXY e

/-- Definitional unfolding of `ibObjective`. -/
lemma ibObjective_def [Fintype X] [Fintype Z] [MeasurableSpace Y] [MeasurableSpace Z]
    (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibObjective β pXY e = β * ibRate pXY e - ibRelevance pXY e := rfl

/-- Tishby's alternative IB Lagrangian parameterization $L_{P(Z|X)} = I(Z; X) - \beta I(Z; Y)$
(`arxiv_version.tex:251`). -/
def ibObjectiveTishby [Fintype X] [Fintype Z] [MeasurableSpace Y] [MeasurableSpace Z]
    (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) : ℝ :=
  ibRate pXY e - β * ibRelevance pXY e

/-- Definitional unfolding of `ibObjectiveTishby`. -/
lemma ibObjectiveTishby_def [Fintype X] [Fintype Z] [MeasurableSpace Y] [MeasurableSpace Z]
    (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibObjectiveTishby β pXY e = ibRate pXY e - β * ibRelevance pXY e := rfl

/-- Scaling equivalence between `ibObjective` and `ibObjectiveTishby` for $\beta > 0$. -/
theorem ibObjective_eq_mul_ibObjectiveTishby [Fintype X] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {β : ℝ} (hβ : β ≠ 0) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibObjective β pXY e = β * ibObjectiveTishby β⁻¹ pXY e := by
  rw [ibObjective_def, ibObjectiveTishby_def]
  field_simp [hβ]

/-- Expected KL divergence $\mathbb{E}_{x \sim p^*}[D_{\mathrm{KL}}(e(\cdot \mid x) \Vert r)]$
against a variational prior `r : PMF Z` (`arxiv_version.tex:408`). -/
def priorKLExpectation [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (r : PMF Z) : ℝ :=
  ∑ x : X, (ibSourceX pXY x).toReal *
    discreteKLDiv (fun z ↦ (e x z).toReal) (fun z ↦ (r z).toReal)

/-- Definitional unfolding of `priorKLExpectation`. -/
lemma priorKLExpectation_def [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (r : PMF Z) :
    priorKLExpectation pXY e r =
      ∑ x : X, (ibSourceX pXY x).toReal *
        discreteKLDiv (fun z ↦ (e x z).toReal) (fun z ↦ (r z).toReal) := rfl

/-- Expected decoder cross-entropy
$-\sum_{x, y, z} p^*(x, y) e(z \mid x) \log c(y \mid z)$ (`arxiv_version.tex:444`). -/
def decoderCrossEntropy [Fintype X] [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) : ℝ :=
  -∑ x : X, ∑ y : Y, ∑ z : Z, (pXY (x, y)).toReal * (e x z).toReal * Real.log (c z y).toReal

/-- Definitional unfolding of `decoderCrossEntropy`. -/
lemma decoderCrossEntropy_def [Fintype X] [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) :
    decoderCrossEntropy pXY e c =
      -∑ x : X, ∑ y : Y, ∑ z : Z,
        (pXY (x, y)).toReal * (e x z).toReal * Real.log (c z y).toReal := rfl

/-- Expected conditional entropy $H_c(Y \mid Z) = \sum_{x, z} p^*(x) e(z \mid x) H(c(\cdot \mid z))$
of the variational decoder `c` under the marginal latent law `ibMarginalZ pXY e`
(`arxiv_version.tex:436, 475`). -/
def decoderCondEntropy [Fintype X] [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) : ℝ :=
  ∑ x : X, ∑ z : Z, (ibSourceX pXY x).toReal * (e x z).toReal * pmfShannonEntropyReal (c z)

/-- Definitional unfolding of `decoderCondEntropy`. -/
lemma decoderCondEntropy_def [Fintype X] [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) :
    decoderCondEntropy pXY e c =
      ∑ x : X, ∑ z : Z,
        (ibSourceX pXY x).toReal * (e x z).toReal * pmfShannonEntropyReal (c z) := rfl

/-- `decoderCondEntropy` equals the marginal average $\sum_{z} p_e(z) H(c(\cdot \mid z))$. -/
theorem decoderCondEntropy_eq_sum_marginalZ [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) :
    decoderCondEntropy pXY e c =
      ∑ z : Z, (ibMarginalZ pXY e z).toReal * pmfShannonEntropyReal (c z) := by
  rw [decoderCondEntropy_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_mul, ibMarginalZ_def, channelOutputPMF_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top ((ibSourceX pXY).apply_ne_top x)
      ((e x).apply_ne_top z))]
  refine congrArg (· * pmfShannonEntropyReal (c z)) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [ENNReal.toReal_mul]

/-- `decoderCondEntropy` is always nonnegative for discrete target spaces `Y`. -/
theorem decoderCondEntropy_nonneg [Fintype X] [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) :
    0 ≤ decoderCondEntropy pXY e c := by
  rw [decoderCondEntropy_def]
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (pmfShannonEntropyReal_nonneg (c z))

/-- Under the Markov chain $Z \leftrightarrow X \leftrightarrow Y$, `decoderCrossEntropy` equals
the `(Y, Z)`-marginal expectation $-\sum_{y, z} p_{YZ}(y, z) \log c(y \mid z)$. -/
theorem decoderCrossEntropy_eq_sum_marginalYZ [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) :
    decoderCrossEntropy pXY e c =
      -∑ y : Y, ∑ z : Z, (ibMarginalYZ pXY e (y, z)).toReal * Real.log (c z y).toReal := by
  rw [decoderCrossEntropy_def]
  congr 1
  simp_rw [ibMarginalYZ_apply,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (pXY.apply_ne_top (x, _))
      ((e x).apply_ne_top _)),
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul]

private lemma discreteKLDiv_pmf_nonneg {α : Type*} [Fintype α] (p q : PMF α)
    (hsupp : p.support ⊆ q.support) :
    0 ≤ discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) := by
  refine discreteKLDiv_nonneg
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_ ?_
  · rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), ← fin_tsum_eq_sum, p.tsum_coe,
      ENNReal.toReal_one]
  · rw [← ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), ← fin_tsum_eq_sum, q.tsum_coe,
      ENNReal.toReal_one]
  · intro a hqa0
    have hqa : q a = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q a)).1 hqa0).resolve_right (q.apply_ne_top a)
    have hpa : p a = 0 := by
      by_contra hne
      exact (hsupp ((p.mem_support_iff a).2 hne)) hqa
    simp [hpa]

/-- **Rate upper bound (`eq:i_z_x2`, `arxiv_version.tex:408`)**: for any variational prior
`r : PMF Z` covering the support of `ibMarginalZ pXY e`,
$I(Z; X) \le \mathbb{E}_{x \sim p^*}[D_{\mathrm{KL}}(e(\cdot \mid x) \Vert r)]$. -/
theorem ibRate_le_priorKLExpectation [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (e : DiscreteChannel X Z) (r : PMF Z) (hsupp : (ibMarginalZ pXY e).support ⊆ r.support) :
    ibRate pXY e ≤ priorKLExpectation pXY e r := by
  rw [ibRate_def, channelMutualInfoNat_eq_sum_discreteKLDiv, priorKLExpectation_def]
  have hkl : 0 ≤ discreteKLDiv (fun z ↦ (ibMarginalZ pXY e z).toReal) (fun z ↦ (r z).toReal) :=
    discreteKLDiv_pmf_nonneg (ibMarginalZ pXY e) r hsupp
  have hdiff :
      priorKLExpectation pXY e r -
        ∑ x : X, (ibSourceX pXY x).toReal *
          discreteKLDiv (fun z ↦ (e x z).toReal)
            (fun z ↦ (channelOutputPMF (ibSourceX pXY) e z).toReal) =
      discreteKLDiv (fun z ↦ (ibMarginalZ pXY e z).toReal) (fun z ↦ (r z).toReal) := by
    rw [priorKLExpectation_def, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ (x : X) (z : Z),
        (ibSourceX pXY x).toReal *
            ((e x z).toReal * Real.log ((e x z).toReal / (r z).toReal) -
              (e x z).toReal *
                Real.log ((e x z).toReal / (channelOutputPMF (ibSourceX pXY) e z).toReal)) =
          (ibSourceX pXY x).toReal * (e x z).toReal *
            Real.log ((ibMarginalZ pXY e z).toReal / (r z).toReal) := by
      intro x z
      by_cases hx0 : ibSourceX pXY x = 0
      · simp [hx0]
      · by_cases he0 : e x z = 0
        · simp [he0]
        · have hout_ne : ibMarginalZ pXY e z ≠ 0 := by
            rw [ibMarginalZ_def, channelOutputPMF_apply_fintype]
            intro hsum0
            have hterm0 : ibSourceX pXY x * e x z = 0 :=
              Finset.sum_eq_zero_iff.mp hsum0 x (Finset.mem_univ x)
            rcases mul_eq_zero.mp hterm0 with h1 | h2
            · exact hx0 h1
            · exact he0 h2
          have hr_ne : r z ≠ 0 := hsupp (((ibMarginalZ pXY e).mem_support_iff z).2 hout_ne)
          have he_pos : 0 < (e x z).toReal := ENNReal.toReal_pos he0 ((e x).apply_ne_top z)
          have hout_pos : 0 < (ibMarginalZ pXY e z).toReal :=
            ENNReal.toReal_pos hout_ne ((ibMarginalZ pXY e).apply_ne_top z)
          have hr_pos : 0 < (r z).toReal := ENNReal.toReal_pos hr_ne (r.apply_ne_top z)
          rw [← ibMarginalZ_def, Real.log_div he_pos.ne' hr_pos.ne',
            Real.log_div he_pos.ne' hout_pos.ne', Real.log_div hout_pos.ne' hr_pos.ne']
          ring
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ hterm x z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [ibMarginalZ_def, channelOutputPMF_apply_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top ((ibSourceX pXY).apply_ne_top x)
        ((e x).apply_ne_top z))]
    exact Finset.sum_congr rfl fun x _ ↦ (ENNReal.toReal_mul).symm
  rw [priorKLExpectation_def] at hdiff
  linarith

private lemma toReal_ibMarginalYZ_sum_z [Finite X] [Fintype Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (y : Y) :
    ∑ z : Z, (ibMarginalYZ pXY e (y, z)).toReal = (ibTargetY pXY y).toReal := by
  have _ : Fintype X := Fintype.ofFinite X
  simp_rw [ibMarginalYZ_apply,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (pXY.apply_ne_top (x, y))
      ((e x).apply_ne_top _))]
  rw [Finset.sum_comm, ibTargetY_apply,
    ENNReal.toReal_sum (fun x _ ↦ pXY.apply_ne_top (x, y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [ENNReal.toReal_mul, ← Finset.mul_sum]
  have hsum : ∑ z : Z, (e x z).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ ↦ (e x).apply_ne_top z), ← fin_tsum_eq_sum,
      (e x).tsum_coe, ENNReal.toReal_one]
  rw [hsum, mul_one]

private lemma toReal_ibMarginalYZ_sum_y [Finite X] [Fintype Y]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (z : Z) :
    ∑ y : Y, (ibMarginalYZ pXY e (y, z)).toReal = (ibMarginalZ pXY e z).toReal := by
  have _ : Fintype X := Fintype.ofFinite X
  simp_rw [ibMarginalYZ_apply,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (pXY.apply_ne_top (x, _))
      ((e x).apply_ne_top z))]
  rw [Finset.sum_comm, ibMarginalZ_def, channelOutputPMF_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top ((ibSourceX pXY).apply_ne_top x)
      ((e x).apply_ne_top z))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [ENNReal.toReal_mul, ← Finset.sum_mul, ibSourceX_apply,
    ENNReal.toReal_sum (fun y _ ↦ pXY.apply_ne_top (x, y))]

private lemma ibRelevance_eq_sum_discreteKLDiv [Finite X] [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) :
    ibRelevance pXY e =
      ∑ z : Z, (ibMarginalZ pXY e z).toReal *
        discreteKLDiv (fun y ↦ (ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal)
          (fun y ↦ (ibTargetY pXY y).toReal) := by
  rw [ibRelevance_def, ← mutualInfo_swap, toReal_mutualInfo_eq]
  have hfst :
      (Measure.map Prod.swap (ibMarginalYZ pXY e).toMeasure).fst =
        (ibMarginalZ pXY e).toMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap,
      show Prod.fst ∘ Prod.swap = (Prod.snd : Y × Z → Z) from rfl,
      ← map_snd_ibMarginalYZ, PMF.toMeasure_map _ _ measurable_snd]
  have hsnd :
      (Measure.map Prod.swap (ibMarginalYZ pXY e).toMeasure).snd =
        (ibTargetY pXY).toMeasure := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap,
      show Prod.snd ∘ Prod.swap = (Prod.fst : Y × Z → Y) from rfl,
      ← map_fst_ibMarginalYZ, PMF.toMeasure_map _ _ measurable_fst]
  rw [hfst, hsnd, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    show (Prod.swap : Y × Z → Z × Y) = MeasurableEquiv.prodComm from rfl,
    shannonEntropyReal_map_equiv (MeasurableEquiv.prodComm : Y × Z ≃ᵐ Z × Y),
    shannonEntropyReal_toMeasure]
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
  simp_rw [discreteKLDiv_eq_sum]
  have hy_sum :
      (∑ y : Y, Real.negMulLog (ibTargetY pXY y).toReal) =
        ∑ z : Z, ∑ y : Y, -((ibMarginalYZ pXY e (y, z)).toReal *
          Real.log (ibTargetY pXY y).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.negMulLog, neg_mul, ← toReal_ibMarginalYZ_sum_z pXY e y, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
  have hz_sum :
      (∑ z : Z, Real.negMulLog (ibMarginalZ pXY e z).toReal) =
        ∑ z : Z, ∑ y : Y, -((ibMarginalYZ pXY e (y, z)).toReal *
          Real.log (ibMarginalZ pXY e z).toReal) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Real.negMulLog, neg_mul, ← toReal_ibMarginalYZ_sum_y pXY e z, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
  rw [hy_sum, hz_sum, Fintype.sum_prod_type]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.negMulLog]
  by_cases hyz0 : ibMarginalYZ pXY e (y, z) = 0
  · simp [hyz0]
  · have hz_ne : ibMarginalZ pXY e z ≠ 0 := by
      intro h0
      have hsum := toReal_ibMarginalYZ_sum_y pXY e z
      rw [h0, ENNReal.toReal_zero] at hsum
      have hyz_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal :=
        ENNReal.toReal_pos hyz0 ((ibMarginalYZ pXY e).apply_ne_top (y, z))
      have hge : (ibMarginalYZ pXY e (y, z)).toReal ≤
          ∑ y' : Y, (ibMarginalYZ pXY e (y', z)).toReal :=
        Finset.single_le_sum (f := fun y' : Y ↦ (ibMarginalYZ pXY e (y', z)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
      linarith
    have hy_ne : ibTargetY pXY y ≠ 0 := by
      intro h0
      have hsum := toReal_ibMarginalYZ_sum_z pXY e y
      rw [h0, ENNReal.toReal_zero] at hsum
      have hyz_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal :=
        ENNReal.toReal_pos hyz0 ((ibMarginalYZ pXY e).apply_ne_top (y, z))
      have hge : (ibMarginalYZ pXY e (y, z)).toReal ≤
          ∑ z' : Z, (ibMarginalYZ pXY e (y, z')).toReal :=
        Finset.single_le_sum (f := fun z' : Z ↦ (ibMarginalYZ pXY e (y, z')).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ z)
      linarith
    have hyz_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal :=
      ENNReal.toReal_pos hyz0 ((ibMarginalYZ pXY e).apply_ne_top (y, z))
    have hz_pos : 0 < (ibMarginalZ pXY e z).toReal :=
      ENNReal.toReal_pos hz_ne ((ibMarginalZ pXY e).apply_ne_top z)
    have hy_pos : 0 < (ibTargetY pXY y).toReal :=
      ENNReal.toReal_pos hy_ne ((ibTargetY pXY).apply_ne_top y)
    have hdiv_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal :=
      div_pos hyz_pos hz_pos
    rw [Real.log_div hdiv_pos.ne' hy_pos.ne', Real.log_div hyz_pos.ne' hz_pos.ne']
    field_simp [hz_pos.ne']
    ring

/-- **Relevance lower bound (`eq:i_z_y`, `arxiv_version.tex:425`)**: for any variational classifier
`c : DiscreteChannel Z Y` whose support covers `p*(y | z)` wherever $p_e(z) > 0$,
$I(Z; Y) \ge \sum_{y, z} p_{YZ}(y, z) \log c(y \mid z) + H(p_Y)$. -/
theorem ibRelevance_ge_neg_decoderCrossEntropy_add_entropy [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y)
    (hsupp : ∀ (y : Y) (z : Z), ibMarginalYZ pXY e (y, z) ≠ 0 → c z y ≠ 0) :
    -decoderCrossEntropy pXY e c + pmfShannonEntropyReal (ibTargetY pXY) ≤ ibRelevance pXY e := by
  rw [decoderCrossEntropy_eq_sum_marginalYZ, neg_neg, ibRelevance_eq_sum_discreteKLDiv]
  have hkl : 0 ≤ ∑ z : Z, (ibMarginalZ pXY e z).toReal *
      discreteKLDiv (fun y ↦ (ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal)
        (fun y ↦ (c z y).toReal) := by
    refine Finset.sum_nonneg fun z _ ↦ ?_
    by_cases hz0 : ibMarginalZ pXY e z = 0
    · simp [hz0]
    · have hz_pos : 0 < (ibMarginalZ pXY e z).toReal :=
        ENNReal.toReal_pos hz0 ((ibMarginalZ pXY e).apply_ne_top z)
      refine mul_nonneg hz_pos.le (discreteKLDiv_nonneg ?_ ?_ ?_ ?_ ?_)
      · intro y
        exact div_nonneg ENNReal.toReal_nonneg hz_pos.le
      · intro _
        exact ENNReal.toReal_nonneg
      · rw [← Finset.sum_div, toReal_ibMarginalYZ_sum_y, div_self hz_pos.ne']
      · rw [← ENNReal.toReal_sum (fun y _ ↦ (c z).apply_ne_top y), ← fin_tsum_eq_sum,
          (c z).tsum_coe, ENNReal.toReal_one]
      · intro y hcy0
        have hcy : c z y = 0 :=
          ((ENNReal.toReal_eq_zero_iff (c z y)).1 hcy0).resolve_right ((c z).apply_ne_top y)
        have hyz : ibMarginalYZ pXY e (y, z) = 0 := by
          by_contra hne
          exact hsupp y z hne hcy
        simp [hyz]
  have hid :
      ∑ z : Z, (ibMarginalZ pXY e z).toReal *
          discreteKLDiv (fun y ↦ (ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal)
            (fun y ↦ (ibTargetY pXY y).toReal) -
        (∑ y : Y, ∑ z : Z, (ibMarginalYZ pXY e (y, z)).toReal * Real.log (c z y).toReal +
          pmfShannonEntropyReal (ibTargetY pXY)) =
      ∑ z : Z, (ibMarginalZ pXY e z).toReal *
        discreteKLDiv (fun y ↦ (ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal)
          (fun y ↦ (c z y).toReal) := by
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    rw [pmfShannonEntropyReal_def, Finset.sum_comm]
    have hy_sum :
        (∑ y : Y, Real.negMulLog (ibTargetY pXY y).toReal) =
          ∑ y : Y, ∑ z : Z, -((ibMarginalYZ pXY e (y, z)).toReal *
            Real.log (ibTargetY pXY y).toReal) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Real.negMulLog, neg_mul, ← toReal_ibMarginalYZ_sum_z pXY e y, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
    rw [hy_sum]
    rw [show
        (∑ y : Y, ∑ z : Z, (ibMarginalZ pXY e z).toReal *
          (((ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal) *
            Real.log ((ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal /
              (ibTargetY pXY y).toReal))) -
        ((∑ y : Y, ∑ z : Z, (ibMarginalYZ pXY e (y, z)).toReal * Real.log (c z y).toReal) +
          ∑ y : Y, ∑ z : Z, -((ibMarginalYZ pXY e (y, z)).toReal *
            Real.log (ibTargetY pXY y).toReal)) =
        ∑ y : Y, ∑ z : Z,
          ((ibMarginalZ pXY e z).toReal *
              (((ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal) *
                Real.log ((ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal /
                  (ibTargetY pXY y).toReal)) -
            ((ibMarginalYZ pXY e (y, z)).toReal * Real.log (c z y).toReal +
              -((ibMarginalYZ pXY e (y, z)).toReal * Real.log (ibTargetY pXY y).toReal))) by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyz0 : ibMarginalYZ pXY e (y, z) = 0
    · simp [hyz0]
    · have hz_ne : ibMarginalZ pXY e z ≠ 0 := by
        intro h0
        have hsum := toReal_ibMarginalYZ_sum_y pXY e z
        rw [h0, ENNReal.toReal_zero] at hsum
        have hyz_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal :=
          ENNReal.toReal_pos hyz0 ((ibMarginalYZ pXY e).apply_ne_top (y, z))
        have hge : (ibMarginalYZ pXY e (y, z)).toReal ≤
            ∑ y' : Y, (ibMarginalYZ pXY e (y', z)).toReal :=
          Finset.single_le_sum (f := fun y' : Y ↦ (ibMarginalYZ pXY e (y', z)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
        linarith
      have hy_ne : ibTargetY pXY y ≠ 0 := by
        intro h0
        have hsum := toReal_ibMarginalYZ_sum_z pXY e y
        rw [h0, ENNReal.toReal_zero] at hsum
        have hyz_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal :=
          ENNReal.toReal_pos hyz0 ((ibMarginalYZ pXY e).apply_ne_top (y, z))
        have hge : (ibMarginalYZ pXY e (y, z)).toReal ≤
            ∑ z' : Z, (ibMarginalYZ pXY e (y, z')).toReal :=
          Finset.single_le_sum (f := fun z' : Z ↦ (ibMarginalYZ pXY e (y, z')).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ z)
        linarith
      have hc_ne : c z y ≠ 0 := hsupp y z hyz0
      have hyz_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal :=
        ENNReal.toReal_pos hyz0 ((ibMarginalYZ pXY e).apply_ne_top (y, z))
      have hz_pos : 0 < (ibMarginalZ pXY e z).toReal :=
        ENNReal.toReal_pos hz_ne ((ibMarginalZ pXY e).apply_ne_top z)
      have hy_pos : 0 < (ibTargetY pXY y).toReal :=
        ENNReal.toReal_pos hy_ne ((ibTargetY pXY).apply_ne_top y)
      have hc_pos : 0 < (c z y).toReal := ENNReal.toReal_pos hc_ne ((c z).apply_ne_top y)
      have hdiv_pos : 0 < (ibMarginalYZ pXY e (y, z)).toReal / (ibMarginalZ pXY e z).toReal :=
        div_pos hyz_pos hz_pos
      rw [Real.log_div hdiv_pos.ne' hy_pos.ne', Real.log_div hdiv_pos.ne' hc_pos.ne']
      field_simp [hz_pos.ne']
      ring
  linarith

/-- **Truncated-entropy relevance lower bound (`eq:i_z_y2`, `arxiv_version.tex:436`)**: replacing
$H(p_Y)$ by $\min\{H(p_Y), H_c(Y \mid Z)\}$ preserves the lower bound on $I(Z; Y)$. -/
theorem ibRelevance_ge_truncated [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y)
    (hsupp : ∀ (y : Y) (z : Z), ibMarginalYZ pXY e (y, z) ≠ 0 → c z y ≠ 0) :
    -decoderCrossEntropy pXY e c +
        min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c) ≤
      ibRelevance pXY e := by
  have h1 := ibRelevance_ge_neg_decoderCrossEntropy_add_entropy pXY e c hsupp
  have hmin : min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c) ≤
      pmfShannonEntropyReal (ibTargetY pXY) := min_le_left _ _
  linarith

/-- **Markov-expanded relevance lower bound (`eq:i_z_y3`, `arxiv_version.tex:444`)**:
$I(Z; Y) \ge \sum_{x, y, z} p^*(x, y) e(z \mid x) \log c(y \mid z) +
\min\{H(p_Y), H_c(Y \mid Z)\}$. -/
theorem ibRelevance_ge_markov_truncated [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y)
    (hsupp : ∀ (x : X) (y : Y) (z : Z), pXY (x, y) ≠ 0 → e x z ≠ 0 → c z y ≠ 0) :
    (∑ x : X, ∑ y : Y, ∑ z : Z, (pXY (x, y)).toReal * (e x z).toReal * Real.log (c z y).toReal) +
        min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c) ≤
      ibRelevance pXY e := by
  have hsupp' : ∀ (y : Y) (z : Z), ibMarginalYZ pXY e (y, z) ≠ 0 → c z y ≠ 0 := by
    intro y z hyz
    rw [ibMarginalYZ_apply] at hyz
    intro hc
    apply hyz
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxy : pXY (x, y) = 0
    · simp [hxy]
    · by_cases he : e x z = 0
      · simp [he]
      · exact absurd (hsupp x y z hxy he) (not_not.mpr hc)
  have htr := ibRelevance_ge_truncated pXY e c hsupp'
  rwa [decoderCrossEntropy_def, neg_neg] at htr

/-- **Information Bottleneck upper bound (`eq:l_ub`, `arxiv_version.tex:452-460`)**: for all
$\beta \ge 0$, combining the rate upper bound (`eq:i_z_x2`) and Markov-expanded relevance lower
bound (`eq:i_z_y3`) yields $L_{\mathrm{IB}}(\beta) \le \beta \mathbb{E}_X[D_{\mathrm{KL}}(e(\cdot
\mid X) \Vert r)] - \mathbb{E}[\log c(Y \mid Z)] - \min\{H(p_Y), H_c(Y \mid Z)\}$. -/
theorem ibObjective_le_upperBound [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {β : ℝ} (hβ : 0 ≤ β)
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z)
    (hsuppR : (ibMarginalZ pXY e).support ⊆ r.support)
    (hsuppC : ∀ (x : X) (y : Y) (z : Z), pXY (x, y) ≠ 0 → e x z ≠ 0 → c z y ≠ 0) :
    ibObjective β pXY e ≤
      β * priorKLExpectation pXY e r + decoderCrossEntropy pXY e c -
        min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c) := by
  have hrate := ibRate_le_priorKLExpectation pXY e r hsuppR
  have hrel := ibRelevance_ge_markov_truncated pXY e c hsuppC
  rw [ibObjective_def, decoderCrossEntropy_def]
  nlinarith

end ObjectivesAndBounds

end Papers.arxiv_2402_07639

end
