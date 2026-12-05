module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.Defs
public import Papers.arxiv_2404_09409.HermiteSemigroup
public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import PaperLib.Analysis.Asymptotics.RegularVariation

import PaperLib.Probability.GenericChaining.DualSudakov
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Heavy-Tail Scaling, Coupled Free Energy, and Convexity for Lévy Spin Glasses

This module develops the heavy-tail moment and Karamata–Potter scaling estimates, the coupled
two-replica Lévy spin-glass free energy, its convexity in the overlap-coupling parameter $\lambda$,
and the symmetric Ornstein–Uhlenbeck monotonicity and Hölder log-convexity estimates
(`\label{add:lem1}`) used in the proof of disorder chaos for the Lévy spin glass
(`\label{chaosLevy}`) in Chen, Kim, and Sen (`arXiv:2404.09409`).

## Main declarations

- **Heavy-tail law and Karamata–Potter scaling**: `HasHeavyTailLaw`, `hasHeavyTailLaw_def`,
  `hasHeavyTailLaw_iff`, `integrable_abs_rpow_of_hasHeavyTailLaw`,
  `integrable_abs_rpow_comp_of_hasLaw_heavyTail`, `memLp_of_hasLaw_heavyTail`,
  `levyScaleReal`, `levyScaleReal_def`, `levyScale`, `levyScale_def`, `invTailProb`,
  `levyScaleReal_eq_generalizedInverse`, `isRegularlyVarying_levyScaleReal`,
  `exists_slowlyVarying_levyScale`, `exists_potter_lower_bound_levyScale`,
  `exists_div_levyScale_sq_le`.
- **Lévy Hamiltonian, coupled free energy, and overlap**: `levyHamiltonian`,
  `levyHamiltonian_def`, `levyHamiltonian_zero_scale`, `measurable_levyHamiltonian`,
  `levyCoupledWeight`, `levyCoupledWeight_def`, `levyCoupledWeight_pos`,
  `levyCoupledPartition`, `levyCoupledPartition_def`, `levyCoupledPartition_pos`,
  `levyCoupledFreeEnergy`, `levyCoupledFreeEnergy_def`,
  `levyInfCoupledFreeEnergy`, `levyInfCoupledFreeEnergy_def`,
  `levyContPerturbedOverlapSq`, `levyContPerturbedOverlapSq_def`,
  `levyContPerturbedOverlapSq_nonneg`, `levyContPerturbedOverlapSq_le_one`,
  `levyContPerturbedOverlapSq_eq_contPerturb`, `levyCoupledFreeEnergy_zero_eq_inf`,
  `levyCoupledFreeEnergy_diff_zero_le`, `integrable_log_levyCoupledPartition_of_mp`,
  `abs_levyCoupledFreeEnergy_sub_le`, `abs_levyInfCoupledFreeEnergy_sub_le`,
  `levyCoupledGibbsExpect`, `levyCoupledGibbsExpect_def`, `abs_levyCoupledGibbsExpect_le_one`,
  `hasDerivAt_levyCoupledWeight_comp`, `hasDerivAt_log_levyCoupledPartition_comp`,
  `hasDerivAt_levyCoupledGibbsExpect_comp`.
- **Symmetric Ornstein–Uhlenbeck covariance estimates**:
  `sum_integral_symmPerturb_mono_fintype`, `sum_integral_symmPerturb_le_rpow_fintype`,
  `levyContPerturbedOverlapSq_mono`, `levyContPerturbedOverlapSq_le_rpow`.

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08):
- Section 1.3 (`\label{sec: levy model}`, `\label{eq: integrability of heavy tails}`,
  `\label{potter}`, `\label{eq: a_N}`): `HasHeavyTailLaw`,
  `integrable_abs_rpow_of_hasHeavyTailLaw`, `memLp_of_hasLaw_heavyTail`, `levyScaleReal`,
  `levyScale`, `exists_slowlyVarying_levyScale`, `exists_potter_lower_bound_levyScale`.
- Section 5 (`\label{sec: proof of levy model}`, `\label{add:lem1}`, `\label{eq: truncated F}`):
  `sum_integral_symmPerturb_mono_fintype`, `sum_integral_symmPerturb_le_rpow_fintype`,
  `levyHamiltonian`, `levyCoupledFreeEnergy`, `levyInfCoupledFreeEnergy`,
  `levyContPerturbedOverlapSq`, `levyCoupledFreeEnergy_zero_eq_inf`,
  `levyCoupledFreeEnergy_diff_zero_le`, `abs_levyCoupledFreeEnergy_sub_le`,
  `abs_levyInfCoupledFreeEnergy_sub_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_09409

open Asymptotics Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Heavy-Tail Disorder Laws and Karamata–Potter Scaling -/

section HeavyTailScaling

/-- Symmetric heavy-tailed probability law `μX` on `ℝ` with tail exponent `α` and slowly varying
numerator `L : ℝ → ℝ`, satisfying `μX.real {z | x < |z|} = L x / x ^ α` for all `x > 0`. -/
def HasHeavyTailLaw (μX : Measure ℝ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure μX ∧ μX.map Neg.neg = μX ∧ IsSlowlyVarying L ∧
    (∀ x > 0, 0 < L x) ∧ ∀ x > 0, μX.real {z : ℝ | x < |z|} = L x / x ^ α

/-- Definitional unfolding of `HasHeavyTailLaw`. -/
lemma hasHeavyTailLaw_def (μX : Measure ℝ) (α : ℝ) (L : ℝ → ℝ) :
    HasHeavyTailLaw μX α L = (IsProbabilityMeasure μX ∧ μX.map Neg.neg = μX ∧
      IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
      ∀ x > 0, μX.real {z : ℝ | x < |z|} = L x / x ^ α) := rfl

/-- Characterization of `HasHeavyTailLaw`. -/
@[simp, grind =]
theorem hasHeavyTailLaw_iff {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ} :
    HasHeavyTailLaw μX α L ↔
      IsProbabilityMeasure μX ∧ μX.map Neg.neg = μX ∧ IsSlowlyVarying L ∧
      (∀ x > 0, 0 < L x) ∧ ∀ x > 0, μX.real {z : ℝ | x < |z|} = L x / x ^ α := Iff.rfl

private def tailNumerator (μX : Measure ℝ) (α x : ℝ) : ℝ :=
  if 0 < x then μX.real {z : ℝ | x < |z|} * x ^ α else 1

private lemma tailNumerator_eq_of_pos {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) {x : ℝ} (hx : 0 < x) :
    tailNumerator μX α x = L x := by
  simp only [tailNumerator, hx, ↓reduceIte, hTail.2.2.2.2 x hx]
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx α).ne'

private lemma antitone_tailProb (μX : Measure ℝ) [IsFiniteMeasure μX] :
    Antitone (fun x : ℝ ↦ μX.real {z : ℝ | x < |z|}) := fun _ _ hxy ↦
  measureReal_mono (fun _ hz ↦ lt_of_le_of_lt hxy hz)

private lemma measurable_tailNumerator (μX : Measure ℝ) [IsFiniteMeasure μX] (α : ℝ) :
    Measurable (tailNumerator μX α) :=
  Measurable.ite measurableSet_Ioi
    ((antitone_tailProb μX).measurable.mul (measurable_id.pow_const α)) measurable_const

private lemma isSlowlyVarying_tailNumerator {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) : IsSlowlyVarying (tailNumerator μX α) :=
  hTail.2.2.1.congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
    (tailNumerator_eq_of_pos hTail hx).symm)

/-- Absolute `p`-th moment integrability (`0 < p < α`) for a heavy-tailed law of index `α`
(`output.tex`, eq. `\label{eq: integrability of heavy tails}`). -/
theorem integrable_abs_rpow_of_hasHeavyTailLaw {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) {p : ℝ} (hp0 : 0 < p) (hpα : p < α) :
    Integrable (fun z : ℝ ↦ |z| ^ p) μX := by
  have := hTail.1
  have habs_meas : Measurable (fun z : ℝ ↦ |z|) := continuous_abs.measurable
  refine ⟨(habs_meas.pow_const p).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun z : ℝ ↦ ‖|z| ^ p‖ₑ) = fun z ↦ ENNReal.ofReal (|z| ^ p) by
    ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) p)],
    lintegral_rpow_eq_lintegral_meas_lt_mul (μ := μX) (f := fun z : ℝ ↦ |z|)
      (Eventually.of_forall fun z ↦ abs_nonneg z) habs_meas.aemeasurable hp0]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  let L0 := tailNumerator μX α
  let δ := (α - p) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hpα)
  obtain ⟨T, hT_pos, hpos_T, hpot⟩ :=
    (isSlowlyVarying_tailNumerator hTail).exists_potter_bound
      (measurable_tailNumerator μX α) one_lt_two hδ
  rw [(Ioc_union_Ioi_eq_Ioi hT_pos.le).symm,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioc 0 T) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).1
    have hfin1 := hint1.2; rw [HasFiniteIntegral] at hfin1
    exact lt_of_le_of_lt
      (setLIntegral_mono' measurableSet_Ioc fun t _ ↦ mul_le_of_le_one_left' prob_le_one)
      (lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)])) hfin1)
  · let C := 2 * L0 T * T ^ (-δ)
    have hbound2 : ∀ t ∈ Ioi T, μX {z : ℝ | t < |z|} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (C * t ^ (-δ - 1)) := fun t ht ↦ by
      have ht_pos : 0 < t := hT_pos.trans ht
      have hpot_t := hpot T le_rfl t ht.le
      rw [max_rpow_eq_of_one_le ((one_le_div hT_pos).mpr ht.le) hδ,
        Real.div_rpow ht_pos.le hT_pos.le, div_le_iff₀ (hpos_T T le_rfl)] at hpot_t
      have hL0_le : L0 t ≤ C * t ^ δ := hpot_t.trans_eq (by
        dsimp only [C]; rw [Real.rpow_neg hT_pos.le]; ring)
      have hmeas_eq : μX {z : ℝ | t < |z|} = ENNReal.ofReal (L0 t / t ^ α) := by
        rw [← show μX.real {z : ℝ | t < |z|} = L0 t / t ^ α by
          dsimp only [L0]; rw [tailNumerator_eq_of_pos hTail ht_pos, hTail.2.2.2.2 t ht_pos],
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μX _)]
      rw [hmeas_eq, ← ENNReal.ofReal_mul
        (div_nonneg (hpos_T t ht.le).le (Real.rpow_nonneg ht_pos.le α))]
      exact ENNReal.ofReal_le_ofReal ((by gcongr : L0 t / t ^ α * t ^ (p - 1) ≤
        C * t ^ δ / t ^ α * t ^ (p - 1)).trans_eq (by
          rw [show C * t ^ δ / t ^ α * t ^ (p - 1) = C * (t ^ (δ + (p - 1)) * t ^ (-α)) by
            rw [Real.rpow_add ht_pos, Real.rpow_neg ht_pos.le]; ring, ← Real.rpow_add ht_pos]
          congr 2; dsimp only [δ]; ring))
    have hint2 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-δ - 1)) (Ioi T) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -δ - 1 < -1) hT_pos).const_mul C
    have hfin2 := hint2.2; rw [HasFiniteIntegral] at hfin2
    have hC_pos : 0 < C :=
      mul_pos (mul_pos two_pos (hpos_T T le_rfl)) (Real.rpow_pos_of_pos hT_pos _)
    exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hbound2) (lt_of_le_of_lt
      (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (hT_pos.trans ht).le _))])) hfin2)

/-- If `ρ` pushes `gaussianReal 0 1` forward to a heavy-tailed law `μX` of index `α`, then
`z ↦ |ρ z| ^ p` is integrable under `gaussianReal 0 1` for every `0 < p < α`. -/
theorem integrable_abs_rpow_comp_of_hasLaw_heavyTail {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) {ρ : ℝ → ℝ}
    (hρ_law : HasLaw ρ μX (gaussianReal 0 1)) {p : ℝ} (hp0 : 0 < p) (hpα : p < α) :
    Integrable (fun z : ℝ ↦ |ρ z| ^ p) (gaussianReal 0 1) := by
  have hint := integrable_abs_rpow_of_hasHeavyTailLaw hTail hp0 hpα
  rw [← hρ_law.map_eq] at hint
  exact (integrable_map_measure
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable hρ_law.aemeasurable).mp hint

/-- If `ρ` is monotone and pushes `gaussianReal 0 1` forward to a heavy-tailed law `μX` of index
`α`, then `ρ ∈ L^p(gaussianReal 0 1)` for every `1 ≤ p < α`. -/
theorem memLp_of_hasLaw_heavyTail {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) {ρ : ℝ → ℝ} (hρ_mono : Monotone ρ)
    (hρ_law : HasLaw ρ μX (gaussianReal 0 1)) {p : ℝ} (hp1 : 1 ≤ p) (hpα : p < α) :
    MemLp ρ (ENNReal.ofReal p) (gaussianReal 0 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [← integrable_norm_rpow_iff hρ_mono.measurable.aestronglyMeasurable
    (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  simpa only [Real.norm_eq_abs] using
    integrable_abs_rpow_comp_of_hasLaw_heavyTail hTail hρ_law hp0 hpα

/-- Continuous-parameter heavy-tail scaling `inf {x > 0 : μX.real {z | x < |z|} ≤ y⁻¹}`. -/
def levyScaleReal (μX : Measure ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ μX.real {z : ℝ | x < |z|} ≤ y⁻¹}

/-- Definitional unfolding of `levyScaleReal`. -/
lemma levyScaleReal_def (μX : Measure ℝ) (y : ℝ) :
    levyScaleReal μX y = sInf {x : ℝ | 0 < x ∧ μX.real {z : ℝ | x < |z|} ≤ y⁻¹} := rfl

/-- Normalization sequence `a_N = inf {x > 0 : P(|X| > x) ≤ 1 / N}` for the Lévy spin glass
(`output.tex`, Section 1.3). -/
def levyScale (μX : Measure ℝ) (N : ℕ) : ℝ := levyScaleReal μX N

/-- Definitional unfolding of `levyScale`. -/
lemma levyScale_def (μX : Measure ℝ) (N : ℕ) : levyScale μX N = levyScaleReal μX N := rfl

/-- Reciprocal tail survival function `(μX.real {z | x < |z|})⁻¹`. -/
def invTailProb (μX : Measure ℝ) (x : ℝ) : ℝ := (μX.real {z : ℝ | x < |z|})⁻¹

private lemma measurable_invTailProb (μX : Measure ℝ) [IsFiniteMeasure μX] :
    Measurable (invTailProb μX) := (antitone_tailProb μX).measurable.inv

private lemma monotoneOn_invTailProb {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) : MonotoneOn (invTailProb μX) (Ioi 0) := by
  have := hTail.1
  intro x _ y hy hxy
  exact inv_anti₀ (by rw [hTail.2.2.2.2 y hy]
                      exact div_pos (hTail.2.2.2.1 y hy) (Real.rpow_pos_of_pos hy α))
    (antitone_tailProb μX hxy)

private lemma isRegularlyVarying_invTailProb {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) : IsRegularlyVarying (invTailProb μX) α := by
  have hr : IsRegularlyVarying (fun x : ℝ ↦ x ^ α / L x) α := by
    simpa [sub_zero] using (isRegularlyVarying_rpow α).div hTail.2.2.1.isRegularlyVarying
  exact hr.congr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
    dsimp only [invTailProb]; rw [hTail.2.2.2.2 x hx, inv_div])

/-- For `y > 0` and a heavy-tailed law `μX`, `levyScaleReal μX y` equals the left-continuous
generalized inverse `generalizedInverse (invTailProb μX) y`. -/
theorem levyScaleReal_eq_generalizedInverse {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) {y : ℝ} (hy : 0 < y) :
    levyScaleReal μX y = generalizedInverse (invTailProb μX) y := by
  rw [levyScaleReal_def, generalizedInverse_def]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hx
  have hpos : 0 < μX.real {z : ℝ | x < |z|} := by
    rw [hTail.2.2.2.2 x hx]; exact div_pos (hTail.2.2.2.1 x hx) (Real.rpow_pos_of_pos hx α)
  exact ⟨fun h ↦ (le_inv_comm₀ hpos hy).mp h, fun h ↦ (le_inv_comm₀ hy hpos).mp h⟩

/-- `levyScaleReal μX` is regularly varying of index `1 / α` at `+∞` when `0 < α`. -/
theorem isRegularlyVarying_levyScaleReal {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) (hα : 0 < α) :
    IsRegularlyVarying (levyScaleReal μX) (1 / α) := by
  have := hTail.1
  exact ((isRegularlyVarying_invTailProb hTail).isRegularlyVarying_of_comp_isEquivalent_id
    (measurable_invTailProb μX) hα
    ((isRegularlyVarying_invTailProb hTail).isAsymptoticInverseAtTop_generalizedInverse
      hα (monotoneOn_invTailProb hTail))).congr
    ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
      (levyScaleReal_eq_generalizedInverse hTail hy).symm)

/-- Representation `a_N = N ^ (1 / α) * ℓ N` with `ℓ` slowly varying at `+∞`
(`output.tex`, eq. `\label{eq: a_N}`). -/
theorem exists_slowlyVarying_levyScale {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) (hα : 0 < α) :
    ∃ ℓ : ℝ → ℝ, IsSlowlyVarying ℓ ∧
      ∀ N : ℕ, 1 ≤ N → levyScale μX N = (N : ℝ) ^ (1 / α) * ℓ N :=
  ⟨fun y ↦ y ^ (-(1 / α)) * levyScaleReal μX y,
    isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (isRegularlyVarying_levyScaleReal hTail hα), fun N hN ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [levyScale_def, ← mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero,
      one_mul]⟩

/-- Potter lower bound for `levyScale μX N`: for every `δ > 0`, eventually
`C * N ^ (1 / α - δ) ≤ levyScale μX N`. -/
theorem exists_potter_lower_bound_levyScale {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) (hα : 0 < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ (1 / α - δ) ≤ levyScale μX N := by
  have := hTail.1
  let ℓ₀ : ℝ → ℝ := fun y ↦ if 0 < y then y ^ (-(1 / α)) * levyScaleReal μX y else 1
  have hℓ₀_sv : IsSlowlyVarying ℓ₀ :=
    (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (isRegularlyVarying_levyScaleReal hTail hα)).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by simp [ℓ₀, hy])
  have hmono_scale : Monotone (levyScaleReal μX) := fun y₁ y₂ hy ↦ by
    rcases le_or_gt y₁ 0 with hy₁ | hy₁
    · rw [levyScaleReal_def, show {x : ℝ | 0 < x ∧ μX.real {z : ℝ | x < |z|} ≤ y₁⁻¹} = ∅ by
        ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro hx; exact (inv_nonpos.mpr hy₁).trans_lt (by
          rw [hTail.2.2.2.2 x hx]; exact div_pos (hTail.2.2.2.1 x hx) (Real.rpow_pos_of_pos hx α)),
        Real.sInf_empty]
      exact Real.sInf_nonneg fun _ hx ↦ hx.1.le
    · have hy₂ : 0 < y₂ := hy₁.trans_le hy
      rw [levyScaleReal_eq_generalizedInverse hTail hy₁,
        levyScaleReal_eq_generalizedInverse hTail hy₂, generalizedInverse_def,
        generalizedInverse_def]
      obtain ⟨T₁, hT₁_pos, hpos_T₁, hpot⟩ :=
        (isSlowlyVarying_tailNumerator hTail).exists_potter_bound
          (measurable_tailNumerator μX α) one_lt_two (half_pos hα)
      have hC₁ : 0 < 2 * tailNumerator μX α T₁ * T₁ ^ (-(α / 2)) :=
        mul_pos (mul_pos two_pos (hpos_T₁ T₁ le_rfl)) (Real.rpow_pos_of_pos hT₁_pos _)
      obtain ⟨x, hxT, hx_gt⟩ := ((eventually_ge_atTop T₁).and
        (((tendsto_rpow_atTop (half_pos hα)).const_mul_atTop
          (div_pos one_pos hC₁)).eventually_gt_atTop y₂)).exists
      have hx_pos : 0 < x := hT₁_pos.trans_le hxT
      have hpot_x := hpot T₁ le_rfl x hxT
      rw [max_rpow_eq_of_one_le ((one_le_div hT₁_pos).mpr hxT) (half_pos hα),
        Real.div_rpow hx_pos.le hT₁_pos.le, div_le_iff₀ (hpos_T₁ T₁ le_rfl)] at hpot_x
      have hL0_le : tailNumerator μX α x ≤
          (2 * tailNumerator μX α T₁ * T₁ ^ (-(α / 2))) * x ^ (α / 2) :=
        hpot_x.trans_eq (by rw [Real.rpow_neg hT₁_pos.le]; ring)
      have htail_pos : 0 < μX.real {z : ℝ | x < |z|} := by
        rw [hTail.2.2.2.2 x hx_pos]
        exact div_pos (hTail.2.2.2.1 x hx_pos) (Real.rpow_pos_of_pos hx_pos α)
      refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ ⟨x, hx_pos, hx_gt.le.trans ?_⟩
        fun z hz ↦ ⟨hz.1, hy.trans hz.2⟩
      dsimp only [invTailProb]
      rw [le_inv_comm₀ (mul_pos (div_pos one_pos hC₁) (Real.rpow_pos_of_pos hx_pos _)) htail_pos,
        hTail.2.2.2.2 x hx_pos, ← tailNumerator_eq_of_pos hTail hx_pos,
        div_le_iff₀ (Real.rpow_pos_of_pos hx_pos α)]
      refine hL0_le.trans_eq ?_
      rw [show x ^ α = x ^ (α / 2) * x ^ (α / 2) by rw [← Real.rpow_add hx_pos, add_halves],
        mul_inv, inv_div, div_one]
      field_simp [(Real.rpow_pos_of_pos hx_pos (α / 2)).ne']
  obtain ⟨T, hT_pos, hpos_T, hpot⟩ := hℓ₀_sv.exists_potter_bound
    (Measurable.ite measurableSet_Ioi ((measurable_id.pow_const _).mul hmono_scale.measurable)
      measurable_const) one_lt_two hδ
  let C : ℝ := (ℓ₀ T * T ^ δ) / 2
  have hC_pos : 0 < C :=
    div_pos (mul_pos (hpos_T T le_rfl) (Real.rpow_pos_of_pos hT_pos δ)) two_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max T 1)
  refine ⟨C, hC_pos, N₁, fun N hN ↦ ?_⟩
  have hN_ge : max T 1 ≤ (N : ℝ) := hN₁.trans (Nat.cast_le.mpr hN)
  have hN_geT : T ≤ (N : ℝ) := (le_max_left T 1).trans hN_ge
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans_le ((le_max_right T 1).trans hN_ge)
  have hpot_N := hpot (N : ℝ) hN_geT T le_rfl
  have hTN_pos : 0 < T / (N : ℝ) := div_pos hT_pos hN_pos
  rw [max_rpow_eq_of_le_one hTN_pos ((div_le_one hN_pos).mpr hN_geT) hδ,
    Real.rpow_neg hTN_pos.le, ← Real.inv_rpow hTN_pos.le, inv_div,
    Real.div_rpow hN_pos.le hT_pos.le, div_le_iff₀ (hpos_T (N : ℝ) hN_geT)] at hpot_N
  have hℓ_low : C * (N : ℝ) ^ (-δ) ≤ ℓ₀ (N : ℝ) := by
    dsimp only [C]; rw [div_mul_eq_mul_div, div_le_iff₀ two_pos]
    have hTδ_pos : 0 < T ^ δ := Real.rpow_pos_of_pos hT_pos δ
    have hstep : ℓ₀ T * T ^ δ ≤ ℓ₀ (N : ℝ) * (2 * (N : ℝ) ^ δ) :=
      (mul_le_mul_of_nonneg_right hpot_N hTδ_pos.le).trans_eq (by field_simp [hTδ_pos.ne'])
    exact (mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hN_pos.le _)).trans_eq (by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, mul_one])
  calc C * (N : ℝ) ^ (1 / α - δ)
      = (N : ℝ) ^ (1 / α) * (C * (N : ℝ) ^ (-δ)) := by
          rw [sub_eq_add_neg, Real.rpow_add hN_pos]; ring
    _ ≤ (N : ℝ) ^ (1 / α) * ℓ₀ (N : ℝ) :=
          mul_le_mul_of_nonneg_left hℓ_low (Real.rpow_nonneg hN_pos.le _)
    _ = levyScale μX N := by
          simp only [ℓ₀, hN_pos, ↓reduceIte, levyScale]
          rw [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Global upper bound `N / a_N ^ 2 ≤ C * N ^ (1 - 2 / α + 2 * δ)` valid for ALL `N ≥ 1`
(including small `N` where `a_N = 0`, where the left-hand side vanishes by division by zero). -/
theorem exists_div_levyScale_sq_le {μX : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) (hα : 1 ≤ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) / (levyScale μX N) ^ 2 ≤ C * (N : ℝ) ^ (1 - 2 / α + 2 * δ) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  obtain ⟨C₀, hC₀_pos, N₀, hN₀⟩ := exists_potter_lower_bound_levyScale hTail hα_pos hδ
  let B₀ : ℝ := ∑ k ∈ Finset.Ico 1 N₀, (k : ℝ) / (levyScale μX k) ^ 2
  let C : ℝ := max (C₀⁻¹ ^ 2) ((1 + B₀) * (N₀ : ℝ))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hN_big : N₀ ≤ N
  · have ha_low := hN₀ N hN_big
    calc (N : ℝ) / (levyScale μX N) ^ 2
        ≤ (N : ℝ) / (C₀ * (N : ℝ) ^ (1 / α - δ)) ^ 2 :=
          div_le_div_of_nonneg_left hN_pos.le (by positivity)
            (pow_le_pow_left₀ (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hN_pos.le _)) ha_low 2)
      _ = C₀⁻¹ ^ 2 * (N : ℝ) ^ (1 - 2 / α + 2 * δ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / α - δ)) 2, ← Real.rpow_mul hN_pos.le,
            div_mul_eq_div_div, div_eq_mul_inv (N : ℝ) (C₀ ^ 2), ← inv_pow, div_eq_mul_inv,
            ← Real.rpow_neg hN_pos.le]
          have hN_split : (N : ℝ) * (N : ℝ) ^ (-((1 / α - δ) * (2 : ℕ))) =
              (N : ℝ) ^ (1 - 2 / α + 2 * δ) := by
            nth_rw 1 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
          rw [mul_right_comm, hN_split, mul_comm]
      _ ≤ C * (N : ℝ) ^ (1 - 2 / α + 2 * δ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)
  · push Not at hN_big
    have hterm_le : (N : ℝ) / (levyScale μX N) ^ 2 ≤ B₀ :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) / (levyScale μX k) ^ 2)
        (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_Ico.mpr ⟨hN, hN_big⟩)
    have hpow_ge : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 / α + 2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
        (by have : 2 / α ≤ 2 := (div_le_iff₀ hα_pos).mpr (by linarith); linarith)
    have hone_le : (1 : ℝ) ≤ (N₀ : ℝ) * (N : ℝ) ^ (1 - 2 / α + 2 * δ) :=
      (show (1 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-1 : ℝ) by
        rw [Real.rpow_neg hN_pos.le, Real.rpow_one, mul_inv_cancel₀ hN_pos.ne']).trans_le
        (mul_le_mul (Nat.cast_le.mpr hN_big.le) hpow_ge
          (Real.rpow_nonneg hN_pos.le _) (Nat.cast_nonneg _))
    have hB₀_nn : 0 ≤ B₀ :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    calc (N : ℝ) / (levyScale μX N) ^ 2
        ≤ (1 + B₀) * 1 := by linarith
      _ ≤ (1 + B₀) * ((N₀ : ℝ) * (N : ℝ) ^ (1 - 2 / α + 2 * δ)) :=
          mul_le_mul_of_nonneg_left hone_le (by linarith)
      _ ≤ C * (N : ℝ) ^ (1 - 2 / α + 2 * δ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)

end HeavyTailScaling

/-! ### 2. Coupled Lévy Free Energy, Convexity in λ, and Overlap Bounds -/

section CoupledFreeEnergyAndOverlap

/-- Lévy spin-glass Hamiltonian
$H_N(\sigma) = a^{-1} \sum_{i,j=1}^N \rho(J_{ij})\,\sigma_i \sigma_j$ on `Fin N → Bool`
(`output.tex`, Section 1.3). -/
def levyHamiltonian (N : ℕ) (a : ℝ) (ρ : ℝ → ℝ) (J : (Fin N × Fin N) → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  a⁻¹ * ∑ p : Fin N × Fin N, ρ (J p) * isingSpin (σ p.1) * isingSpin (σ p.2)

/-- Definitional unfolding of `levyHamiltonian`. -/
lemma levyHamiltonian_def (N : ℕ) (a : ℝ) (ρ : ℝ → ℝ) (J : (Fin N × Fin N) → ℝ)
    (σ : Fin N → Bool) :
    levyHamiltonian N a ρ J σ =
      a⁻¹ * ∑ p : Fin N × Fin N, ρ (J p) * isingSpin (σ p.1) * isingSpin (σ p.2) := rfl

/-- At `a = 0`, `levyHamiltonian` vanishes identically. -/
@[simp]
theorem levyHamiltonian_zero_scale (N : ℕ) (ρ : ℝ → ℝ) (J : (Fin N × Fin N) → ℝ)
    (σ : Fin N → Bool) : levyHamiltonian N 0 ρ J σ = 0 := by
  simp [levyHamiltonian_def]

/-- Measurability of `J ↦ levyHamiltonian N a ρ J σ` when `ρ` is measurable. -/
theorem measurable_levyHamiltonian (N : ℕ) (a : ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (σ : Fin N → Bool) :
    Measurable (fun J : (Fin N × Fin N) → ℝ ↦ levyHamiltonian N a ρ J σ) := by
  simp_rw [levyHamiltonian_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun p _ ↦
    ((hρ.comp (measurable_pi_apply p)).mul measurable_const).mul measurable_const)

/-- Coupled two-replica Boltzmann weight
$\exp(\beta H_N^1(\sigma) + \beta H_N^2(\tau) + \lambda N R(\sigma,\tau)^2)$. -/
def levyCoupledWeight (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) (p : (Fin N → Bool) × (Fin N → Bool)) : ℝ :=
  Real.exp (beta * levyHamiltonian N a ρ J₁ p.1 + beta * levyHamiltonian N a ρ J₂ p.2 +
    lam * (N : ℝ) * spinOverlap p.1 p.2 ^ 2)

/-- Definitional unfolding of `levyCoupledWeight`. -/
lemma levyCoupledWeight_def (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) (p : (Fin N → Bool) × (Fin N → Bool)) :
    levyCoupledWeight N a beta lam ρ J₁ J₂ p =
      Real.exp (beta * levyHamiltonian N a ρ J₁ p.1 + beta * levyHamiltonian N a ρ J₂ p.2 +
        lam * (N : ℝ) * spinOverlap p.1 p.2 ^ 2) := rfl

/-- Strict positivity of `levyCoupledWeight`. -/
theorem levyCoupledWeight_pos (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) (p : (Fin N → Bool) × (Fin N → Bool)) :
    0 < levyCoupledWeight N a beta lam ρ J₁ J₂ p :=
  Real.exp_pos _

/-- Coupled two-replica partition function
$Z_{N,\lambda}(J^1, J^2) = \sum_{\sigma,\tau} \exp(\beta H_N^1(\sigma) + \beta H_N^2(\tau)
+ \lambda N R(\sigma,\tau)^2)$. -/
def levyCoupledPartition (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) : ℝ :=
  ∑ p : (Fin N → Bool) × (Fin N → Bool), levyCoupledWeight N a beta lam ρ J₁ J₂ p

/-- Definitional unfolding of `levyCoupledPartition`. -/
lemma levyCoupledPartition_def (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) :
    levyCoupledPartition N a beta lam ρ J₁ J₂ =
      ∑ p : (Fin N → Bool) × (Fin N → Bool), levyCoupledWeight N a beta lam ρ J₁ J₂ p := rfl

/-- Strict positivity of `levyCoupledPartition`. -/
theorem levyCoupledPartition_pos (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) :
    0 < levyCoupledPartition N a beta lam ρ J₁ J₂ :=
  Finset.sum_pos (fun p _ ↦ levyCoupledWeight_pos N a beta lam ρ J₁ J₂ p) Finset.univ_nonempty

/-- Coupled two-replica free energy $F_N(t, \lambda)$ under the symmetric Ornstein–Uhlenbeck
perturbation `(J^1(t), J^2(t))` (`output.tex`, Section 5). -/
def levyCoupledFreeEnergy (N : ℕ) (a beta t lam : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ q : ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)),
    Real.log (levyCoupledPartition N a beta lam ρ
      (symmPerturb t q.1 q.2.1) (symmPerturb t q.1 q.2.2))
    ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N]))

/-- Definitional unfolding of `levyCoupledFreeEnergy`. -/
lemma levyCoupledFreeEnergy_def (N : ℕ) (a beta t lam : ℝ) (ρ : ℝ → ℝ) :
    levyCoupledFreeEnergy N a beta t lam ρ =
      (N : ℝ)⁻¹ * ∫ q : ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)),
        Real.log (levyCoupledPartition N a beta lam ρ
          (symmPerturb t q.1 q.2.1) (symmPerturb t q.1 q.2.2))
        ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) := rfl

/-- Decoupled ($t = \infty$) coupled two-replica free energy $F_N(\infty, \lambda)$ with
independent disorder matrices `(J^1, J^2)` (`output.tex`, Section 5). -/
def levyInfCoupledFreeEnergy (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ),
    Real.log (levyCoupledPartition N a beta lam ρ q.1 q.2)
    ∂(γ[Fin N × Fin N].prod γ[Fin N × Fin N])

/-- Definitional unfolding of `levyInfCoupledFreeEnergy`. -/
lemma levyInfCoupledFreeEnergy_def (N : ℕ) (a beta lam : ℝ) (ρ : ℝ → ℝ) :
    levyInfCoupledFreeEnergy N a beta lam ρ =
      (N : ℝ)⁻¹ * ∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ),
        Real.log (levyCoupledPartition N a beta lam ρ q.1 q.2)
        ∂(γ[Fin N × Fin N].prod γ[Fin N × Fin N]) := rfl

/-- Annealed squared overlap $\mathbb{E}\langle R(\sigma, \tau)^2 \rangle_t$ for the Lévy
spin glass under the symmetric Ornstein–Uhlenbeck perturbation (`output.tex`, Theorem
`\label{chaosLevy}`). -/
def levyContPerturbedOverlapSq (N : ℕ) (a beta t : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ q : ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)),
    (∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
      ∂((mixedGibbsMeasure (ENNReal.ofReal beta)
          (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.1))).prod
        (mixedGibbsMeasure (ENNReal.ofReal beta)
          (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.2)))))
    ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N]))

/-- Definitional unfolding of `levyContPerturbedOverlapSq`. -/
lemma levyContPerturbedOverlapSq_def (N : ℕ) (a beta t : ℝ) (ρ : ℝ → ℝ) :
    levyContPerturbedOverlapSq N a beta t ρ =
      ∫ q : ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)),
        (∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
          ∂((mixedGibbsMeasure (ENNReal.ofReal beta)
              (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.1))).prod
            (mixedGibbsMeasure (ENNReal.ofReal beta)
              (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.2)))))
        ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) := rfl

private lemma innerLevyOverlapSq_le_one (N : ℕ) (a beta : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) :
    ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
      ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₁)).prod
        (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₂))) ≤ 1 := by
  rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hsum_le : ∑ i : Fin N, ∑ j : Fin N,
        twoSpinCorr (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₁) i j *
          twoSpinCorr (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₂) i j ≤ (N : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          ((mul_le_mul (abs_twoSpinCorr_le_one _ _ _ _) (abs_twoSpinCorr_le_one _ _ _ _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))).trans_eq (by simp [sq])
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)).trans_eq
      (inv_mul_cancel₀ hNpos.ne')

private lemma measurable_levyTwoSpinCorr (N : ℕ) (a beta : ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (i j : Fin N) :
    Measurable (fun J : (Fin N × Fin N) → ℝ ↦
      twoSpinCorr (ENNReal.ofReal beta) (levyHamiltonian N a ρ J) i j) := by
  simp_rw [twoSpinCorr_def, integral_mixedGibbsMeasure]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.mul ?_ measurable_const
  simp_rw [mixedGibbsMeasure_real_singleton_of_ne_top ENNReal.ofReal_ne_top,
    mixedBoltzmannWeight_def, mixedPartition_def, mixedBoltzmannWeight_def]
  have hw : ∀ τ : Fin N → Bool, Measurable (fun J : (Fin N × Fin N) → ℝ ↦
      Real.exp ((ENNReal.ofReal beta).toReal * levyHamiltonian N a ρ J τ)) := fun τ ↦
    Real.measurable_exp.comp (measurable_const.mul (measurable_levyHamiltonian N a hρ τ))
  exact (hw σ).div (Finset.measurable_sum Finset.univ fun τ _ ↦ hw τ)

/-- Nonnegativity of `levyContPerturbedOverlapSq`. -/
theorem levyContPerturbedOverlapSq_nonneg (N : ℕ) (a beta t : ℝ) (ρ : ℝ → ℝ) :
    0 ≤ levyContPerturbedOverlapSq N a beta t ρ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound `levyContPerturbedOverlapSq N a beta t ρ ≤ 1`. -/
theorem levyContPerturbedOverlapSq_le_one (N : ℕ) (a beta t : ℝ) (ρ : ℝ → ℝ) :
    levyContPerturbedOverlapSq N a beta t ρ ≤ 1 := by
  by_cases hint : Integrable (fun q : ((Fin N × Fin N) → ℝ) ×
      (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) ↦
      ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal beta)
            (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.1))).prod
          (mixedGibbsMeasure (ENNReal.ofReal beta)
            (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.2)))))
      (γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N]))
  · exact (integral_mono hint (integrable_const 1)
      fun _ ↦ innerLevyOverlapSq_le_one _ _ _ _ _ _).trans (by simp)
  · rw [levyContPerturbedOverlapSq_def, integral_undef hint]; exact zero_le_one

/-- Equivalence between `levyContPerturbedOverlapSq` (defined via `symmPerturb`) and the
continuous perturbation overlap under `contPerturb` for `0 ≤ t` and measurable `ρ`. -/
theorem levyContPerturbedOverlapSq_eq_contPerturb (N : ℕ) (a beta : ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) {t : ℝ} (ht : 0 ≤ t) :
    levyContPerturbedOverlapSq N a beta t ρ =
      ∫ p : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ),
        (∫ s : (Fin N → Bool) × (Fin N → Bool), spinOverlap s.1 s.2 ^ 2
          ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ p.1)).prod
            (mixedGibbsMeasure (ENNReal.ofReal beta)
              (levyHamiltonian N a ρ (contPerturb t p.1 p.2)))))
        ∂(γ[Fin N × Fin N].prod γ[Fin N × Fin N]) := by
  let K : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ) → (Fin N × Fin N) → ℝ :=
    fun p e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e
  let T : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ) →
      ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ) := fun p ↦ (p.1, K p)
  have hT_meas : Measurable T :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun e ↦
      ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
        ((measurable_pi_apply e).comp measurable_snd |>.const_mul _))
  let F : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ) → ℝ := fun r ↦
    ∫ s : (Fin N → Bool) × (Fin N → Bool), spinOverlap s.1 s.2 ^ 2
      ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ r.1)).prod
        (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ r.2)))
  have hF_meas : Measurable F := by
    dsimp only [F]
    simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    exact ((measurable_levyTwoSpinCorr N a beta hρ i j).comp measurable_fst).mul
      ((measurable_levyTwoSpinCorr N a beta hρ i j).comp measurable_snd)
  rw [levyContPerturbedOverlapSq_def]
  exact ((hasLaw_pair_symmPerturb (ι := Fin N × Fin N) ht).integral_comp
    hF_meas.aestronglyMeasurable).trans
    (integral_map hT_meas.aemeasurable hF_meas.aestronglyMeasurable)

/-- Symmetric Ornstein–Uhlenbeck monotonicity for finite-indexed `L²(γ^ι)` families (`output.tex`,
Lemma `\label{add:lem1}(i)`). -/
theorem sum_integral_symmPerturb_mono_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : κ → (ι → ℝ) → ℝ} (hL : ∀ r, MemLp (L r) 2 γ[ι])
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (0 ≤ ∑ r : κ, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
        L r (symmPerturb t q.1 q.2.1) * L r (symmPerturb t q.1 q.2.2)
        ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ∧
      ((∑ r : κ, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb t q.1 q.2.1) * L r (symmPerturb t q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ≤
        ∑ r : κ, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb s q.1 q.2.1) * L r (symmPerturb s q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) := by
  let e := Fintype.equivFin κ
  simpa only [(Equiv.sum_comp e.symm _).symm] using
    sum_integral_symmPerturb_mono (fun k ↦ hL (e.symm k)) hs hst

/-- Symmetric Ornstein–Uhlenbeck Hölder log-convexity for finite-indexed `L²(γ^ι)` families
(`output.tex`, Lemma `\label{add:lem1}(ii)`). -/
theorem sum_integral_symmPerturb_le_rpow_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : κ → (ι → ℝ) → ℝ} (hL : ∀ r, MemLp (L r) 2 γ[ι])
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    (∑ r : κ, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
        L r (symmPerturb s q.1 q.2.1) * L r (symmPerturb s q.1 q.2.2)
        ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ≤
      (∑ r : κ, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb t q.1 q.2.1) * L r (symmPerturb t q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ^ (s / t) *
        (∑ r : κ, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
            L r (symmPerturb 0 q.1 q.2.1) * L r (symmPerturb 0 q.1 q.2.2)
            ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ^ (1 - s / t) := by
  let e := Fintype.equivFin κ
  simpa only [(Equiv.sum_comp e.symm _).symm] using
    sum_integral_symmPerturb_le_rpow (fun k ↦ hL (e.symm k)) hs hst ht

private lemma levyContPerturbedOverlapSq_eq_sum_corr (N : ℕ) (a beta t : ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) :
    levyContPerturbedOverlapSq N a beta t ρ =
      ((N : ℝ) ^ 2)⁻¹ * ∑ r : Fin N × Fin N,
        ∫ q : ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)),
          twoSpinCorr (ENNReal.ofReal beta)
            (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.1)) r.1 r.2 *
          twoSpinCorr (ENNReal.ofReal beta)
            (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.2)) r.1 r.2
        ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) := by
  rw [levyContPerturbedOverlapSq_def]; simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  have hm1 : Measurable (fun q : ((Fin N × Fin N) → ℝ) ×
      (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) ↦ symmPerturb t q.1 q.2.1) :=
    measurable_pi_iff.mpr fun e ↦
      ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
        ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd) |>.const_mul _)
  have hm2 : Measurable (fun q : ((Fin N × Fin N) → ℝ) ×
      (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) ↦ symmPerturb t q.1 q.2.2) :=
    measurable_pi_iff.mpr fun e ↦
      ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
        ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd) |>.const_mul _)
  have hint_prod : ∀ r : Fin N × Fin N,
      Integrable (fun q : ((Fin N × Fin N) → ℝ) ×
          (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) ↦
        twoSpinCorr (ENNReal.ofReal beta)
          (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.1)) r.1 r.2 *
        twoSpinCorr (ENNReal.ofReal beta)
          (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.2)) r.1 r.2)
        (γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) := fun r ↦
    Integrable.of_bound
      ((((measurable_levyTwoSpinCorr N a beta hρ r.1 r.2).comp hm1).mul
        ((measurable_levyTwoSpinCorr N a beta hρ r.1 r.2).comp hm2)).aestronglyMeasurable)
      1 (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_twoSpinCorr_le_one _ _ _ _) (abs_twoSpinCorr_le_one _ _ _ _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_prod (i, j), Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦
    hint_prod (i, j)

/-- Monotonicity (antitonicity in `0 ≤ s ≤ t`) of `levyContPerturbedOverlapSq` (`output.tex`,
Lemma `\label{add:lem1}(i)`). -/
theorem levyContPerturbedOverlapSq_mono (N : ℕ) (a beta : ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    levyContPerturbedOverlapSq N a beta t ρ ≤ levyContPerturbedOverlapSq N a beta s ρ := by
  have hL : ∀ r : Fin N × Fin N, MemLp (fun J : (Fin N × Fin N) → ℝ ↦
      twoSpinCorr (ENNReal.ofReal beta) (levyHamiltonian N a ρ J) r.1 r.2) 2 γ[Fin N × Fin N] :=
    fun r ↦ memLp_of_bounded
      (ae_of_all _ fun J ↦ Set.mem_Icc.mpr (abs_le.mp (abs_twoSpinCorr_le_one _ _ _ _)))
      (measurable_levyTwoSpinCorr N a beta hρ r.1 r.2).aestronglyMeasurable _
  rw [levyContPerturbedOverlapSq_eq_sum_corr N a beta t hρ,
    levyContPerturbedOverlapSq_eq_sum_corr N a beta s hρ]
  exact mul_le_mul_of_nonneg_left (sum_integral_symmPerturb_mono_fintype hL hs hst).2
    (inv_nonneg.mpr (sq_nonneg _))

/-- Hölder log-convexity of `levyContPerturbedOverlapSq` for `0 ≤ s ≤ t` with `0 < t`:
`E⟨R(σ, τ)^2⟩_s ≤ (E⟨R(σ, τ)^2⟩_t) ^ (s / t)` (`output.tex`, Lemma `\label{add:lem1}(ii)`). -/
theorem levyContPerturbedOverlapSq_le_rpow (N : ℕ) (a beta : ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    levyContPerturbedOverlapSq N a beta s ρ ≤
      levyContPerturbedOverlapSq N a beta t ρ ^ (s / t) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [levyContPerturbedOverlapSq_eq_sum_corr 0 a beta s hρ,
      levyContPerturbedOverlapSq_eq_sum_corr 0 a beta t hρ]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact Real.rpow_nonneg le_rfl _
  have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hL : ∀ r : Fin N × Fin N, MemLp (fun J : (Fin N × Fin N) → ℝ ↦
      twoSpinCorr (ENNReal.ofReal beta) (levyHamiltonian N a ρ J) r.1 r.2) 2 γ[Fin N × Fin N] :=
    fun r ↦ memLp_of_bounded
      (ae_of_all _ fun J ↦ Set.mem_Icc.mpr (abs_le.mp (abs_twoSpinCorr_le_one _ _ _ _)))
      (measurable_levyTwoSpinCorr N a beta hρ r.1 r.2).aestronglyMeasurable _
  let φ : ℝ → ℝ := fun u ↦ ∑ r : Fin N × Fin N,
    ∫ q : ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)),
      twoSpinCorr (ENNReal.ofReal beta)
        (levyHamiltonian N a ρ (symmPerturb u q.1 q.2.1)) r.1 r.2 *
      twoSpinCorr (ENNReal.ofReal beta)
        (levyHamiltonian N a ρ (symmPerturb u q.1 q.2.2)) r.1 r.2
    ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N]))
  have hφ_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ φ u := fun u hu ↦
    (sum_integral_symmPerturb_mono_fintype hL hu le_rfl).1
  have hφ0_le : ((N : ℝ) ^ 2)⁻¹ * φ 0 ≤ 1 := by
    rw [← levyContPerturbedOverlapSq_eq_sum_corr N a beta 0 hρ]
    exact levyContPerturbedOverlapSq_le_one N a beta 0 ρ
  rw [levyContPerturbedOverlapSq_eq_sum_corr N a beta s hρ,
    levyContPerturbedOverlapSq_eq_sum_corr N a beta t hρ]
  calc ((N : ℝ) ^ 2)⁻¹ * φ s
      ≤ ((N : ℝ) ^ 2)⁻¹ * (φ t ^ (s / t) * φ 0 ^ (1 - s / t)) :=
        mul_le_mul_of_nonneg_left (sum_integral_symmPerturb_le_rpow_fintype hL hs hst ht)
          (inv_nonneg.mpr hNsq_pos.le)
    _ = (((N : ℝ) ^ 2)⁻¹ * φ t) ^ (s / t) * (((N : ℝ) ^ 2)⁻¹ * φ 0) ^ (1 - s / t) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hNsq_pos.le) (hφ_nn t ht.le),
          Real.mul_rpow (inv_nonneg.mpr hNsq_pos.le) (hφ_nn 0 le_rfl)]
        nth_rw 1 [show ((N : ℝ) ^ 2)⁻¹ =
          ((N : ℝ) ^ 2)⁻¹ ^ (s / t) * ((N : ℝ) ^ 2)⁻¹ ^ (1 - s / t) by
          rw [← Real.rpow_add (inv_pos.mpr hNsq_pos), add_sub_cancel, Real.rpow_one]]
        ring
    _ ≤ (((N : ℝ) ^ 2)⁻¹ * φ t) ^ (s / t) := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (mul_nonneg (inv_nonneg.mpr hNsq_pos.le) (hφ_nn 0 le_rfl))
          hφ0_le (sub_nonneg.mpr ((div_le_one ht).mpr hst)))
        (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hNsq_pos.le) (hφ_nn t ht.le)) _)).trans_eq
        (mul_one _)

/-- Bounds `0 ≤ log Z_{N,λ}(J₁, J₂) - log Z_{N,0}(J₁, J₂) ≤ λ N` for `0 ≤ λ`. -/
theorem log_levyCoupledPartition_sub_zero_bounds (N : ℕ) (a beta : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (ρ : ℝ → ℝ) (J₁ J₂ : (Fin N × Fin N) → ℝ) :
    0 ≤ Real.log (levyCoupledPartition N a beta lam ρ J₁ J₂) -
        Real.log (levyCoupledPartition N a beta 0 ρ J₁ J₂) ∧
      Real.log (levyCoupledPartition N a beta lam ρ J₁ J₂) -
        Real.log (levyCoupledPartition N a beta 0 ρ J₁ J₂) ≤ lam * (N : ℝ) := by
  have hZ0_pos := levyCoupledPartition_pos N a beta 0 ρ J₁ J₂
  have hZlam_pos := levyCoupledPartition_pos N a beta lam ρ J₁ J₂
  have hlow : levyCoupledPartition N a beta 0 ρ J₁ J₂ ≤
      levyCoupledPartition N a beta lam ρ J₁ J₂ :=
    Finset.sum_le_sum fun p _ ↦ Real.exp_le_exp.mpr (by
      have hnn := mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg N)) (sq_nonneg (spinOverlap p.1 p.2))
      linarith)
  have hhigh : levyCoupledPartition N a beta lam ρ J₁ J₂ ≤
      Real.exp (lam * (N : ℝ)) * levyCoupledPartition N a beta 0 ρ J₁ J₂ := by
    rw [levyCoupledPartition_def, levyCoupledPartition_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [levyCoupledWeight_def, levyCoupledWeight_def, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq := mul_le_mul_of_nonneg_left (spinOverlap_sq_le_one p.1 p.2)
      (mul_nonneg hlam (Nat.cast_nonneg N))
    linarith
  refine ⟨sub_nonneg.mpr (Real.log_le_log hZ0_pos hlow), ?_⟩
  have hlog := Real.log_le_log hZlam_pos hhigh
  rw [Real.log_mul (Real.exp_pos _).ne' hZ0_pos.ne', Real.log_exp] at hlog; linarith

/-- Factorization `Z_{N,0}(J₁, J₂) = Z_N(J₁) * Z_N(J₂)` at `λ = 0`. -/
theorem levyCoupledPartition_zero_eq_mul (N : ℕ) (a beta : ℝ) (ρ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) :
    levyCoupledPartition N a beta 0 ρ J₁ J₂ =
      mixedPartition beta (levyHamiltonian N a ρ J₁) *
        mixedPartition beta (levyHamiltonian N a ρ J₂) := by
  rw [levyCoupledPartition_def, Fintype.sum_prod_type, mixedPartition_def, mixedPartition_def,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [levyCoupledWeight_def, zero_mul, add_zero, mixedBoltzmannWeight_def, ← Real.exp_add]

private lemma integrable_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hint : Integrable g ν) :
    Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure (hmp.map_eq.symm ▸ hint.aestronglyMeasurable) hmp.aemeasurable).mp
    (hmp.map_eq.symm ▸ hint)

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]

/-- Integrability of `J ↦ log Z_N(J)` under `γ[Fin N × Fin N]` when `∫ |ρ z| dγ(z) < ∞`. -/
theorem integrable_log_mixedPartition_levy (N : ℕ) (a beta : ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hint : Integrable (fun z : ℝ ↦ |ρ z|) (gaussianReal 0 1)) :
    Integrable (fun J : (Fin N × Fin N) → ℝ ↦
      Real.log (mixedPartition beta (levyHamiltonian N a ρ J))) γ[Fin N × Fin N] := by
  have hmeas : Measurable (fun J : (Fin N × Fin N) → ℝ ↦
      Real.log (mixedPartition beta (levyHamiltonian N a ρ J))) :=
    Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp (measurable_const.mul (measurable_levyHamiltonian N a hρ σ)))
  refine ((integrable_const (Fintype.card (Fin N → Bool) : ℝ)).add
    ((integrable_finsetSum Finset.univ fun p _ ↦
      integrable_comp_of_measurePreserving (g := fun z ↦ |ρ z|)
        (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p) hint).const_mul
      (|beta| * |a⁻¹|))).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun J ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hH_le : ∀ σ : Fin N → Bool,
      |levyHamiltonian N a ρ J σ| ≤ |a⁻¹| * ∑ p : Fin N × Fin N, |ρ (J p)| := fun σ ↦ by
    rw [levyHamiltonian_def, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun p _ ↦ by
        rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one])) (abs_nonneg _)
  let B : ℝ := |beta| * |a⁻¹| * ∑ p : Fin N × Fin N, |ρ (J p)|
  have hZ_lo : Real.exp (-B) ≤ mixedPartition beta (levyHamiltonian N a ρ J) :=
    (Real.exp_le_exp.mpr ((neg_le_neg ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left (hH_le (fun _ ↦ true)) (abs_nonneg beta)).trans_eq
        (by dsimp [B]; ring)))).trans (neg_abs_le _))).trans
      (Finset.single_le_sum (f := fun σ ↦ mixedBoltzmannWeight beta (levyHamiltonian N a ρ J) σ)
        (fun _ _ ↦ (mixedBoltzmannWeight_pos _ _ _).le) (Finset.mem_univ (fun _ ↦ true)))
  have hZ_hi : mixedPartition beta (levyHamiltonian N a ρ J) ≤
      (Fintype.card (Fin N → Bool) : ℝ) * Real.exp B :=
    (Finset.sum_le_sum (g := fun _ ↦ Real.exp B) fun σ _ ↦ Real.exp_le_exp.mpr
      ((le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left (hH_le σ) (abs_nonneg beta)).trans_eq
          (by dsimp [B]; ring))))).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin N → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_le]
  refine ⟨by have h1 := (Real.log_exp (-B)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hZ_lo)
             linarith [hcard_pos.le], ?_⟩
  have h2 := Real.log_le_log (mixedPartition_pos _ _) hZ_hi
  rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  dsimp only [B] at h2; linarith [Real.log_le_self hcard_pos.le]

private lemma pointwise_convex_levyCoupledFreeEnergy (N : ℕ) (a : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta)
    {lam : ℝ} (hlam : 0 ≤ lam) (ρ : ℝ → ℝ) (J₁ J₂ : (Fin N × Fin N) → ℝ) :
    lam * ((N : ℝ) * ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₁)).prod
          (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₂)))) ≤
      Real.log (levyCoupledPartition N a beta lam ρ J₁ J₂) -
        Real.log (levyCoupledPartition N a beta 0 ρ J₁ J₂) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  let w : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦
    mixedBoltzmannWeight beta (levyHamiltonian N a ρ J₁) p.1 *
      mixedBoltzmannWeight beta (levyHamiltonian N a ρ J₂) p.2
  let r : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦ (N : ℝ) * spinOverlap p.1 p.2 ^ 2
  let Z : ℝ → ℝ := fun u ↦ ∑ p : (Fin N → Bool) × (Fin N → Bool), w p * Real.exp (u * r p)
  let Z' : ℝ → ℝ := fun u ↦ ∑ p : (Fin N → Bool) × (Fin N → Bool), w p * r p * Real.exp (u * r p)
  let Z'' : ℝ → ℝ :=
    fun u ↦ ∑ p : (Fin N → Bool) × (Fin N → Bool), w p * r p ^ 2 * Real.exp (u * r p)
  have hZ_eq : ∀ u : ℝ, levyCoupledPartition N a beta u ρ J₁ J₂ = Z u := fun u ↦
    Finset.sum_congr rfl fun p _ ↦ by
      simp only [levyCoupledWeight_def, w, r, mixedBoltzmannWeight_def, ← Real.exp_add]
      congr 1; ring
  have hZ_pos : ∀ u : ℝ, 0 < Z u := fun u ↦ hZ_eq u ▸ levyCoupledPartition_pos N a beta u ρ J₁ J₂
  have hdZ : ∀ u : ℝ, HasDerivAt Z (Z' u) u := fun u ↦ by
    convert HasDerivAt.sum (u := Finset.univ) fun p _ ↦
      (((hasDerivAt_id u).mul_const (r p)).exp.const_mul (w p)) using 1
    · ext x; simp [Z]
    · simp only [id_eq, one_mul, Z']; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hdZ' : ∀ u : ℝ, HasDerivAt Z' (Z'' u) u := fun u ↦ by
    convert HasDerivAt.sum (u := Finset.univ) fun p _ ↦
      (((hasDerivAt_id u).mul_const (r p)).exp.const_mul (w p * r p)) using 1
    · ext x; simp [Z']
    · simp only [id_eq, one_mul, Z'']; exact Finset.sum_congr rfl fun p _ ↦ by ring
  let φ : ℝ → ℝ := fun u ↦ Real.log (Z u)
  have hdφ : ∀ u : ℝ, HasDerivAt φ (Z' u / Z u) u := fun u ↦ (hdZ u).log (hZ_pos u).ne'
  have hd2φ : ∀ u : ℝ, HasDerivAt (deriv φ) ((Z'' u * Z u - Z' u * Z' u) / Z u ^ 2) u := fun u ↦ by
    rw [show deriv φ = fun x ↦ Z' x / Z x from funext fun x ↦ (hdφ x).deriv]
    exact (hdZ' u).div (hdZ u) (hZ_pos u).ne'
  have hwnn : ∀ (u : ℝ) (p : (Fin N → Bool) × (Fin N → Bool)), 0 ≤ w p * Real.exp (u * r p) :=
    fun u p ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
  have hconv : ConvexOn ℝ Set.univ φ := convexOn_of_deriv2_nonneg convex_univ
    (fun u _ ↦ (hdφ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hdφ u).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ (hd2φ u).differentiableAt.differentiableWithinAt) fun u _ ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_one, (hd2φ u).deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p ↦ Real.sqrt (w p * Real.exp (u * r p)))
        (fun p ↦ Real.sqrt (w p * Real.exp (u * r p)) * r p)
      rw [show (∑ p, Real.sqrt (w p * Real.exp (u * r p)) *
            (Real.sqrt (w p * Real.exp (u * r p)) * r p)) = Z' u from
          Finset.sum_congr rfl fun p _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hwnn u p)]; ring,
        show (∑ p, Real.sqrt (w p * Real.exp (u * r p)) ^ 2) = Z u from
          Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (hwnn u p),
        show (∑ p, (Real.sqrt (w p * Real.exp (u * r p)) * r p) ^ 2) = Z'' u from
          Finset.sum_congr rfl fun p _ ↦ by rw [mul_pow, Real.sq_sqrt (hwnn u p)]; ring] at hcs
      linarith
  have hslope_le : Z' 0 / Z 0 ≤ (φ lam - φ 0) / lam := by
    have hneg_tend : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y hy ↦ neg_ne_zero.mpr hy.ne')
    refine le_of_tendsto (((hdφ 0).tendsto_slope_zero.comp hneg_tend).congr fun y ↦ ?_)
      (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by
        simpa [sub_neg_eq_add] using hconv.slope_mono_adjacent
          (Set.mem_univ (-y)) (Set.mem_univ lam) (by linarith) hlam_pos)
    simp only [Function.comp_apply, smul_eq_mul, zero_add]; rw [div_eq_mul_inv, inv_neg]; ring
  have hd0_eq : Z' 0 / Z 0 =
      (N : ℝ) * ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₁)).prod
          (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ J₂))) := by
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_mixedGibbsMeasure, mixedGibbsMeasure_real_singleton_ofReal hbeta]
    rw [show Z 0 = mixedPartition beta (levyHamiltonian N a ρ J₁) *
          mixedPartition beta (levyHamiltonian N a ρ J₂) by
        rw [← hZ_eq 0, levyCoupledPartition_zero_eq_mul],
      show Z' 0 = (N : ℝ) * ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
          mixedBoltzmannWeight beta (levyHamiltonian N a ρ J₁) σ *
            (mixedBoltzmannWeight beta (levyHamiltonian N a ρ J₂) τ * spinOverlap σ τ ^ 2) by
        dsimp only [Z', w, r]; rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by
            simp only [zero_mul, Real.exp_zero, mul_one]; ring,
      mul_div_assoc]; congr 1
    have hP1 := mixedPartition_pos beta (levyHamiltonian N a ρ J₁)
    have hP2 := mixedPartition_pos beta (levyHamiltonian N a ρ J₂)
    simp_rw [Finset.mul_sum]; conv_lhs => rw [div_eq_mul_inv, mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; conv_lhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ ↦ by field_simp [hP1.ne', hP2.ne']
  dsimp only [φ] at hslope_le; rw [← hZ_eq lam, ← hZ_eq 0] at hslope_le; rw [← hZ_eq 0] at hd0_eq
  have hslope_le' := hd0_eq.symm.trans_le hslope_le
  rwa [le_div_iff₀ hlam_pos, mul_comm] at hslope_le'

private lemma measurable_symmPerturb_pair {ι : Type*} (t : ℝ) :
    Measurable (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦
      (symmPerturb t q.1 q.2.1, symmPerturb t q.1 q.2.2)) :=
  (measurable_pi_iff.mpr fun e ↦
    ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
      ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd) |>.const_mul _)).prodMk
    (measurable_pi_iff.mpr fun e ↦
      ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
        ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd) |>.const_mul _))

private lemma measurable_contPerturb_pair {ι : Type*} (t : ℝ) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      (p.1, fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun e ↦
    ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
      ((measurable_pi_apply e).comp measurable_snd |>.const_mul _))

/-- The first coordinate `symmPerturb t q.1 q.2.1` preserves the standard product Gaussian law
for every `0 ≤ t`. -/
theorem measurePreserving_symmPerturb_fst {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ symmPerturb t q.1 q.2.1)
      (γ[ι].prod (γ[ι].prod γ[ι])) γ[ι] := by
  refine ⟨measurable_fst.comp (measurable_symmPerturb_pair t), ?_⟩
  change ((γ[ι].prod (γ[ι].prod γ[ι])).map
    (Prod.fst ∘ fun q ↦ (symmPerturb t q.1 q.2.1, symmPerturb t q.1 q.2.2))) = γ[ι]
  rw [← Measure.map_map measurable_fst (measurable_symmPerturb_pair t),
    (hasLaw_pair_symmPerturb ht).map_eq,
    Measure.map_map measurable_fst (measurable_contPerturb_pair t)]
  exact measurePreserving_fst.map_eq

/-- The second coordinate `symmPerturb t q.1 q.2.2` preserves the standard product Gaussian law
for every `0 ≤ t`. -/
theorem measurePreserving_symmPerturb_snd {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ symmPerturb t q.1 q.2.2)
      (γ[ι].prod (γ[ι].prod γ[ι])) γ[ι] := by
  refine ⟨measurable_snd.comp (measurable_symmPerturb_pair t), ?_⟩
  change ((γ[ι].prod (γ[ι].prod γ[ι])).map
    (Prod.snd ∘ fun q ↦ (symmPerturb t q.1 q.2.1, symmPerturb t q.1 q.2.2))) = γ[ι]
  rw [← Measure.map_map measurable_snd (measurable_symmPerturb_pair t),
    (hasLaw_pair_symmPerturb ht).map_eq,
    Measure.map_map measurable_snd (measurable_contPerturb_pair t)]
  let eArrow := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm
  have hmp1 : MeasurePreserving eArrow (γ[ι].prod γ[ι])
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ ↦ gaussianReal 0 1)
      (fun _ ↦ gaussianReal 0 1)).symm
  let hg : (ι → ℝ × ℝ) → (ι → ℝ) :=
    fun z e ↦ Real.exp (-t) * (z e).1 + Real.sqrt (1 - Real.exp (-2 * t)) * (z e).2
  have hmp2 : MeasurePreserving hg
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) γ[ι] :=
    ⟨measurable_pi_iff.mpr fun e ↦
      (((measurable_fst.comp (measurable_pi_apply e)).const_mul _).add
        ((measurable_snd.comp (measurable_pi_apply e)).const_mul _)), by
      rw [Measure.pi_map_pi
        (f := fun _ (p : ℝ × ℝ) ↦ Real.exp (-t) * p.1 + Real.sqrt (1 - Real.exp (-2 * t)) * p.2)
        fun _ ↦ (((measurable_fst.const_mul _).add (measurable_snd.const_mul _)).aemeasurable)]
      congr 1; ext1 _; exact TauCeti.Probability.gaussianReal_map_mehler t ht⟩
  change (γ[ι].prod γ[ι]).map (hg ∘ eArrow) = γ[ι]
  rw [← Measure.map_map hmp2.measurable hmp1.measurable, hmp1.map_eq, hmp2.map_eq]

/-- Integrability of `q ↦ log Z_{N,λ}(Y₁ q, Y₂ q)` whenever `Y₁` and `Y₂` preserve the standard
product Gaussian law and `∫ |h z| dγ(z) < ∞`. -/
theorem integrable_log_levyCoupledPartition_of_mp {Ω : Type*} [MeasurableSpace Ω]
    {μΩ : Measure Ω} (N : ℕ) (a beta lam : ℝ) {h : ℝ → ℝ} (hh : Measurable h)
    (hint : Integrable (fun z : ℝ ↦ |h z|) (gaussianReal 0 1))
    {Y₁ Y₂ : Ω → (Fin N × Fin N) → ℝ}
    (hY₁ : MeasurePreserving Y₁ μΩ γ[Fin N × Fin N])
    (hY₂ : MeasurePreserving Y₂ μΩ γ[Fin N × Fin N]) :
    Integrable (fun q : Ω ↦ Real.log (levyCoupledPartition N a beta lam h (Y₁ q) (Y₂ q))) μΩ := by
  have hmeas : ∀ u : ℝ,
      Measurable (fun q : Ω ↦ Real.log (levyCoupledPartition N a beta u h (Y₁ q) (Y₂ q))) :=
    fun u ↦ Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun p _ ↦
      Real.measurable_exp.comp
        (((measurable_const.mul ((measurable_levyHamiltonian N a hh p.1).comp hY₁.measurable)).add
          (measurable_const.mul
            ((measurable_levyHamiltonian N a hh p.2).comp hY₂.measurable))).add measurable_const))
  have h0 : Integrable (fun q : Ω ↦ Real.log (levyCoupledPartition N a beta 0 h (Y₁ q) (Y₂ q)))
      μΩ := by
    have h1d := integrable_log_mixedPartition_levy N a beta hh hint
    rw [show (fun q : Ω ↦ Real.log (levyCoupledPartition N a beta 0 h (Y₁ q) (Y₂ q))) =
      fun q ↦ Real.log (mixedPartition beta (levyHamiltonian N a h (Y₁ q))) +
        Real.log (mixedPartition beta (levyHamiltonian N a h (Y₂ q))) by
      ext q; rw [levyCoupledPartition_zero_eq_mul,
        Real.log_mul (mixedPartition_pos _ _).ne' (mixedPartition_pos _ _).ne']]
    exact (integrable_comp_of_measurePreserving
        (g := fun J ↦ Real.log (mixedPartition beta (levyHamiltonian N a h J))) hY₁ h1d).add
      (integrable_comp_of_measurePreserving
        (g := fun J ↦ Real.log (mixedPartition beta (levyHamiltonian N a h J))) hY₂ h1d)
  let _ : IsFiniteMeasure μΩ := ⟨by
    rw [← Set.preimage_univ (f := Y₁), ← Measure.map_apply hY₁.measurable MeasurableSet.univ,
      hY₁.map_eq]; exact measure_lt_top _ _⟩
  have hdiff : Integrable (fun q : Ω ↦
      Real.log (levyCoupledPartition N a beta lam h (Y₁ q) (Y₂ q)) -
        Real.log (levyCoupledPartition N a beta 0 h (Y₁ q) (Y₂ q))) μΩ := by
    refine (integrable_const (μ := μΩ) (|lam| * (N : ℝ))).mono'
      ((hmeas lam).sub (hmeas 0)).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have hbd : ∀ u v : ℝ,
        Real.log (levyCoupledPartition N a beta u h (Y₁ q) (Y₂ q)) -
          Real.log (levyCoupledPartition N a beta v h (Y₁ q) (Y₂ q)) ≤ |u - v| * (N : ℝ) := by
      intro u v
      have hZ : levyCoupledPartition N a beta u h (Y₁ q) (Y₂ q) ≤
          Real.exp (|u - v| * (N : ℝ)) * levyCoupledPartition N a beta v h (Y₁ q) (Y₂ q) := by
        rw [levyCoupledPartition_def, levyCoupledPartition_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [levyCoupledWeight_def, levyCoupledWeight_def, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : (u - v) * ((N : ℝ) * spinOverlap p.1 p.2 ^ 2) ≤ |u - v| * (N : ℝ) := by
          calc _ ≤ |(u - v) * ((N : ℝ) * spinOverlap p.1 p.2 ^ 2)| := le_abs_self _
            _ = |u - v| * ((N : ℝ) * spinOverlap p.1 p.2 ^ 2) := by
                rw [abs_mul,
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (spinOverlap p.1 p.2)))]
            _ ≤ |u - v| * (N : ℝ) := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (spinOverlap_sq_le_one p.1 p.2) (Nat.cast_nonneg N)) (abs_nonneg _)).trans_eq
                (by ring)
        linarith
      have hlog := Real.log_le_log (levyCoupledPartition_pos N a beta u h (Y₁ q) (Y₂ q)) hZ
      rw [Real.log_mul (Real.exp_pos _).ne'
        (levyCoupledPartition_pos N a beta v h (Y₁ q) (Y₂ q)).ne', Real.log_exp] at hlog
      linarith
    exact ⟨by simpa using hbd lam 0, by simpa using hbd 0 lam⟩
  convert hdiff.add h0 using 1; ext q; simp [Pi.add_apply]

/-- At `λ = 0`, the coupled free energy `F_N(t, 0)` equals the decoupled free energy
`F_N(∞, 0)` for every `t ≥ 0` (`output.tex`, eq. `\label{chaosLevy}` proof). -/
theorem levyCoupledFreeEnergy_zero_eq_inf (N : ℕ) (a beta : ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hint : Integrable (fun z : ℝ ↦ |ρ z|) (gaussianReal 0 1)) {t : ℝ} (ht : 0 ≤ t) :
    levyCoupledFreeEnergy N a beta t 0 ρ = levyInfCoupledFreeEnergy N a beta 0 ρ := by
  have hlogZ_int := integrable_log_mixedPartition_levy N a beta hρ hint
  let logZ : ((Fin N × Fin N) → ℝ) → ℝ :=
    fun J ↦ Real.log (mixedPartition beta (levyHamiltonian N a ρ J))
  have hpair : ∀ {Ω : Type} [MeasurableSpace Ω] {μΩ : Measure Ω}
      {Y₁ Y₂ : Ω → (Fin N × Fin N) → ℝ},
      MeasurePreserving Y₁ μΩ γ[Fin N × Fin N] → MeasurePreserving Y₂ μΩ γ[Fin N × Fin N] →
      (∫ q : Ω, Real.log (levyCoupledPartition N a beta 0 ρ (Y₁ q) (Y₂ q)) ∂μΩ) =
        2 * ∫ J : (Fin N × Fin N) → ℝ, logZ J ∂γ[Fin N × Fin N] := fun hY₁ hY₂ ↦ by
    simp_rw [levyCoupledPartition_zero_eq_mul,
      Real.log_mul (mixedPartition_pos _ _).ne' (mixedPartition_pos _ _).ne']
    rw [integral_add (integrable_comp_of_measurePreserving (g := logZ) hY₁ hlogZ_int)
        (integrable_comp_of_measurePreserving (g := logZ) hY₂ hlogZ_int),
      integral_comp_of_measurePreserving (g := logZ) hY₁ hlogZ_int.aestronglyMeasurable,
      integral_comp_of_measurePreserving (g := logZ) hY₂ hlogZ_int.aestronglyMeasurable]; ring
  rw [levyCoupledFreeEnergy_def, levyInfCoupledFreeEnergy_def]; congr 1
  exact (hpair (measurePreserving_symmPerturb_fst ht) (measurePreserving_symmPerturb_snd ht)).trans
    (hpair (measurePreserving_fst (μ := γ[Fin N × Fin N]) (ν := γ[Fin N × Fin N]))
      (measurePreserving_snd (μ := γ[Fin N × Fin N]) (ν := γ[Fin N × Fin N]))).symm

/-- Convexity lower bound on the coupled free-energy difference: for `0 ≤ beta`, `0 ≤ lam`,
`0 ≤ t`, and measurable `ρ` with `∫ |ρ z| dγ(z) < ∞`,
$\lambda\,\mathbb{E}\langle R(\sigma,\tau)^2\rangle_t \le F_N(t,\lambda) - F_N(t,0)$
(`output.tex`, eq. `\label{chaosLevy}` proof). -/
theorem levyCoupledFreeEnergy_diff_zero_le (N : ℕ) (a : ℝ) {beta lam : ℝ}
    (hbeta : 0 ≤ beta) (hlam : 0 ≤ lam) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hint : Integrable (fun z : ℝ ↦ |ρ z|) (gaussianReal 0 1)) {t : ℝ} (ht : 0 ≤ t) :
    lam * levyContPerturbedOverlapSq N a beta t ρ ≤
      levyCoupledFreeEnergy N a beta t lam ρ - levyCoupledFreeEnergy N a beta t 0 ρ := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [levyContPerturbedOverlapSq_eq_sum_corr 0 a beta t hρ]; simp [levyCoupledFreeEnergy_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  let μ := γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])
  have hX₁_mp := measurePreserving_symmPerturb_fst (ι := Fin N × Fin N) ht
  have hX₂_mp := measurePreserving_symmPerturb_snd (ι := Fin N × Fin N) ht
  have hφ0_int := integrable_log_levyCoupledPartition_of_mp N a beta 0 hρ hint hX₁_mp hX₂_mp
  have hφlam_int := integrable_log_levyCoupledPartition_of_mp N a beta lam hρ hint hX₁_mp hX₂_mp
  let ov : ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) → ℝ :=
    fun q ↦ ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
      ∂((mixedGibbsMeasure (ENNReal.ofReal beta)
          (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.1))).prod
        (mixedGibbsMeasure (ENNReal.ofReal beta)
          (levyHamiltonian N a ρ (symmPerturb t q.1 q.2.2))))
  have hov_int : Integrable ov μ := Integrable.of_bound
    (by dsimp only [ov]; simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
        exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((measurable_levyTwoSpinCorr N a beta hρ i j).comp hX₁_mp.measurable).mul
              ((measurable_levyTwoSpinCorr N a beta hρ i j).comp
                hX₂_mp.measurable))).aestronglyMeasurable) 1
    (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact innerLevyOverlapSq_le_one N a beta ρ _ _)
  have hint_mono := integral_mono ((hov_int.const_mul (N : ℝ)).const_mul lam)
    (hφlam_int.sub hφ0_int) fun q ↦
      pointwise_convex_levyCoupledFreeEnergy N a hbeta hlam ρ _ _
  change (∫ q, lam * ((N : ℝ) * ov q) ∂μ) ≤
    ∫ q, (Real.log (levyCoupledPartition N a beta lam ρ
        (symmPerturb t q.1 q.2.1) (symmPerturb t q.1 q.2.2)) -
      Real.log (levyCoupledPartition N a beta 0 ρ
        (symmPerturb t q.1 q.2.1) (symmPerturb t q.1 q.2.2))) ∂μ at hint_mono
  rw [integral_const_mul, integral_const_mul, integral_sub hφlam_int hφ0_int] at hint_mono
  rw [levyCoupledFreeEnergy_def, levyCoupledFreeEnergy_def, levyContPerturbedOverlapSq_def,
    ← mul_sub, le_inv_mul_iff₀ hNpos]
  exact hint_mono.trans_eq' (by ring)

private lemma abs_log_levyCoupledPartition_sub_le (N : ℕ) (a beta lam : ℝ) (h₁ h₂ : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) :
    |Real.log (levyCoupledPartition N a beta lam h₁ J₁ J₂) -
        Real.log (levyCoupledPartition N a beta lam h₂ J₁ J₂)| ≤
      |beta| * |a⁻¹| *
        ∑ e : Fin N × Fin N, (|h₁ (J₁ e) - h₂ (J₁ e)| + |h₁ (J₂ e) - h₂ (J₂ e)|) := by
  let D : ℝ := |beta| * |a⁻¹| *
    ∑ e : Fin N × Fin N, (|h₁ (J₁ e) - h₂ (J₁ e)| + |h₁ (J₂ e) - h₂ (J₂ e)|)
  have hhalf : ∀ u v : ℝ → ℝ,
      (∑ e : Fin N × Fin N, (|u (J₁ e) - v (J₁ e)| + |u (J₂ e) - v (J₂ e)|)) =
        (∑ e : Fin N × Fin N, (|h₁ (J₁ e) - h₂ (J₁ e)| + |h₁ (J₂ e) - h₂ (J₂ e)|)) →
      Real.log (levyCoupledPartition N a beta lam u J₁ J₂) -
        Real.log (levyCoupledPartition N a beta lam v J₁ J₂) ≤ D := fun u v hsum_eq ↦ by
    have hH : ∀ σ J, |levyHamiltonian N a u J σ - levyHamiltonian N a v J σ| ≤
        |a⁻¹| * ∑ e, |u (J e) - v (J e)| := fun σ J ↦ by
      rw [levyHamiltonian_def, levyHamiltonian_def, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun e _ ↦ by
          rw [show u (J e) * isingSpin (σ e.1) * isingSpin (σ e.2) -
              v (J e) * isingSpin (σ e.1) * isingSpin (σ e.2) =
            (u (J e) - v (J e)) * isingSpin (σ e.1) * isingSpin (σ e.2) by ring,
            abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one])) (abs_nonneg _)
    have hZ_le : levyCoupledPartition N a beta lam u J₁ J₂ ≤
        Real.exp D * levyCoupledPartition N a beta lam v J₁ J₂ := by
      rw [levyCoupledPartition_def, levyCoupledPartition_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [levyCoupledWeight_def, levyCoupledWeight_def, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : beta * (levyHamiltonian N a u J₁ p.1 - levyHamiltonian N a v J₁ p.1) +
          beta * (levyHamiltonian N a u J₂ p.2 - levyHamiltonian N a v J₂ p.2) ≤ D := by
        have hle2 : |beta * (levyHamiltonian N a u J₁ p.1 - levyHamiltonian N a v J₁ p.1)| +
            |beta * (levyHamiltonian N a u J₂ p.2 - levyHamiltonian N a v J₂ p.2)| ≤
            |beta| * (|a⁻¹| * ∑ e, |u (J₁ e) - v (J₁ e)|) +
              |beta| * (|a⁻¹| * ∑ e, |u (J₂ e) - v (J₂ e)|) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hH _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hH _ _) (abs_nonneg _))
        exact (add_le_add (le_abs_self _) (le_abs_self _)).trans
          (hle2.trans_eq (by dsimp only [D]; rw [← hsum_eq, Finset.sum_add_distrib]; ring))
      linarith
    have hlog := Real.log_le_log (levyCoupledPartition_pos N a beta lam u J₁ J₂) hZ_le
    rw [Real.log_mul (Real.exp_pos D).ne'
      (levyCoupledPartition_pos N a beta lam v J₁ J₂).ne', Real.log_exp] at hlog
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hhalf h₁ h₂ rfl, hhalf h₂ h₁ (Finset.sum_congr rfl fun e _ ↦ by
    rw [abs_sub_comm (h₂ (J₁ e)), abs_sub_comm (h₂ (J₂ e))])⟩

private lemma abs_freeEnergy_diff_of_mp {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    (N : ℕ) (a beta lam : ℝ) {h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hint₁ : Integrable (fun z : ℝ ↦ |h₁ z|) (gaussianReal 0 1))
    (hint₂ : Integrable (fun z : ℝ ↦ |h₂ z|) (gaussianReal 0 1))
    {Y₁ Y₂ : Ω → (Fin N × Fin N) → ℝ}
    (hY₁ : MeasurePreserving Y₁ μΩ γ[Fin N × Fin N])
    (hY₂ : MeasurePreserving Y₂ μΩ γ[Fin N × Fin N]) :
    |(N : ℝ)⁻¹ * ∫ q : Ω, Real.log (levyCoupledPartition N a beta lam h₁ (Y₁ q) (Y₂ q)) ∂μΩ -
        (N : ℝ)⁻¹ * ∫ q : Ω, Real.log (levyCoupledPartition N a beta lam h₂ (Y₁ q) (Y₂ q)) ∂μΩ| ≤
      2 * |beta| * |a⁻¹| * (N : ℝ) * ∫ z : ℝ, |h₁ z - h₂ z| ∂gaussianReal 0 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hi1 := integrable_log_levyCoupledPartition_of_mp N a beta lam hh₁ hint₁ hY₁ hY₂
  have hi2 := integrable_log_levyCoupledPartition_of_mp N a beta lam hh₂ hint₂ hY₁ hY₂
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le), ← integral_sub hi1 hi2]
  have hdiff_int : Integrable (fun z : ℝ ↦ |h₁ z - h₂ z|) (gaussianReal 0 1) :=
    (hint₁.add hint₂).mono' ((continuous_abs.measurable.comp (hh₁.sub hh₂)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_sub _ _)
  let f_e : (Fin N × Fin N) → Ω → ℝ :=
    fun e q ↦ |h₁ (Y₁ q e) - h₂ (Y₁ q e)| + |h₁ (Y₂ q e) - h₂ (Y₂ q e)|
  have hf_e_int : ∀ e : Fin N × Fin N, Integrable (f_e e) μΩ := fun e ↦
    (integrable_comp_of_measurePreserving (g := fun z ↦ |h₁ z - h₂ z|)
        ((measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) e).comp hY₁)
        hdiff_int).add
      (integrable_comp_of_measurePreserving (g := fun z ↦ |h₁ z - h₂ z|)
        ((measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) e).comp hY₂)
        hdiff_int)
  have hdom : Integrable (fun q : Ω ↦ |beta| * |a⁻¹| * ∑ e : Fin N × Fin N, f_e e q) μΩ :=
    (integrable_finsetSum Finset.univ fun e _ ↦ hf_e_int e).const_mul _
  calc (N : ℝ)⁻¹ * |∫ q, (Real.log (levyCoupledPartition N a beta lam h₁ (Y₁ q) (Y₂ q)) -
        Real.log (levyCoupledPartition N a beta lam h₂ (Y₁ q) (Y₂ q))) ∂μΩ|
      ≤ (N : ℝ)⁻¹ * ∫ q, |Real.log (levyCoupledPartition N a beta lam h₁ (Y₁ q) (Y₂ q)) -
          Real.log (levyCoupledPartition N a beta lam h₂ (Y₁ q) (Y₂ q))| ∂μΩ :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∫ q, |beta| * |a⁻¹| * ∑ e : Fin N × Fin N, f_e e q ∂μΩ :=
        mul_le_mul_of_nonneg_left (integral_mono (hi1.sub hi2).abs hdom fun q ↦
          abs_log_levyCoupledPartition_sub_le N a beta lam h₁ h₂ (Y₁ q) (Y₂ q))
          (inv_nonneg.mpr hNpos.le)
    _ = 2 * |beta| * |a⁻¹| * (N : ℝ) * ∫ z : ℝ, |h₁ z - h₂ z| ∂gaussianReal 0 1 := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ hf_e_int e]
        have heval : ∀ e : Fin N × Fin N,
            (∫ q, f_e e q ∂μΩ) = 2 * ∫ z : ℝ, |h₁ z - h₂ z| ∂gaussianReal 0 1 := fun e ↦ by
          have mp1 : MeasurePreserving (fun q : Ω ↦ Y₁ q e) μΩ (gaussianReal 0 1) :=
            (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) e).comp hY₁
          have mp2 : MeasurePreserving (fun q : Ω ↦ Y₂ q e) μΩ (gaussianReal 0 1) :=
            (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) e).comp hY₂
          dsimp only [f_e]
          rw [integral_add
              (f := fun q ↦ |h₁ (Y₁ q e) - h₂ (Y₁ q e)|)
              (g := fun q ↦ |h₁ (Y₂ q e) - h₂ (Y₂ q e)|)
              (integrable_comp_of_measurePreserving (g := fun z ↦ |h₁ z - h₂ z|) mp1 hdiff_int)
              (integrable_comp_of_measurePreserving (g := fun z ↦ |h₁ z - h₂ z|) mp2 hdiff_int),
            integral_comp_of_measurePreserving (g := fun z ↦ |h₁ z - h₂ z|) mp1
              hdiff_int.aestronglyMeasurable,
            integral_comp_of_measurePreserving (g := fun z ↦ |h₁ z - h₂ z|) mp2
              hdiff_int.aestronglyMeasurable]
          ring
        simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Nat.cast_mul, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- $L^1(\gamma)$ Lipschitz stability of the coupled free energy `levyCoupledFreeEnergy` under
replacement of the disorder map `h₁` by `h₂` (`output.tex`, eq. `\label{eq: truncated F}`). -/
theorem abs_levyCoupledFreeEnergy_sub_le (N : ℕ) (a beta t lam : ℝ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hint₁ : Integrable (fun z : ℝ ↦ |h₁ z|) (gaussianReal 0 1))
    (hint₂ : Integrable (fun z : ℝ ↦ |h₂ z|) (gaussianReal 0 1)) (ht : 0 ≤ t) :
    |levyCoupledFreeEnergy N a beta t lam h₁ - levyCoupledFreeEnergy N a beta t lam h₂| ≤
      2 * |beta| * |a⁻¹| * (N : ℝ) * ∫ z : ℝ, |h₁ z - h₂ z| ∂gaussianReal 0 1 :=
  abs_freeEnergy_diff_of_mp N a beta lam hh₁ hh₂ hint₁ hint₂
    (measurePreserving_symmPerturb_fst ht) (measurePreserving_symmPerturb_snd ht)

/-- $L^1(\gamma)$ Lipschitz stability of the decoupled free energy `levyInfCoupledFreeEnergy` under
replacement of the disorder map `h₁` by `h₂` (`output.tex`, eq. `\label{eq: truncated F}`). -/
theorem abs_levyInfCoupledFreeEnergy_sub_le (N : ℕ) (a beta lam : ℝ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hint₁ : Integrable (fun z : ℝ ↦ |h₁ z|) (gaussianReal 0 1))
    (hint₂ : Integrable (fun z : ℝ ↦ |h₂ z|) (gaussianReal 0 1)) :
    |levyInfCoupledFreeEnergy N a beta lam h₁ - levyInfCoupledFreeEnergy N a beta lam h₂| ≤
      2 * |beta| * |a⁻¹| * (N : ℝ) * ∫ z : ℝ, |h₁ z - h₂ z| ∂gaussianReal 0 1 :=
  abs_freeEnergy_diff_of_mp N a beta lam hh₁ hh₂ hint₁ hint₂
    (measurePreserving_fst (μ := γ[Fin N × Fin N]) (ν := γ[Fin N × Fin N]))
    (measurePreserving_snd (μ := γ[Fin N × Fin N]) (ν := γ[Fin N × Fin N]))

/-- Coupled two-replica Gibbs expectation $\langle O(\sigma,\tau) \rangle_{N,\lambda}$ at fixed
disorder matrices `(J₁, J₂)`. -/
def levyCoupledGibbsExpect (N : ℕ) (a beta lam : ℝ) (h : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) (O : (Fin N → Bool) × (Fin N → Bool) → ℝ) : ℝ :=
  (levyCoupledPartition N a beta lam h J₁ J₂)⁻¹ *
    ∑ p : (Fin N → Bool) × (Fin N → Bool), O p * levyCoupledWeight N a beta lam h J₁ J₂ p

/-- Definitional unfolding of `levyCoupledGibbsExpect`. -/
lemma levyCoupledGibbsExpect_def (N : ℕ) (a beta lam : ℝ) (h : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) (O : (Fin N → Bool) × (Fin N → Bool) → ℝ) :
    levyCoupledGibbsExpect N a beta lam h J₁ J₂ O =
      (levyCoupledPartition N a beta lam h J₁ J₂)⁻¹ *
        ∑ p : (Fin N → Bool) × (Fin N → Bool),
          O p * levyCoupledWeight N a beta lam h J₁ J₂ p := rfl

/-- Pointwise bound `|O p| ≤ 1` implies `|levyCoupledGibbsExpect N a beta lam h J₁ J₂ O| ≤ 1`. -/
theorem abs_levyCoupledGibbsExpect_le_one (N : ℕ) (a beta lam : ℝ) (h : ℝ → ℝ)
    (J₁ J₂ : (Fin N × Fin N) → ℝ) {O : (Fin N → Bool) × (Fin N → Bool) → ℝ}
    (hO : ∀ p, |O p| ≤ 1) :
    |levyCoupledGibbsExpect N a beta lam h J₁ J₂ O| ≤ 1 := by
  have hZ := levyCoupledPartition_pos N a beta lam h J₁ J₂
  rw [levyCoupledGibbsExpect_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hZ.le), inv_mul_le_one₀ hZ]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun p ↦ 1 * levyCoupledWeight N a beta lam h J₁ J₂ p) fun p _ ↦ by
      rw [abs_mul, abs_of_nonneg (levyCoupledWeight_pos N a beta lam h J₁ J₂ p).le]
      exact mul_le_mul_of_nonneg_right (hO p)
        (levyCoupledWeight_pos N a beta lam h J₁ J₂ p).le).trans_eq
      (by simp_rw [one_mul]; rw [levyCoupledPartition_def]))

/-- Chain-rule derivative of `levyCoupledWeight` along differentiable disorder paths `(J₁, J₂)`. -/
theorem hasDerivAt_levyCoupledWeight_comp (N : ℕ) (a beta lam : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) {J₁ J₂ : ℝ → (Fin N × Fin N) → ℝ}
    {dJ₁ dJ₂ : (Fin N × Fin N) → ℝ} {x₀ : ℝ}
    (hJ₁ : ∀ e : Fin N × Fin N, HasDerivAt (fun x ↦ J₁ x e) (dJ₁ e) x₀)
    (hJ₂ : ∀ e : Fin N × Fin N, HasDerivAt (fun x ↦ J₂ x e) (dJ₂ e) x₀)
    (p : (Fin N → Bool) × (Fin N → Bool)) :
    HasDerivAt (fun x ↦ levyCoupledWeight N a beta lam h (J₁ x) (J₂ x) p)
      (levyCoupledWeight N a beta lam h (J₁ x₀) (J₂ x₀) p *
        (beta * a⁻¹ * ∑ e : Fin N × Fin N,
          (dJ₁ e * deriv h (J₁ x₀ e) * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) +
            dJ₂ e * deriv h (J₂ x₀ e) * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2))))) x₀ := by
  have hterm : ∀ e : Fin N × Fin N, HasDerivAt (fun x ↦
      h (J₁ x e) * isingSpin (p.1 e.1) * isingSpin (p.1 e.2) +
        h (J₂ x e) * isingSpin (p.2 e.1) * isingSpin (p.2 e.2))
      (dJ₁ e * deriv h (J₁ x₀ e) * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) +
        dJ₂ e * deriv h (J₂ x₀ e) * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2))) x₀ := fun e ↦ by
    convert (((hh (J₁ x₀ e)).hasDerivAt.comp x₀ (hJ₁ e)).mul_const
      (isingSpin (p.1 e.1) * isingSpin (p.1 e.2))).add
      (((hh (J₂ x₀ e)).hasDerivAt.comp x₀ (hJ₂ e)).mul_const
        (isingSpin (p.2 e.1) * isingSpin (p.2 e.2))) using 1
    · ext x; simp only [Pi.add_apply, Function.comp_apply]; ring
    · ring
  have hsum : HasDerivAt (fun x ↦
      beta * (levyHamiltonian N a h (J₁ x) p.1 + levyHamiltonian N a h (J₂ x) p.2) +
        lam * ((N : ℝ) * spinOverlap p.1 p.2 ^ 2))
      (beta * a⁻¹ * ∑ e : Fin N × Fin N,
        (dJ₁ e * deriv h (J₁ x₀ e) * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) +
          dJ₂ e * deriv h (J₂ x₀ e) * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)))) x₀ := by
    rw [show (fun x ↦
          beta * (levyHamiltonian N a h (J₁ x) p.1 + levyHamiltonian N a h (J₂ x) p.2) +
            lam * ((N : ℝ) * spinOverlap p.1 p.2 ^ 2)) =
        fun x ↦ beta * a⁻¹ * (∑ e : Fin N × Fin N,
          (h (J₁ x e) * isingSpin (p.1 e.1) * isingSpin (p.1 e.2) +
            h (J₂ x e) * isingSpin (p.2 e.1) * isingSpin (p.2 e.2))) +
          lam * ((N : ℝ) * spinOverlap p.1 p.2 ^ 2) by
        ext x; simp only [levyHamiltonian_def, Finset.sum_add_distrib, mul_add]; ring]
    convert ((HasDerivAt.sum fun e _ ↦ hterm e).const_mul (beta * a⁻¹)).add_const
      (lam * ((N : ℝ) * spinOverlap p.1 p.2 ^ 2)) using 1
    ext x; simp only [Finset.sum_apply]
  convert hsum.exp using 1
  · ext x; rw [levyCoupledWeight_def]; ring_nf
  · rw [levyCoupledWeight_def]; ring_nf

/-- Chain-rule derivative of `log (levyCoupledPartition ...)` along differentiable paths. -/
theorem hasDerivAt_log_levyCoupledPartition_comp (N : ℕ) (a beta lam : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) {J₁ J₂ : ℝ → (Fin N × Fin N) → ℝ}
    {dJ₁ dJ₂ : (Fin N × Fin N) → ℝ} {x₀ : ℝ}
    (hJ₁ : ∀ e : Fin N × Fin N, HasDerivAt (fun x ↦ J₁ x e) (dJ₁ e) x₀)
    (hJ₂ : ∀ e : Fin N × Fin N, HasDerivAt (fun x ↦ J₂ x e) (dJ₂ e) x₀) :
    HasDerivAt (fun x ↦ Real.log (levyCoupledPartition N a beta lam h (J₁ x) (J₂ x)))
      (beta * a⁻¹ * ∑ e : Fin N × Fin N,
        (dJ₁ e * deriv h (J₁ x₀ e) * levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀)
            (fun p ↦ isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) +
          dJ₂ e * deriv h (J₂ x₀ e) * levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀)
            (fun p ↦ isingSpin (p.2 e.1) * isingSpin (p.2 e.2)))) x₀ := by
  have hZ_d : HasDerivAt (fun x ↦ levyCoupledPartition N a beta lam h (J₁ x) (J₂ x))
      (∑ p : (Fin N → Bool) × (Fin N → Bool),
        levyCoupledWeight N a beta lam h (J₁ x₀) (J₂ x₀) p * (beta * a⁻¹ * ∑ e : Fin N × Fin N,
          (dJ₁ e * deriv h (J₁ x₀ e) * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) +
            dJ₂ e * deriv h (J₂ x₀ e) * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2))))) x₀ := by
    convert HasDerivAt.sum (u := Finset.univ) (fun p _ ↦
      hasDerivAt_levyCoupledWeight_comp N a beta lam hh hJ₁ hJ₂ p) using 1
    ext x; rw [levyCoupledPartition_def]; simp only [Finset.sum_apply]
  convert hZ_d.log (levyCoupledPartition_pos N a beta lam h (J₁ x₀) (J₂ x₀)).ne' using 1
  simp only [levyCoupledGibbsExpect_def, div_eq_inv_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Chain-rule derivative of `levyCoupledGibbsExpect` along differentiable disorder paths. -/
theorem hasDerivAt_levyCoupledGibbsExpect_comp (N : ℕ) (a beta lam : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) {J₁ J₂ : ℝ → (Fin N × Fin N) → ℝ}
    {dJ₁ dJ₂ : (Fin N × Fin N) → ℝ} {x₀ : ℝ}
    (hJ₁ : ∀ e : Fin N × Fin N, HasDerivAt (fun x ↦ J₁ x e) (dJ₁ e) x₀)
    (hJ₂ : ∀ e : Fin N × Fin N, HasDerivAt (fun x ↦ J₂ x e) (dJ₂ e) x₀)
    (O : (Fin N → Bool) × (Fin N → Bool) → ℝ) :
    HasDerivAt (fun x ↦ levyCoupledGibbsExpect N a beta lam h (J₁ x) (J₂ x) O)
      (beta * a⁻¹ * ∑ e : Fin N × Fin N,
        (dJ₁ e * deriv h (J₁ x₀ e) *
            (levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀)
                (fun p ↦ O p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2))) -
              levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀) O *
                levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀)
                  (fun p ↦ isingSpin (p.1 e.1) * isingSpin (p.1 e.2))) +
          dJ₂ e * deriv h (J₂ x₀ e) *
            (levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀)
                (fun p ↦ O p * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2))) -
              levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀) O *
                levyCoupledGibbsExpect N a beta lam h (J₁ x₀) (J₂ x₀)
                  (fun p ↦ isingSpin (p.2 e.1) * isingSpin (p.2 e.2))))) x₀ := by
  let Z : ℝ → ℝ := fun x ↦ levyCoupledPartition N a beta lam h (J₁ x) (J₂ x)
  let Num : ℝ → ℝ := fun x ↦ ∑ p : (Fin N → Bool) × (Fin N → Bool),
    O p * levyCoupledWeight N a beta lam h (J₁ x) (J₂ x) p
  have hZ_pos : Z x₀ ≠ 0 := (levyCoupledPartition_pos N a beta lam h (J₁ x₀) (J₂ x₀)).ne'
  let dW : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦ beta * a⁻¹ * ∑ e : Fin N × Fin N,
    (dJ₁ e * deriv h (J₁ x₀ e) * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) +
      dJ₂ e * deriv h (J₂ x₀ e) * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)))
  have hZ_d : HasDerivAt Z (∑ p, levyCoupledWeight N a beta lam h (J₁ x₀) (J₂ x₀) p * dW p) x₀ := by
    convert HasDerivAt.sum (u := Finset.univ) (fun p _ ↦
      hasDerivAt_levyCoupledWeight_comp N a beta lam hh hJ₁ hJ₂ p) using 1
    ext x; dsimp [Z]; rw [levyCoupledPartition_def]; simp only [Finset.sum_apply]
  have hNum_d : HasDerivAt Num
      (∑ p, O p * (levyCoupledWeight N a beta lam h (J₁ x₀) (J₂ x₀) p * dW p)) x₀ := by
    convert HasDerivAt.sum (u := Finset.univ) (fun p _ ↦
      (hasDerivAt_levyCoupledWeight_comp N a beta lam hh hJ₁ hJ₂ p).const_mul (O p)) using 1
    ext x; simp only [Num, Finset.sum_apply]
  rw [show (fun x ↦ levyCoupledGibbsExpect N a beta lam h (J₁ x) (J₂ x) O) =
    fun x ↦ Num x / Z x by ext x; simp only [levyCoupledGibbsExpect_def, Num, Z, div_eq_inv_mul]]
  convert hNum_d.div hZ_d hZ_pos using 1
  simp only [levyCoupledGibbsExpect_def, Num, Z]; rw [eq_div_iff (pow_ne_zero 2 hZ_pos)]
  set W₀ := levyCoupledWeight N a beta lam h (J₁ x₀) (J₂ x₀)
  set Z₀ := levyCoupledPartition N a beta lam h (J₁ x₀) (J₂ x₀)
  have hswap : ∀ f : (Fin N → Bool) × (Fin N → Bool) → ℝ,
      (∑ p, f p * (W₀ p * dW p)) = beta * a⁻¹ * ∑ e : Fin N × Fin N,
        (dJ₁ e * deriv h (J₁ x₀ e) *
            (∑ p, f p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p) +
          dJ₂ e * deriv h (J₂ x₀ e) *
            (∑ p, f p * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p)) := fun f ↦ by
    calc (∑ p, f p * (W₀ p * dW p))
        = ∑ p, ∑ e : Fin N × Fin N, beta * a⁻¹ *
            (dJ₁ e * deriv h (J₁ x₀ e) *
                (f p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p) +
              dJ₂ e * deriv h (J₂ x₀ e) *
                (f p * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p)) :=
          Finset.sum_congr rfl fun p _ ↦ by
            dsimp only [dW]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hZ1 := hswap (fun _ ↦ 1); simp only [one_mul] at hZ1; rw [hswap O, hZ1]
  have hZ0_inv : Z₀ * Z₀⁻¹ = 1 := mul_inv_cancel₀ hZ_pos
  calc (beta * a⁻¹ * ∑ e : Fin N × Fin N,
          (dJ₁ e * deriv h (J₁ x₀ e) *
              (Z₀⁻¹ * (∑ p, O p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p) -
                Z₀⁻¹ * (∑ p, O p * W₀ p) *
                  (Z₀⁻¹ * ∑ p, (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p)) +
            dJ₂ e * deriv h (J₂ x₀ e) *
              (Z₀⁻¹ * (∑ p, O p * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p) -
                Z₀⁻¹ * (∑ p, O p * W₀ p) *
                  (Z₀⁻¹ * ∑ p, (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p)))) * Z₀ ^ 2
      = beta * a⁻¹ * ∑ e : Fin N × Fin N,
          ((dJ₁ e * deriv h (J₁ x₀ e) *
              ((Z₀ * Z₀⁻¹) * Z₀ * (∑ p, O p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p) -
                (Z₀ * Z₀⁻¹) * (Z₀ * Z₀⁻¹) * (∑ p, O p * W₀ p) *
                  (∑ p, (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p))) +
            (dJ₂ e * deriv h (J₂ x₀ e) *
              ((Z₀ * Z₀⁻¹) * Z₀ * (∑ p, O p * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p) -
                (Z₀ * Z₀⁻¹) * (Z₀ * Z₀⁻¹) * (∑ p, O p * W₀ p) *
                  (∑ p, (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p)))) := by
        rw [mul_comm _ (Z₀ ^ 2), ← mul_assoc, mul_comm (Z₀ ^ 2), mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun e _ ↦ by ring
    _ = _ := by
        rw [hZ0_inv]; simp only [one_mul]
        set S₁ := ∑ e : Fin N × Fin N, (dJ₁ e * deriv h (J₁ x₀ e) *
            (∑ p, O p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p) +
          dJ₂ e * deriv h (J₂ x₀ e) *
            (∑ p, O p * (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p))
        set S₂ := ∑ e : Fin N × Fin N, (dJ₁ e * deriv h (J₁ x₀ e) *
            (∑ p, (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) * W₀ p) +
          dJ₂ e * deriv h (J₂ x₀ e) *
            (∑ p, (isingSpin (p.2 e.1) * isingSpin (p.2 e.2)) * W₀ p))
        rw [show (beta * a⁻¹ * S₁) * Z₀ - (∑ p, O p * W₀ p) * (beta * a⁻¹ * S₂) =
          beta * a⁻¹ * (S₁ * Z₀ - (∑ p, O p * W₀ p) * S₂) by ring]
        congr 1; dsimp only [S₁, S₂]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by ring

end CoupledFreeEnergyAndOverlap

end Papers.arxiv_2404_09409
