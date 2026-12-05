module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.DiscretizationError
public import Papers.arxiv_2405_08623.DriftDifference
public import Papers.arxiv_2405_08623.MeanFieldFlow

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine-Carrier Counterexamples to Unrepaired Source Statements

Self-contained counterexamples on genuine `UnitIocL2`, `GraphonStateL2`, `IsGraphon`,
`IsPiecewiseLipschitzRates`, `expectedParticleStateL2`, and `graphonODE` carriers demonstrating the
exact mathematical necessity of the statement repairs documented in `arXiv:2405.08623v1`.

## Main declarations

- `exists_counterexample_lemma3_drift_lipschitz`: Refutes the displayed `|S|` / `|S|²` drift
  Lipschitz constant in favor of the `|S|²` / `|S|³` bound when `‖|G‖|` is small and `‖G‖_∞ = 1`.
- `exists_counterexample_lemma8_discretization_error`: Refutes the un-square-rooted `O(K / N)`
  discretization bound for discontinuous (`K = 1`) kernels under `IsLargeEnoughN`.
- `exists_counterexample_theorem1_unaligned_rate`: Shows `Ω(1 / √N)` mean-field approximation error
  for unaligned `K_R = 1` piecewise Lipschitz rates even when `G ≡ 1` and `‖|G - G^N‖| = 0`.
- `exists_counterexample_corollary1_unaligned_graphon`: Shows `Ω(1 / √N)` approximation error for
  globally constant (`K_R = 0`) rates on an unaligned `K_G = 1` step graphon.

## Source correspondence

- `arXiv:2405.08623v1`, Section 6.1 (`\label{lemma:drift_lipschitz}`, L851):
  `exists_counterexample_lemma3_drift_lipschitz`.
- `arXiv:2405.08623v1`, Appendix A.4 (`\label{lemma:lipschtiz_discretization_error}`, L1333 &
  L1341): `exists_counterexample_lemma8_discretization_error`.
- `arXiv:2405.08623v1`, Section 4.3 and Section 4.4:
  `exists_counterexample_theorem1_unaligned_rate`,
  `exists_counterexample_corollary1_unaligned_graphon`.

## Formalization Notes

- All four theorems construct explicit counterexamples satisfying the standing hypotheses of the
  preprint (`IsGraphon`, `IsSymmKernelOnIoc`, `IsPiecewiseLipschitzOn`, `IsPiecewiseLipschitzRates`,
  and `IsLargeEnoughN` where applicable) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory ProbabilityTheory Set

/-! ### 1. Shared Measure, Partition, Semigroup, and Grid Helpers -/

private lemma measureReal_unitIocMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIocMeasure.real (Set.Ioc a b) = b - a := by
  rw [Measure.real, unitIocMeasure_def, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb), Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_indicator_Ioc_unitIocMeasure {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (c : ℝ) :
    ∫ u, (Set.Ioc a b).indicator (fun _ ↦ c) u ∂unitIocMeasure = (b - a) * c := by
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul,
    measureReal_unitIocMeasure_Ioc ha hab hb]

private lemma integral_twoIoc_step {ε : ℝ} (a b : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {g : ℝ → ℝ}
    (hg : g =ᵐ[unitIocMeasure] fun u ↦ if u ≤ ε then a else b) :
    ∫ u, g u ∂unitIocMeasure = ε * a + (1 - ε) * b := by
  have hae : g =ᵐ[unitIocMeasure]
      fun u ↦ (Set.Ioc 0 ε).indicator (fun _ ↦ a) u +
        (Set.Ioc ε 1).indicator (fun _ ↦ b) u := by
    filter_upwards [ae_mem_Ioc_unitIocMeasure, hg] with u hu hgu
    rw [hgu]; by_cases hue : u ≤ ε
    · simp only [hue, ↓reduceIte]
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu.1, hue⟩),
        Set.indicator_of_notMem (s := Set.Ioc ε 1) (fun h ↦ hue.not_gt h.1), add_zero]
    · simp only [hue, ↓reduceIte]
      rw [Set.indicator_of_notMem (s := Set.Ioc 0 ε) (fun h ↦ hue h.2),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨lt_of_not_ge hue, hu.2⟩), zero_add]
  rw [integral_congr_ae hae, integral_add ((integrable_const _).indicator measurableSet_Ioc)
    ((integrable_const _).indicator measurableSet_Ioc),
    integral_indicator_Ioc_unitIocMeasure le_rfl hε0 hε1 a,
    integral_indicator_Ioc_unitIocMeasure hε0 hε1 le_rfl b, sub_zero]

private def mkL2 (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ u, |g u| ≤ C) : UnitIocL2 :=
  toUnitIocL2 g hg.aestronglyMeasurable C
    (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hC u)

private lemma coeFn_mkL2 (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ u, |g u| ≤ C) :
    (mkL2 g hg C hC : ℝ → ℝ) =ᵐ[unitIocMeasure] g :=
  coeFn_toUnitIocL2 g hg.aestronglyMeasurable C _

private def iocIndL2 (a b : ℝ) : UnitIocL2 :=
  mkL2 ((Set.Ioc a b).indicator fun _ ↦ 1) (measurable_const.indicator measurableSet_Ioc) 1
    fun u ↦ by by_cases h : u ∈ Set.Ioc a b <;> simp [h]

private lemma coeFn_iocIndL2 (a b : ℝ) :
    (iocIndL2 a b : ℝ → ℝ) =ᵐ[unitIocMeasure] (Set.Ioc a b).indicator fun _ ↦ 1 :=
  coeFn_mkL2 _ _ _ _

private lemma coeFn_halfPartComb {p : ℝ} (a b : ℝ) :
    (a • iocIndL2 0 (1 / 2) + b • iocIndL2 (1 / 2) p : UnitIocL2) =ᵐ[unitIocMeasure]
      fun u ↦ if u ≤ 1 / 2 then a else if u ≤ p then b else 0 := by
  filter_upwards [ae_mem_Ioc_unitIocMeasure, Lp.coeFn_add (a • iocIndL2 0 (1 / 2))
      (b • iocIndL2 (1 / 2) p), Lp.coeFn_smul a (iocIndL2 0 (1 / 2)),
    Lp.coeFn_smul b (iocIndL2 (1 / 2) p), coeFn_iocIndL2 0 (1 / 2), coeFn_iocIndL2 (1 / 2) p]
    with u hu hadd ha hb hi1 hi2
  rw [hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hi1, hi2]
  by_cases h1 : u ≤ 1 / 2
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu.1, h1⟩),
      Set.indicator_of_notMem (s := Set.Ioc (1 / 2) p) (fun h ↦ h1.not_gt h.1)]
    simp only [h1, ↓reduceIte]; ring
  · rw [Set.indicator_of_notMem (s := Set.Ioc 0 (1 / 2)) (fun h ↦ h1 h.2)]
    simp only [h1, ↓reduceIte]
    by_cases h2 : u ≤ p
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨lt_of_not_ge h1, h2⟩)]
      simp only [h2, ↓reduceIte]; ring
    · rw [Set.indicator_of_notMem (s := Set.Ioc (1 / 2) p) (fun h ↦ h2 h.2)]
      simp only [h2, ↓reduceIte]; ring

private lemma sq_mul_sub_le_norm_sq_unitIocL2 {f : UnitIocL2} {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hf : ∀ᵐ u ∂unitIocMeasure, u ∈ Set.Ioc a b → f u = c) :
    (b - a) * c ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_unitIocL2]
  have h1 : (b - a) * c ^ 2 = ∫ _ in Set.Ioc a b, c ^ 2 ∂unitIocMeasure := by
    rw [setIntegral_const, smul_eq_mul, measureReal_unitIocMeasure_Ioc ha hab hb]
  have h2 : ∫ _ in Set.Ioc a b, c ^ 2 ∂unitIocMeasure =
      ∫ u in Set.Ioc a b, (f u) ^ 2 ∂unitIocMeasure :=
    setIntegral_congr_ae measurableSet_Ioc (hf.mono fun u hu hmem ↦ by rw [hu hmem])
  rw [h1, h2]
  exact setIntegral_le_integral (Lp.memLp f).integrable_sq (ae_of_all _ fun u ↦ sq_nonneg (f u))

private lemma norm_coord_le_norm_state {S : Type*} [Fintype S] (x : GraphonStateL2 S) (s : S) :
    ‖x s‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (fun t _ ↦ sq_nonneg ‖x t‖) (Finset.mem_univ s)

private def twoCellPartition (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : IocPartition 1 where
  a := ![0, p, 1]
  a_zero := rfl
  a_last := rfl
  strictMono := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith [hp0, hp1]

private lemma twoCellPartition_minWidth {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (twoCellPartition p hp0 hp1).minWidth = min p (1 - p) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · have h := (twoCellPartition p hp0 hp1).minWidth_le_width 0
    change _ ≤ (twoCellPartition p hp0 hp1).a 1 - (twoCellPartition p hp0 hp1).a 0 at h
    simpa [twoCellPartition] using h
  · have h := (twoCellPartition p hp0 hp1).minWidth_le_width 1
    change _ ≤ (twoCellPartition p hp0 hp1).a 2 - (twoCellPartition p hp0 hp1).a 1 at h
    simpa [twoCellPartition] using h
  · rw [IocPartition.minWidth_def, Finset.le_inf'_iff]
    intro i _
    match i with
    | ⟨0, _⟩ => change min p (1 - p) ≤ p - 0; linarith [min_le_left p (1 - p)]
    | ⟨1, _⟩ => change min p (1 - p) ≤ 1 - p; exact min_le_right p (1 - p)

private lemma isPiecewiseLipschitzOn_twoCell_const {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (B : ℝ → ℝ → ℝ) (c00 c01 c10 c11 : ℝ)
    (h00 : ∀ u ∈ Set.Ioc 0 p, ∀ v ∈ Set.Ioc 0 p, B u v = c00)
    (h01 : ∀ u ∈ Set.Ioc 0 p, ∀ v ∈ Set.Ioc p 1, B u v = c01)
    (h10 : ∀ u ∈ Set.Ioc p 1, ∀ v ∈ Set.Ioc 0 p, B u v = c10)
    (h11 : ∀ u ∈ Set.Ioc p 1, ∀ v ∈ Set.Ioc p 1, B u v = c11) :
    IsPiecewiseLipschitzOn (twoCellPartition p hp0 hp1) 0 B := by
  rw [isPiecewiseLipschitzOn_def]
  refine ⟨le_rfl, fun i j u hu u' hu' v hv v' hv' ↦ ?_⟩
  rw [zero_mul]
  rw [IocPartition.cell_def] at hu hu' hv hv'
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rw [h00 u hu v hv, h00 u' hu' v' hv', sub_self, abs_zero]
  | ⟨0, _⟩, ⟨1, _⟩ => rw [h01 u hu v hv, h01 u' hu' v' hv', sub_self, abs_zero]
  | ⟨1, _⟩, ⟨0, _⟩ => rw [h10 u hu v hv, h10 u' hu' v' hv', sub_self, abs_zero]
  | ⟨1, _⟩, ⟨1, _⟩ => rw [h11 u hu v hv, h11 u' hu' v' hv', sub_self, abs_zero]

private lemma isPiecewiseLipschitzRates_const_trivial {S : Type*}
    (rUni : S → S → ℝ) (rPair : S → S → S → ℝ)
    (hU0 : ∀ s s', s ≠ s' → 0 ≤ rUni s s') (hU1 : ∀ s s', |rUni s s'| ≤ 1)
    (hP0 : ∀ s s' sl, s ≠ s' → 0 ≤ rPair s s' sl)
    (hP1 : ∀ s s' sl, |rPair s s' sl| ≤ 1) :
    IsPiecewiseLipschitzRates trivialIocPartition 1 0 (fun _ ↦ rUni) (fun _ _ ↦ rPair) := by
  rw [isPiecewiseLipschitzRates_iff, isNonnegRates_iff]
  refine ⟨zero_le_one, ⟨fun s s' h _ _ ↦ hU0 s s' h, fun s s' sl h _ _ _ _ ↦ hP0 s s' sl h⟩,
    fun s s' _ _ ↦ hU1 s s', fun s s' sl _ _ _ _ ↦ hP1 s s' sl,
    fun s s' ↦ ⟨le_rfl, fun _ _ _ _ _ ↦ by simp⟩,
    fun s s' sl ↦ ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩⟩

private lemma jumpSemigroup_eq_exp_mul_of_jumpGenerator_eq {Ω : Type*} [Fintype Ω]
    (q : Ω → Ω → ℝ) (g : Ω → ℝ) (r : ℝ)
    (hg : ∀ σ, ProbabilityTheory.jumpGenerator q g σ = -r * g σ)
    (σ₀ : Ω) (t : ℝ) :
    ProbabilityTheory.jumpSemigroup q t g σ₀ = Real.exp (-r * t) * g σ₀ := by
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (r * τ) * ProbabilityTheory.jumpSemigroup q τ g σ₀
  have hgen : ProbabilityTheory.jumpGenerator q g = (-r) • g := by ext σ; exact hg σ
  have hderiv : ∀ τ : ℝ, HasDerivAt φ 0 τ := fun τ ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * τ)) τ :=
      (((hasDerivAt_id τ).const_mul r).exp).congr_deriv (by simp [mul_comm])
    have hp := ProbabilityTheory.hasDerivAt_jumpSemigroup_backward q g σ₀ τ
    rw [hgen, map_smul, Pi.smul_apply, smul_eq_mul] at hp
    convert he.mul hp using 1; ring
  have hconst : φ t = φ 0 := is_const_of_deriv_eq_zero
    (fun τ ↦ (hderiv τ).differentiableAt) (fun τ ↦ (hderiv τ).deriv) t 0
  simp only [φ, mul_zero, Real.exp_zero, one_mul,
    ProbabilityTheory.jumpSemigroup_zero_apply] at hconst
  calc ProbabilityTheory.jumpSemigroup q t g σ₀
      = Real.exp (-r * t) * (Real.exp (r * t) * ProbabilityTheory.jumpSemigroup q t g σ₀) := by
          rw [← mul_assoc, ← Real.exp_add, show -r * t + r * t = 0 by ring, Real.exp_zero,
            one_mul]
    _ = Real.exp (-r * t) * g σ₀ := by rw [hconst]

private lemma half_lt_gridPoint_mid (m : ℕ) :
    1 / 2 < gridPoint (2 * m + 1) ⟨m, by omega⟩ := by
  rw [gridPoint_def, lt_div_iff₀ (by positivity)]; push_cast; linarith

private lemma norm_expected_sub_ode_gt_div {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {m : ℕ} (σ₀ : Fin (2 * m + 1) → S) (s₀ : S) {pVal odeVal c₀ C : ℝ} (hc₀ : 0 < c₀)
    (hp : ProbabilityTheory.jumpSemigroup
      (particleJumpRate (sampleUniRates rUni (2 * m + 1)) (samplePairRates rPair (2 * m + 1))
        (detSampleMatrix G (2 * m + 1))) 1 (fun σ ↦ configIndicator σ ⟨m, by omega⟩ s₀) σ₀ = pVal)
    (hode : ∀ᵐ u ∂unitIocMeasure, u ≤ 1 / 2 →
      (graphonODE rUni rPair G 1 (configStepL2 σ₀) s₀ : ℝ → ℝ) u = odeVal)
    (hgap : c₀ ^ 2 ≤ (pVal - odeVal) ^ 2)
    (hN_gt : 0 < C → 2 * C ^ 2 / c₀ ^ 2 < ((2 * m + 1 : ℕ) : ℝ)) :
    C / ((2 * m + 1 : ℕ) : ℝ) <
      ‖expectedParticleStateL2 (sampleUniRates rUni (2 * m + 1))
        (samplePairRates rPair (2 * m + 1)) (detSampleMatrix G (2 * m + 1)) 1 σ₀ -
        graphonODE rUni rPair G 1 (configStepL2 σ₀)‖ := by
  let N := 2 * m + 1
  let mIdx : Fin N := ⟨m, by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmN_lt : (m : ℝ) / (N : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hNpos zero_lt_two]
    have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by simp [N]
    linarith
  have hae_diff : ∀ᵐ u ∂unitIocMeasure, u ∈ Set.Ioc ((m : ℝ) / (N : ℝ)) (1 / 2) →
      (expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
        (detSampleMatrix G N) 1 σ₀ - graphonODE rUni rPair G 1 (configStepL2 σ₀)) s₀ u =
        pVal - odeVal := by
    have heq := expectedParticleStateL2_eq_stateStepL2
      (sampleUniRates rUni N) (samplePairRates rPair N) (detSampleMatrix G N) 1 σ₀
    filter_upwards [Lp.coeFn_sub (expectedParticleStateL2 (sampleUniRates rUni N)
        (samplePairRates rPair N) (detSampleMatrix G N) 1 σ₀ s₀)
        (graphonODE rUni rPair G 1 (configStepL2 σ₀) s₀),
      coeFn_vecStepL2 (fun k ↦ ProbabilityTheory.jumpSemigroup (particleJumpRate
        (sampleUniRates rUni N) (samplePairRates rPair N) (detSampleMatrix G N)) 1
        (fun σ ↦ configIndicator σ k s₀) σ₀), hode] with u hsub hstep hode_u hu
    have hmem : u ∈ iocCell N mIdx := by
      rw [mem_iocCell]; refine ⟨hu.1, hu.2.trans ?_⟩
      rw [le_div_iff₀ hNpos]
      have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by simp [N]
      have hm1 : ((mIdx.1 + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp [mIdx]
      linarith
    have hE_u : (expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
        (detSampleMatrix G N) 1 σ₀ s₀ : ℝ → ℝ) u = pVal := by
      rw [heq, stateStepL2_apply, hstep, vecStepFun_apply_of_mem _ hmem]; exact hp
    change (expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
      (detSampleMatrix G N) 1 σ₀ s₀ - graphonODE rUni rPair G 1 (configStepL2 σ₀) s₀) u = _
    rw [hsub, Pi.sub_apply, hE_u, hode_u hu.2]
  have hwidth : (1 / 2 : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) := by
    have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by simp [N]
    field_simp [hNpos.ne']; linarith
  have h1 := sq_mul_sub_le_norm_sq_unitIocL2 (by positivity) hmN_lt.le (by norm_num) hae_diff
  rw [hwidth] at h1
  have hsq : c₀ ^ 2 / (2 * (N : ℝ)) ≤ ‖expectedParticleStateL2 (sampleUniRates rUni N)
      (samplePairRates rPair N) (detSampleMatrix G N) 1 σ₀ -
      graphonODE rUni rPair G 1 (configStepL2 σ₀)‖ ^ 2 := by
    calc c₀ ^ 2 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) * c₀ ^ 2 := by ring
      _ ≤ 1 / (2 * (N : ℝ)) * (pVal - odeVal) ^ 2 := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ ≤ _ := h1.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le_norm_state _ s₀) 2)
  by_cases hC : C ≤ 0
  · refine (div_nonpos_of_nonpos_of_nonneg hC hNpos.le).trans_lt ?_
    have hpos : 0 < ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
        (detSampleMatrix G N) 1 σ₀ - graphonODE rUni rPair G 1 (configStepL2 σ₀)‖ ^ 2 :=
      (div_pos (pow_pos hc₀ 2) (mul_pos zero_lt_two hNpos)).trans_le hsq
    exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by rw [← h] at hpos; norm_num at hpos
  · push Not at hC
    have h1' : 2 * C ^ 2 < (N : ℝ) * c₀ ^ 2 := (div_lt_iff₀ (pow_pos hc₀ 2)).mp (hN_gt hC)
    have hlt : (C / (N : ℝ)) ^ 2 < c₀ ^ 2 / (2 * (N : ℝ)) := by
      rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hNpos) (mul_pos zero_lt_two hNpos)]; nlinarith
    exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp (hlt.trans_le hsq)

/-! ### 2. Counterexample 1: Lemma 3 -/

/-- Counterexample on `Fin 16` with constant pairwise rates `C_R = 1`, `rUni = 0`, and a
symmetric `(0, 1]`-valued L-shaped step graphon `G` (`‖|G‖| ≤ 2 / 1000`, `‖G‖_∞ = 1`) showing
that `‖graphonDrift rUni rPair G x - graphonDrift rUni rPair G y‖` exceeds
`2 * (C_R * |S| + 2 * C_R * |S|^2 * kernelL2OpNorm G) * ‖x - y‖` even when `‖x‖ ≤ 1`, `‖y‖ ≤ 1`,
and `|x s u|, |y s u| ≤ 1` a.e. -/
theorem exists_counterexample_lemma3_drift_lipschitz :
    ∃ (C_R : ℝ) (rUni : ℝ → Fin 16 → Fin 16 → ℝ)
      (rPair : ℝ → ℝ → Fin 16 → Fin 16 → Fin 16 → ℝ) (G : ℝ → ℝ → ℝ)
      (x y : GraphonStateL2 (Fin 16)),
      IsBoundedRates C_R rUni rPair ∧
      IsNonnegRates rUni rPair ∧
      IsPiecewiseLipschitzRates trivialIocPartition C_R 0 rUni rPair ∧
      IsGraphon G ∧
      IsWeightGraphon G ∧
      IsSymmKernelOnIoc G ∧
      (∃ P_G : IocPartition 1, IsPiecewiseLipschitzOn P_G 0 G) ∧
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      (∀ s : Fin 16, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1) ∧
      (∀ s : Fin 16, ∀ᵐ u ∂unitIocMeasure, |y s u| ≤ 1) ∧
      2 * (C_R * (Fintype.card (Fin 16) : ℝ) +
        2 * C_R * (Fintype.card (Fin 16) : ℝ) ^ 2 * kernelL2OpNorm G) * ‖x - y‖ <
        ‖graphonDrift rUni rPair G x - graphonDrift rUni rPair G y‖ := by
  let ε : ℝ := (1 : ℝ) / 1000000
  have hε0 : (0 : ℝ) < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  let rUni : ℝ → Fin 16 → Fin 16 → ℝ := fun _ _ _ ↦ 0
  let rPair : ℝ → ℝ → Fin 16 → Fin 16 → Fin 16 → ℝ := fun _ _ _ _ _ ↦ 1
  let G : ℝ → ℝ → ℝ := fun u v ↦ if u ≤ ε ∨ v ≤ ε then 1 else ε
  let x₀Fun : ℝ → ℝ := fun u ↦ if u ≤ ε then 1 else 1 / 4
  let y₀Fun : ℝ → ℝ := fun u ↦ if u ≤ ε then 0 else 1 / 4
  let x₀L2 : UnitIocL2 := mkL2 x₀Fun
    (Measurable.ite measurableSet_Iic measurable_const measurable_const) 1
    fun u ↦ by dsimp [x₀Fun]; split_ifs <;> norm_num
  let y₀L2 : UnitIocL2 := mkL2 y₀Fun
    (Measurable.ite measurableSet_Iic measurable_const measurable_const) 1
    fun u ↦ by dsimp [y₀Fun]; split_ifs <;> norm_num
  let x : GraphonStateL2 (Fin 16) := WithLp.toLp 2 fun s ↦ if s = 0 then x₀L2 else y₀L2
  let y : GraphonStateL2 (Fin 16) := WithLp.toLp 2 fun _ ↦ y₀L2
  have hR_pl : IsPiecewiseLipschitzRates trivialIocPartition 1 0 rUni rPair :=
    isPiecewiseLipschitzRates_const_trivial (fun _ _ ↦ 0) (fun _ _ _ ↦ 1)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ zero_le_one)
      (fun _ _ _ ↦ by norm_num)
  have hR : IsBoundedRates 1 rUni rPair := hR_pl.isBoundedRates
  have hG_pl : IsPiecewiseLipschitzOn (twoCellPartition ε hε0 hε1) 0 G :=
    isPiecewiseLipschitzOn_twoCell_const hε0 hε1 G 1 1 1 ε
      (fun u hu _ _ ↦ by simp [G, hu.2]) (fun u hu _ _ ↦ by simp [G, hu.2])
      (fun _ _ v hv ↦ by simp [G, hv.2])
      (fun u hu v hv ↦ by simp [G, not_le.mpr hu.1, not_le.mpr hv.1])
  have hG : IsGraphon G := ⟨hG_pl.aestronglyMeasurable, fun u _ v _ ↦ by
    dsimp [G]; split_ifs <;> [exact ⟨zero_lt_one, le_rfl⟩; exact ⟨hε0, hε1.le⟩]⟩
  have hx₀_coe : (x₀L2 : ℝ → ℝ) =ᵐ[unitIocMeasure] x₀Fun := coeFn_mkL2 _ _ _ _
  have hy₀_coe : (y₀L2 : ℝ → ℝ) =ᵐ[unitIocMeasure] y₀Fun := coeFn_mkL2 _ _ _ _
  have hx₀_sq : ∫ u, (x₀L2 u) ^ 2 ∂unitIocMeasure = ε + (1 - ε) / 16 := by
    rw [integral_twoIoc_step 1 (1 / 16) hε0.le hε1.le (hx₀_coe.mono fun u hu ↦ by
      rw [hu]; dsimp [x₀Fun]; split_ifs <;> norm_num)]; ring
  have hy₀_sq : ∫ u, (y₀L2 u) ^ 2 ∂unitIocMeasure = (1 - ε) / 16 := by
    rw [integral_twoIoc_step 0 (1 / 16) hε0.le hε1.le (hy₀_coe.mono fun u hu ↦ by
      rw [hu]; dsimp [y₀Fun]; split_ifs <;> norm_num)]; ring
  have hcard15 : (Finset.univ.erase (0 : Fin 16)).card = 15 := by decide
  have hx_norm : ‖x‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [norm_sq_graphonStateL2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 16))]
    have hs : ∀ s ∈ Finset.univ.erase (0 : Fin 16),
        ∫ u, (x s u) ^ 2 ∂unitIocMeasure = (1 - ε) / 16 := fun s hs ↦ by
      change ∫ u, ((if s = 0 then x₀L2 else y₀L2) u) ^ 2 ∂unitIocMeasure = _
      simp [Finset.ne_of_mem_erase hs, hy₀_sq]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, hcard15, nsmul_eq_mul]
    have h0 : x (0 : Fin 16) = x₀L2 := rfl; rw [h0, hx₀_sq]; linarith
  have hy_norm : ‖y‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [norm_sq_graphonStateL2]; change ∑ _ : Fin 16, ∫ u, (y₀L2 u) ^ 2 ∂unitIocMeasure ≤ 1 ^ 2
    rw [hy₀_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  have hxy_norm : ‖x - y‖ = Real.sqrt ε := by
    have hsq : ‖x - y‖ ^ 2 = ε := by
      rw [norm_sq_graphonStateL2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 16))]
      have h0 : ∫ u, ((x - y) 0 u) ^ 2 ∂unitIocMeasure = ε := by
        have hae : (fun u ↦ ((x - y) 0 u) ^ 2) =ᵐ[unitIocMeasure]
            fun u ↦ if u ≤ ε then (1 : ℝ) else 0 := by
          filter_upwards [Lp.coeFn_sub x₀L2 y₀L2, hx₀_coe, hy₀_coe] with u hsub hx0 hy0
          change ((x₀L2 - y₀L2) u) ^ 2 = _; rw [hsub, Pi.sub_apply, hx0, hy0]
          dsimp [x₀Fun, y₀Fun]; split_ifs <;> norm_num
        rw [integral_twoIoc_step 1 0 hε0.le hε1.le hae]; ring
      have hs : ∀ s ∈ Finset.univ.erase (0 : Fin 16),
          ∫ u, ((x - y) s u) ^ 2 ∂unitIocMeasure = 0 := fun s hsm ↦ by
        have hzero : (x - y) s = 0 := by
          change (if s = 0 then x₀L2 else y₀L2) - y₀L2 = 0; simp [Finset.ne_of_mem_erase hsm]
        rw [hzero, integral_congr_ae ((Lp.coeFn_zero ℝ 2 unitIocMeasure).mono fun u hu ↦ by
          change ((0 : UnitIocL2) u) ^ 2 = 0; rw [hu, Pi.zero_apply, zero_pow two_ne_zero]),
          integral_zero]
      rw [h0, Finset.sum_eq_zero hs, add_zero]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hG_op : kernelL2OpNorm G ≤ 2 / 1000 := by
    have hint_sq := integrable_sq_prod_of_isBoundedKernelOnIoc hG.isBoundedKernelOnIoc
    let indε : ℝ → ℝ := (Set.Ioc 0 ε).indicator fun _ ↦ 1
    have hint_ind : Integrable indε unitIocMeasure :=
      (integrable_const 1).indicator measurableSet_Ioc
    have hint_val : ∫ v, indε v ∂unitIocMeasure = ε := by
      rw [integral_indicator_Ioc_unitIocMeasure le_rfl hε0.le hε1.le 1, sub_zero, mul_one]
    have hae_u : ∀ᵐ u ∂unitIocMeasure,
        ∫ v, (G u v) ^ 2 ∂unitIocMeasure ≤ indε u + (ε + ε ^ 2) := by
      filter_upwards [ae_mem_Ioc_unitIocMeasure, hint_sq.prod_right_ae] with u hu hint_v
      have hle : ∫ v, (G u v) ^ 2 ∂unitIocMeasure ≤
          ∫ v, ((indε u + ε ^ 2) + indε v) ∂unitIocMeasure := by
        refine integral_mono_ae hint_v ((integrable_const _).add hint_ind)
          (ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ?_)
        dsimp [indε, G]; by_cases hue : u ≤ ε <;> by_cases hve : v ≤ ε
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu.1, hue⟩),
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv.1, hve⟩)]
          simp only [hue, hve, or_self, ↓reduceIte]; linarith [sq_nonneg ε]
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu.1, hue⟩),
            Set.indicator_of_notMem (s := Set.Ioc 0 ε) (fun h ↦ hve h.2)]
          simp only [hue, true_or, ↓reduceIte]; linarith [sq_nonneg ε]
        · rw [Set.indicator_of_notMem (s := Set.Ioc 0 ε) (fun h ↦ hue h.2),
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv.1, hve⟩)]
          simp only [hve, or_true, ↓reduceIte]; linarith [sq_nonneg ε]
        · rw [Set.indicator_of_notMem (s := Set.Ioc 0 ε) (fun h ↦ hue h.2),
            Set.indicator_of_notMem (s := Set.Ioc 0 ε) (fun h ↦ hve h.2)]
          simp [hue, hve]
      refine hle.trans_eq ?_
      rw [integral_add (integrable_const _) hint_ind, integral_const,
        measureReal_unitIocMeasure_univ, smul_eq_mul, one_mul, hint_val]; ring
    have hhs : ∫ u, ∫ v, (G u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤ (2 / 1000 : ℝ) ^ 2 := by
      calc ∫ u, ∫ v, (G u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure
          ≤ ∫ u, (indε u + (ε + ε ^ 2)) ∂unitIocMeasure :=
            integral_mono_ae hint_sq.integral_prod_left (hint_ind.add (integrable_const _)) hae_u
        _ = 2 * ε + ε ^ 2 := by
            rw [integral_add hint_ind (integrable_const _), hint_val, integral_const,
              measureReal_unitIocMeasure_univ, smul_eq_mul, one_mul]; ring
        _ ≤ (2 / 1000 : ℝ) ^ 2 := by norm_num [ε]
    exact (kernelL2OpNorm_le_sqrt_integral_sq hG.isBoundedKernelOnIoc).trans
      ((Real.sqrt_le_sqrt hhs).trans_eq (Real.sqrt_sq (by norm_num)))
  have hsum_x : ∑ sl : Fin 16, ∫ v, x sl v ∂unitIocMeasure = 4 - 3 * ε := by
    have hx₀_int : ∫ v, x₀L2 v ∂unitIocMeasure = ε + (1 - ε) / 4 := by
      rw [integral_twoIoc_step 1 (1 / 4) hε0.le hε1.le hx₀_coe]; ring
    have hy₀_int : ∫ v, y₀L2 v ∂unitIocMeasure = (1 - ε) / 4 := by
      rw [integral_twoIoc_step 0 (1 / 4) hε0.le hε1.le hy₀_coe]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 16))]
    have hs : ∀ s ∈ Finset.univ.erase (0 : Fin 16), ∫ v, x s v ∂unitIocMeasure = (1 - ε) / 4 :=
      fun s hsm ↦ by
        change ∫ v, (if s = 0 then x₀L2 else y₀L2) v ∂unitIocMeasure = _
        simp [Finset.ne_of_mem_erase hsm, hy₀_int]
    have h0 : x (0 : Fin 16) = x₀L2 := rfl
    rw [h0, hx₀_int, Finset.sum_congr rfl hs, Finset.sum_const, hcard15, nsmul_eq_mul]; ring
  have hdiff_ae : ∀ᵐ u ∂unitIocMeasure, u ∈ Set.Ioc 0 ε →
      (graphonDrift rUni rPair G x - graphonDrift rUni rPair G y) 0 u = -15 * (4 - 3 * ε) := by
    filter_upwards [ae_mem_Ioc_unitIocMeasure,
      Lp.coeFn_sub (graphonDrift rUni rPair G x 0) (graphonDrift rUni rPair G y 0),
      coeFn_graphonDrift hR hG.isBoundedKernelOnIoc x 0,
      coeFn_graphonDrift hR hG.isBoundedKernelOnIoc y 0, hx₀_coe, hy₀_coe]
      with u _ hsub hdx hdy hx0 hy0 hue
    change (graphonDrift rUni rPair G x 0 - graphonDrift rUni rPair G y 0) u = _
    rw [hsub, Pi.sub_apply, hdx, hdy]
    have huni : ∀ (z : GraphonStateL2 (Fin 16)),
        ∑ s' : Fin 16, continuumUniMatrix rUni u 0 s' * z s' u = 0 := fun z ↦
      Finset.sum_eq_zero fun s' _ ↦ by simp [continuumUniMatrix_apply, rUni]
    have hy_sum : ∑ s' : Fin 16, y s' u * ∫ v,
        (∑ sl : Fin 16, continuumPairMatrix rPair u v 0 s' sl * G u v * y sl v)
          ∂unitIocMeasure = 0 :=
      Finset.sum_eq_zero fun s' _ ↦ by
        have hys : y s' = y₀L2 := rfl; rw [hys, hy0]; simp [y₀Fun, hue.2]
    rw [huni x, zero_add, huni y, zero_add, hy_sum, sub_zero,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 16))]
    have hrest : ∑ s' ∈ Finset.univ.erase (0 : Fin 16), x s' u * ∫ v,
        (∑ sl : Fin 16, continuumPairMatrix rPair u v 0 s' sl * G u v * x sl v)
          ∂unitIocMeasure = 0 :=
      Finset.sum_eq_zero fun s' hs' ↦ by
        have hxs : x s' = y₀L2 := by simp [x, Finset.ne_of_mem_erase hs']
        rw [hxs, hy0]; simp [y₀Fun, hue.2]
    have h0 : x (0 : Fin 16) = x₀L2 := rfl
    have hx01 : x₀Fun u = 1 := by simp [x₀Fun, hue.2]
    rw [hrest, add_zero, h0, hx0, hx01, one_mul]
    have hint_eq : (fun v ↦ ∑ sl : Fin 16,
        continuumPairMatrix rPair u v 0 0 sl * G u v * x sl v) =ᵐ[unitIocMeasure]
        fun v ↦ ∑ sl : Fin 16, (-15 : ℝ) * x sl v :=
      ae_mem_Ioc_unitIocMeasure.mono fun v _ ↦ Finset.sum_congr rfl fun sl _ ↦ by
        have hmat : continuumPairMatrix rPair u v 0 0 sl = -15 := by
          simp only [continuumPairMatrix_apply, ↓reduceIte, rPair, Finset.sum_const, nsmul_eq_mul,
            hcard15]; norm_num
        have hG1 : G u v = 1 := by simp [G, hue.2]
        rw [hmat, hG1, mul_one]
    rw [integral_congr_ae hint_eq, integral_finsetSum Finset.univ
      fun sl _ ↦ (integrable_unitIocL2 (x sl)).const_mul (-15)]
    simp_rw [integral_const_mul, ← Finset.mul_sum, hsum_x]
  have hnorm_ge : 59 * Real.sqrt ε ≤
      ‖graphonDrift rUni rPair G x - graphonDrift rUni rPair G y‖ := by
    have h1 := sq_mul_sub_le_norm_sq_unitIocL2 le_rfl hε0.le hε1.le hdiff_ae
    rw [sub_zero] at h1
    have h2 : (59 * Real.sqrt ε) ^ 2 ≤
        ‖(graphonDrift rUni rPair G x - graphonDrift rUni rPair G y) 0‖ ^ 2 := by
      calc (59 * Real.sqrt ε) ^ 2 = ε * 59 ^ 2 := by rw [mul_pow, Real.sq_sqrt hε0.le]; ring
        _ ≤ ε * (-15 * (4 - 3 * ε)) ^ 2 := by norm_num [ε]
        _ ≤ _ := h1
    exact (le_of_sq_le_sq h2 (norm_nonneg _)).trans (norm_coord_le_norm_state _ 0)
  have hx_ae : ∀ s : Fin 16, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1 := fun s ↦ by
    by_cases hs : s = 0
    · subst hs; exact hx₀_coe.mono fun u hu ↦ by
        change |x₀L2 u| ≤ 1; rw [hu]; dsimp [x₀Fun]; split_ifs <;> norm_num
    · exact hy₀_coe.mono fun u hu ↦ by
        have hxs : x s = y₀L2 := by simp [x, hs]
        change |x s u| ≤ 1; rw [hxs, hu]; dsimp [y₀Fun]; split_ifs <;> norm_num
  have hy_ae : ∀ s : Fin 16, ∀ᵐ u ∂unitIocMeasure, |y s u| ≤ 1 := fun s ↦
    hy₀_coe.mono fun u hu ↦ by
      change |y₀L2 u| ≤ 1; rw [hu]; dsimp [y₀Fun]; split_ifs <;> norm_num
  refine ⟨1, rUni, rPair, G, x, y, hR, ((isPiecewiseLipschitzRates_iff _ _ _ _ _).mp hR_pl).2.1,
    hR_pl, hG, hG.isWeightGraphon, fun u _ v _ ↦ by dsimp [G]; simp only [or_comm],
    ⟨twoCellPartition ε hε0 hε1, hG_pl⟩, hx_norm, hy_norm, hx_ae, hy_ae, ?_⟩
  have hcard : (Fintype.card (Fin 16) : ℝ) = 16 := by norm_num
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  rw [hcard, hxy_norm]; nlinarith

/-! ### 3. Counterexample 2: Lemma 8 -/

private lemma ce2_exp_bounds :
    (1 / 3 : ℝ) < Real.exp (-1) ∧ Real.log (2 * 10001 / (1 / 3 : ℝ)) < 16 ∧
      (10001 : ℝ) * Real.exp (-(10001 : ℝ) / 5) < 1 / 3 := by
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (2 : ℝ) ^ (16 : ℕ) < Real.exp 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he2 (by norm_num) (by decide)
    linarith [show (2 * (10001 : ℝ) / (1 / 3 : ℝ)) < (2 : ℝ) ^ (16 : ℕ) by norm_num]
  · have hpow : (30003 : ℝ) < Real.exp ((10001 : ℝ) / 5) :=
      calc (30003 : ℝ) < (2 : ℝ) ^ (20 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (20 : ℕ) := pow_lt_pow_left₀ he2 (by norm_num) (by decide)
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp ((10001 : ℝ) / 5) := Real.exp_le_exp.mpr (by norm_num)
    rw [neg_div, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith

/-- Counterexample on `(0, 1]` with `K = 1`, `P` split at `1 / 2`, `L_B = 0`, `C_B = 1`,
`δ = 1 / 3`, `N = 10001`, and a symmetric `(0, 1]`-valued `2 × 2` block graphon `B` satisfying
`IsLargeEnoughN` and `‖f‖ = 1` for which `∫ |∫ (B - B^N) f|` strictly exceeds
`(2 * L_B + 16 * C_B^2 * K) / N - 16 * C_B^2 * K^2 / N^2`. -/
theorem exists_counterexample_lemma8_discretization_error :
    ∃ (K : ℕ) (P : IocPartition K) (L_B C_B δ : ℝ) (B : ℝ → ℝ → ℝ) (N : ℕ) (f : UnitIocL2),
      0 ≤ L_B ∧ 0 ≤ C_B ∧ IsGraphon B ∧ IsWeightGraphon B ∧ IsSymmKernelOnIoc B ∧
      IsPiecewiseLipschitzOn P L_B B ∧
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B) ∧
      IsLargeEnoughN P L_B B δ N ∧ ‖f‖ ≤ 1 ∧
      (2 * L_B + 16 * C_B ^ 2 * (K : ℝ)) / (N : ℝ) -
          16 * C_B ^ 2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2 <
        ∫ u, |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure|
          ∂unitIocMeasure := by
  let P : IocPartition 1 := twoCellPartition (1 / 2) (by norm_num) (by norm_num)
  let B : ℝ → ℝ → ℝ :=
    fun u v ↦ if (u ≤ 1 / 2 ∧ v ≤ 1 / 2) ∨ (1 / 2 < u ∧ 1 / 2 < v) then 1 else 1 / 100
  let N : ℕ := 10001
  let δ : ℝ := (1 : ℝ) / 3
  have hB_pl : IsPiecewiseLipschitzOn P 0 B :=
    isPiecewiseLipschitzOn_twoCell_const (by norm_num) (by norm_num) B 1 (1 / 100) (1 / 100) 1
      (fun u hu v hv ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inl ⟨hu.2, hv.2⟩) hnot)
      (fun u hu v hv ↦ ite_eq_right_iff.mpr fun h ↦ h.elim (fun a ↦ by linarith [hv.1, a.2])
        (fun a ↦ by linarith [hu.2, a.1]))
      (fun u hu v hv ↦ ite_eq_right_iff.mpr fun h ↦ h.elim (fun a ↦ by linarith [hu.1, a.1])
        (fun a ↦ by linarith [hv.2, a.2]))
      (fun u hu v hv ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inr ⟨hu.1, hv.1⟩) hnot)
  have hB : IsGraphon B := ⟨hB_pl.aestronglyMeasurable, fun u _ v _ ↦ by
    dsimp [B]; split_ifs <;> norm_num⟩
  have hB_bdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ 1 := fun u _ v _ ↦ by
    dsimp [B]; split_ifs <;> norm_num
  have hLarge : IsLargeEnoughN P 0 B δ N := by
    rw [isLargeEnoughN_def]
    have hExp := ce2_exp_bounds
    have hmin : P.minWidth = 1 / 2 := by
      dsimp [P]; rw [twoCellPartition_minWidth]; norm_num
    have hint1 : (101 / 200 : ℝ) ≤ ∫ v, B 1 v ∂unitIocMeasure := by
      have hae : (fun v ↦ B 1 v) =ᵐ[unitIocMeasure]
          fun v ↦ if v ≤ 1 / 2 then (1 / 100 : ℝ) else 1 := ae_of_all _ fun v ↦ by
        dsimp [B]; by_cases hv : v ≤ 1 / 2
        · simp only [hv, ↓reduceIte]; rw [ite_eq_right_iff]; rintro (h | h) <;> linarith
        · simp only [hv, ↓reduceIte]; rw [ite_eq_left_iff]; intro hnot
          exact absurd (Or.inr ⟨by norm_num, lt_of_not_ge hv⟩) hnot
      rw [integral_twoIoc_step (1 / 100) 1 (by norm_num) (by norm_num) hae]; norm_num
    have hbdd_sup : BddAbove ((fun u ↦ ∫ v, B u v ∂unitIocMeasure) '' Set.Ioc (0 : ℝ) 1) := by
      refine ⟨1, fun y ⟨u, _, hy⟩ ↦ ?_⟩
      rw [← hy]
      have hms : MeasurableSet {v : ℝ | (u ≤ 1 / 2 ∧ v ≤ 1 / 2) ∨ (1 / 2 < u ∧ 1 / 2 < v)} :=
        ((MeasurableSet.const (u ≤ 1 / 2)).inter measurableSet_Iic).union
          ((MeasurableSet.const (1 / 2 < u)).inter measurableSet_Ioi)
      have hm : Measurable (fun v ↦ B u v) := measurable_const.ite hms measurable_const
      refine (integral_mono_ae (Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; dsimp [B]; split_ifs <;> norm_num))
        (integrable_const 1) (ae_of_all _ fun v ↦ by
          dsimp [B]; split_ifs <;> norm_num)).trans_eq (by simp)
    have hsup_ge : (101 / 200 : ℝ) ≤
        sSup ((fun u ↦ ∫ v, B u v ∂unitIocMeasure) '' Set.Ioc (0 : ℝ) 1) :=
      hint1.trans (le_csSup hbdd_sup ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)
    refine ⟨by norm_num [N], hExp.1, ?_, ?_, hExp.2.2⟩
    · rw [hmin]; norm_num [N]
    · have hl : Real.log (2 * (N : ℝ) / δ) < 16 := hExp.2.1
      have hN0 : (0 : ℝ) < (N : ℝ) := by norm_num [N]
      have hlog : Real.log (2 * (N : ℝ) / δ) / (N : ℝ) +
          (2 * ((1 : ℕ) : ℝ) + 3 * 0) / (N : ℝ) < 101 / 200 := by
        calc Real.log (2 * (N : ℝ) / δ) / (N : ℝ) + (2 * ((1 : ℕ) : ℝ) + 3 * 0) / (N : ℝ)
            ≤ 16 / (N : ℝ) + 2 / (N : ℝ) := by gcongr; norm_num
          _ < 101 / 200 := by norm_num [N]
      exact hlog.trans_le hsup_ge
  let m : Fin N := ⟨5000, by norm_num [N]⟩
  let fFun : ℝ → ℝ := (iocCell N m).indicator fun _ ↦ Real.sqrt (N : ℝ)
  let f : UnitIocL2 := mkL2 fFun (measurable_const.indicator (measurableSet_iocCell N m))
    (Real.sqrt (N : ℝ)) fun v ↦ by
      dsimp [fFun]; by_cases hv : v ∈ iocCell N m
      · rw [Set.indicator_of_mem hv, abs_of_nonneg (Real.sqrt_nonneg _)]
      · rw [Set.indicator_of_notMem hv, abs_zero]; exact Real.sqrt_nonneg _
  have hf_coe : (f : ℝ → ℝ) =ᵐ[unitIocMeasure] fFun := coeFn_mkL2 _ _ _ _
  have hf_norm : ‖f‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [norm_sq_unitIocL2]
    have hae : (fun v ↦ (f v) ^ 2) =ᵐ[unitIocMeasure]
        (iocCell N m).indicator fun _ ↦ (N : ℝ) := hf_coe.mono fun v hv ↦ by
      change (f v) ^ 2 = _; rw [hv]; dsimp [fFun]; by_cases hvm : v ∈ iocCell N m
      · simp [hvm, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ))]
      · simp [hvm]
    rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_iocCell N m),
      measureReal_iocCell, smul_eq_mul, inv_mul_cancel₀ (by norm_num [N]), one_pow]
  have hinner_val : ∀ u ∈ Set.Ioc (0 : ℝ) (5000 / 10001 : ℝ),
      ∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure =
        99 / (200 * Real.sqrt (N : ℝ)) := fun u hu ↦ by
    rcases exists_mem_iocCell (by norm_num [N] : 0 < N) ⟨hu.1, hu.2.trans (by norm_num)⟩ with
      ⟨k, hk⟩
    have hk_lt : k.1 < 5000 := by
      have h1 : (k.1 : ℝ) / (N : ℝ) < 5000 / 10001 := (mem_iocCell.mp hk).1.trans_le hu.2
      have hk_r : (k.1 : ℝ) < 5000 := by
        have hN2 : (N : ℝ) = 10001 := by norm_num [N]
        rw [hN2] at h1; linarith
      exact Nat.cast_lt.mp hk_r
    have hgk_le : gridPoint N k ≤ 1 / 2 := by
      rw [gridPoint_def]
      have h1 : ((k.1 + 1 : ℕ) : ℝ) ≤ 5000 := by exact_mod_cast hk_lt
      linarith [show (N : ℝ) = 10001 by norm_num [N]]
    have hgm_gt : 1 / 2 < gridPoint N m := by rw [gridPoint_def]; norm_num [m, N]
    have hu_le : u ≤ 1 / 2 := hu.2.trans (by norm_num)
    have hae : (fun v ↦ (B u v - detSampleKernel B N u v) * f v) =ᵐ[unitIocMeasure]
        (Set.Ioc (5000 / 10001 : ℝ) (1 / 2)).indicator
          (fun _ ↦ (99 / 100 : ℝ) * Real.sqrt (N : ℝ)) := by
      filter_upwards [hf_coe] with v hfv
      rw [hfv]; dsimp [fFun]
      by_cases hvm : v ∈ iocCell N m
      · rw [Set.indicator_of_mem hvm, detSampleKernel_apply_of_mem B hk hvm]
        have hdet : B (gridPoint N k) (gridPoint N m) = 1 / 100 := by
          dsimp [B]; rw [ite_eq_right_iff]; rintro (h | h)
          · linarith [hgm_gt, h.2]
          · linarith [hgk_le, h.1]
        rw [mem_iocCell] at hvm
        have hv_gt : (5000 / 10001 : ℝ) < v := hvm.1
        by_cases hv2 : v ≤ 1 / 2
        · have hB1 : B u v = 1 := by
            dsimp [B]; rw [ite_eq_left_iff]; intro hnot; exact absurd (Or.inl ⟨hu_le, hv2⟩) hnot
          rw [hB1, hdet, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv_gt, hv2⟩)]; ring
        · have hB2 : B u v = 1 / 100 := by
            dsimp [B]; rw [ite_eq_right_iff]; rintro (h | h)
            · exact False.elim (hv2 h.2)
            · linarith [hu_le, h.1]
          rw [hB2, hdet, sub_self, zero_mul,
            Set.indicator_of_notMem (s := Set.Ioc (5000 / 10001 : ℝ) (1 / 2)) fun h ↦ hv2 h.2]
      · have hnm : v ∉ Set.Ioc (5000 / 10001 : ℝ) (1 / 2) := fun h ↦
          hvm (mem_iocCell.mpr ⟨h.1, h.2.trans (by norm_num [m, N])⟩)
        rw [Set.indicator_of_notMem hvm, mul_zero, Set.indicator_of_notMem hnm]
    rw [integral_congr_ae hae,
      integral_indicator_Ioc_unitIocMeasure (by norm_num) (by norm_num) (by norm_num) _]
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num [N])).ne'
    field_simp [hsqrt_ne]; rw [hsqN]; norm_num [N]
  have hint_outer : Integrable
      (fun u ↦ |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure|) unitIocMeasure := by
    have hE := hB.isBoundedKernelOnIoc.sub (isBoundedKernelOnIoc_detSampleKernel B N)
    exact ((Lp.memLp (kernelIntegralCLM _ hE f)).integrable one_le_two).abs.congr
      ((coeFn_kernelIntegralCLM _ hE f).mono fun u hu ↦ by simp [hu])
  have hlow : (2475 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      ∫ u, |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure| ∂unitIocMeasure := by
    have hsub_int : (2475 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ)) =
        ∫ _ in Set.Ioc (0 : ℝ) (5000 / 10001),
          (99 / (200 * Real.sqrt (N : ℝ))) ∂unitIocMeasure := by
      rw [setIntegral_const, smul_eq_mul,
        measureReal_unitIocMeasure_Ioc le_rfl (by norm_num) (by norm_num)]; norm_num [N]; ring
    have hcongr : ∫ _ in Set.Ioc (0 : ℝ) (5000 / 10001),
          (99 / (200 * Real.sqrt (N : ℝ))) ∂unitIocMeasure =
        ∫ u in Set.Ioc (0 : ℝ) (5000 / 10001),
          |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure| ∂unitIocMeasure :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [hinner_val u hu, abs_of_nonneg (by positivity)]
    rw [hsub_int, hcongr]
    exact setIntegral_le_integral hint_outer (ae_of_all _ fun u ↦ abs_nonneg _)
  have hgt : (16 : ℝ) / (N : ℝ) < (2475 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by norm_num [N]
    have h2475 : 16 * Real.sqrt (N : ℝ) < 2475 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp (by
      rw [mul_pow, Real.sq_sqrt hNpos.le]; norm_num [N])
    rw [div_lt_div_iff₀ hNpos (mul_pos hNpos (Real.sqrt_pos.mpr hNpos))]; nlinarith
  refine ⟨1, P, 0, 1, δ, B, N, f, le_rfl, zero_le_one, hB, hB.isWeightGraphon,
    fun u _ v _ ↦ by dsimp [B]; simp only [and_comm], hB_pl, hB_bdd, hLarge, hf_norm, ?_⟩
  have hRHS : (2 * 0 + 16 * 1 ^ 2 * ((1 : ℕ) : ℝ)) / (N : ℝ) -
      16 * 1 ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2 < (16 : ℝ) / (N : ℝ) := by norm_num [N]
  exact hRHS.trans (hgt.trans_le hlow)

/-! ### 4. Counterexample 3: Theorem 1 & Corollary 1 with Unaligned `K_R = 1` -/

private lemma ce3_rates_pl :
    let P_R := twoCellPartition (1 / 2) (by norm_num) (by norm_num)
    let rUni : ℝ → Bool → Bool → ℝ :=
      fun u s s' ↦ if s = false ∧ s' = true ∧ 1 / 2 < u then 1 else 0
    let rPair : ℝ → ℝ → Bool → Bool → Bool → ℝ := fun _ _ _ _ _ ↦ 0
    IsPiecewiseLipschitzRates P_R 1 0 rUni rPair := by
  intro P_R rUni rPair
  rw [isPiecewiseLipschitzRates_iff, isNonnegRates_iff]
  refine ⟨zero_le_one, ⟨fun _ _ _ u _ ↦ by dsimp [rUni]; split_ifs <;> norm_num,
    fun _ _ _ _ _ _ _ _ ↦ le_rfl⟩,
    fun _ _ u _ ↦ by dsimp [rUni]; split_ifs <;> norm_num,
    fun _ _ _ _ _ _ _ ↦ by norm_num [rPair], fun s s' ↦ ⟨le_rfl, fun i u hu u' hu' ↦ ?_⟩,
    fun _ _ _ ↦ ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ ↦ by simp [rPair]⟩⟩
  rw [IocPartition.cell_def] at hu hu'
  match i with
  | ⟨0, _⟩ =>
    have hu1 : ¬ (1 / 2 < u) := not_lt.mpr hu.2
    have hu2 : ¬ (1 / 2 < u') := not_lt.mpr hu'.2
    have heq : rUni u s s' = rUni u' s s' := by
      have h1 : (if s = false ∧ s' = true ∧ 1 / 2 < u then (1 : ℝ) else 0) = 0 := by
        rw [ite_eq_right_iff]; rintro ⟨_, _, h⟩; exact absurd h hu1
      have h2 : (if s = false ∧ s' = true ∧ 1 / 2 < u' then (1 : ℝ) else 0) = 0 := by
        rw [ite_eq_right_iff]; rintro ⟨_, _, h⟩; exact absurd h hu2
      change (if s = false ∧ s' = true ∧ 1 / 2 < u then (1 : ℝ) else 0) =
        (if s = false ∧ s' = true ∧ 1 / 2 < u' then 1 else 0)
      rw [h1, h2]
    change |rUni u s s' - rUni u' s s'| ≤ 0 * |u - u'|
    rw [heq, sub_self, abs_zero, zero_mul]
  | ⟨1, _⟩ =>
    have hu1 : 1 / 2 < u := hu.1
    have hu2 : 1 / 2 < u' := hu'.1
    have heq : rUni u s s' = rUni u' s s' := by
      dsimp [rUni]; simp only [hu1, hu2, and_true]
    change |rUni u s s' - rUni u' s s'| ≤ 0 * |u - u'|
    rw [heq, sub_self, abs_zero, zero_mul]

private lemma ce3_ode_solution (N : ℕ) (hN : 0 < N) :
    let rUni : ℝ → Bool → Bool → ℝ :=
      fun u s s' ↦ if s = false ∧ s' = true ∧ 1 / 2 < u then 1 else 0
    let rPair : ℝ → ℝ → Bool → Bool → Bool → ℝ := fun _ _ _ _ _ ↦ 0
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let σ₀ : Fin N → Bool := fun _ ↦ false
    ∀ᵐ u ∂unitIocMeasure, u ≤ 1 / 2 →
      (graphonODE rUni rPair G 1 (configStepL2 σ₀) false : ℝ → ℝ) u = 1 := by
  intro rUni rPair G σ₀
  have hR_pl := ce3_rates_pl
  have hG : IsWeightGraphon G := ⟨aestronglyMeasurable_const, fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  let e1 : UnitIocL2 := mkL2 (fun _ ↦ 1) measurable_const 1 fun _ ↦ by norm_num
  let eGt : UnitIocL2 := iocIndL2 (1 / 2) 1
  let x₀ : GraphonStateL2 Bool := WithLp.toLp 2 fun s ↦ if s then 0 else e1
  let v : GraphonStateL2 Bool := WithLp.toLp 2 fun s ↦ if s then eGt else -eGt
  let γ : ℝ → GraphonStateL2 Bool := fun t ↦ x₀ + (1 - Real.exp (-t)) • v
  have hγ_coe (τ : ℝ) (s : Bool) : (γ τ s : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦
      if s then (if 1 / 2 < u then 1 - Real.exp (-τ) else 0)
      else (if 1 / 2 < u then Real.exp (-τ) else 1) := by
    cases s
    · have heq : γ τ false = (1 : ℝ) • e1 + (-(1 - Real.exp (-τ))) • eGt := by
        simp only [γ, x₀, v, PiLp.add_apply, PiLp.smul_apply, Bool.false_eq_true, ite_false]; module
      rw [heq]
      filter_upwards [ae_mem_Ioc_unitIocMeasure, Lp.coeFn_add ((1 : ℝ) • e1)
          ((-(1 - Real.exp (-τ))) • eGt), Lp.coeFn_smul (1 : ℝ) e1,
        Lp.coeFn_smul (-(1 - Real.exp (-τ))) eGt, coeFn_mkL2 (fun _ ↦ (1 : ℝ)) measurable_const 1
          (fun _ ↦ by norm_num),
        coeFn_iocIndL2 (1 / 2) 1] with u hu hadd hs1 hs2 he1 hgt
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        he1, hgt]
      by_cases h12 : 1 / 2 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h12, hu.2⟩)]
        simp only [Bool.false_eq_true, ite_false, h12, ite_true]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioc (1 / 2) 1) (fun h ↦ h12 h.1)]
        simp only [Bool.false_eq_true, ite_false, h12, mul_zero, add_zero, mul_one]
    · have heq : γ τ true = (1 - Real.exp (-τ)) • eGt := by simp [γ, x₀, v]
      rw [heq]
      filter_upwards [ae_mem_Ioc_unitIocMeasure, Lp.coeFn_smul (1 - Real.exp (-τ)) eGt,
        coeFn_iocIndL2 (1 / 2) 1] with u hu hsm hgt
      rw [hsm, Pi.smul_apply, smul_eq_mul, hgt]
      by_cases h12 : 1 / 2 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h12, hu.2⟩)]
        simp only [ite_true, h12, mul_one]
      · rw [Set.indicator_of_notMem (s := Set.Ioc (1 / 2) 1) (fun h ↦ h12 h.1)]
        simp only [ite_true, h12, ite_false, mul_zero]
  have hx₀_eq : configStepL2 σ₀ = x₀ := by
    ext s : 1; rw [Lp.ext_iff, configStepL2_apply]
    filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_vecStepL2 (fun k ↦ configIndicator σ₀ k s),
      coeFn_mkL2 (fun _ ↦ (1 : ℝ)) measurable_const 1 (fun _ ↦ by norm_num),
      Lp.coeFn_zero ℝ 2 unitIocMeasure] with u hu hstep he1 hz
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
    rw [hstep, vecStepFun_apply_of_mem _ hk]
    cases s
    · simp only [configIndicator_apply, σ₀, ↓reduceIte, x₀, Bool.false_eq_true]
      exact he1.symm
    · simp only [configIndicator_apply, σ₀, Bool.false_eq_true, ↓reduceIte, x₀]
      exact hz.symm
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    (continuous_const.add ((continuous_const.sub (Real.continuous_exp.comp
      continuous_neg)).smul continuous_const)).continuousOn
  have hγ_norm : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖γ τ‖ ≤ 2 := fun τ hτ ↦ by
    have he0 : 0 ≤ Real.exp (-τ) := (Real.exp_pos _).le
    have he1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
    refine le_of_sq_le_sq ?_ zero_le_two
    rw [norm_sq_graphonStateL2, Fintype.sum_bool]
    have hint_s (s : Bool) : ∫ u, (γ τ s u) ^ 2 ∂unitIocMeasure ≤ 1 :=
      (integral_mono_ae ((Lp.memLp (γ τ s)).integrable_sq) (integrable_const 1)
        ((hγ_coe τ s).mono fun u hu ↦ by
          change (γ τ s u) ^ 2 ≤ 1; rw [hu]
          cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
            split_ifs <;> nlinarith)).trans_eq (by simp)
    linarith [hint_s true, hint_s false]
  have hdrift : ∀ τ : ℝ, graphonDrift rUni rPair G (γ τ) = Real.exp (-τ) • v := fun τ ↦ by
    ext s : 1; rw [Lp.ext_iff]
    filter_upwards [ae_mem_Ioc_unitIocMeasure,
      coeFn_graphonDrift hR_pl.isBoundedRates hG.isBoundedKernelOnIoc (γ τ) s,
      Lp.coeFn_smul (Real.exp (-τ)) (v s), coeFn_iocIndL2 (1 / 2) 1,
      Lp.coeFn_neg eGt, hγ_coe τ false] with u hu hd hsm hgt hneg hgf
    have hpair0 : ∑ s' : Bool, (γ τ s' u) * ∫ v_1,
        (∑ sl : Bool, continuumPairMatrix rPair u v_1 s s' sl * G u v_1 * γ τ sl v_1)
          ∂unitIocMeasure = 0 := Finset.sum_eq_zero fun s' _ ↦ by
      have h0 : (fun v_1 ↦ ∑ sl : Bool,
          continuumPairMatrix rPair u v_1 s s' sl * G u v_1 * γ τ sl v_1) = fun _ ↦ 0 := by
        ext v_1; exact Finset.sum_eq_zero fun sl _ ↦ by simp [continuumPairMatrix_apply, rPair]
      rw [h0, integral_zero, mul_zero]
    change _ = ((Real.exp (-τ) • v) s : UnitIocL2) u
    rw [hd, hpair0, add_zero, Fintype.sum_bool, PiLp.smul_apply, hsm, Pi.smul_apply, smul_eq_mul,
      hgf]
    have hmat_tf : continuumUniMatrix rUni u true false = if 1 / 2 < u then 1 else 0 := by
      rw [continuumUniMatrix_apply]; simp [rUni]
    have hmat_tt : continuumUniMatrix rUni u true true = 0 := by
      rw [continuumUniMatrix_apply]; simp only [↓reduceIte,
        show (Finset.univ : Finset Bool).erase true = {false} by decide, Finset.sum_singleton]
      simp [rUni]
    have hmat_ff : continuumUniMatrix rUni u false false = if 1 / 2 < u then -1 else 0 := by
      rw [continuumUniMatrix_apply]; simp only [↓reduceIte,
        show (Finset.univ : Finset Bool).erase false = {true} by decide, Finset.sum_singleton]
      dsimp [rUni]; by_cases h : (2 : ℝ)⁻¹ < u <;> simp [h, one_div]
    have hmat_ft : continuumUniMatrix rUni u false true = 0 := by
      rw [continuumUniMatrix_apply]; simp [rUni]
    cases s
    · have h0 : (v false : ℝ → ℝ) u = -eGt u := by
        change (-eGt : UnitIocL2) u = _; rw [hneg, Pi.neg_apply]
      rw [h0, hgt, hmat_ft, hmat_ff, zero_mul, zero_add]
      by_cases h12 : 1 / 2 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h12, hu.2⟩)]
        simp only [Bool.false_eq_true, ite_false, h12, ite_true]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioc (1 / 2) 1) (fun h ↦ h12 h.1)]
        simp only [h12, ite_false, zero_mul, mul_zero, neg_zero]
    · have h0 : (v true : ℝ → ℝ) u = eGt u := rfl
      rw [h0, hgt, hmat_tt, hmat_tf, zero_mul, zero_add]
      by_cases h12 : 1 / 2 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h12, hu.2⟩)]
        simp only [Bool.false_eq_true, ite_false, h12, ite_true]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioc (1 / 2) 1) (fun h ↦ h12 h.1)]
        simp only [h12, ite_false, zero_mul, mul_zero]
  have hγ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ t = x₀ + ∫ τ in (0 : ℝ)..t, graphonDrift rUni rPair G (γ τ) := fun t _ ↦ by
    simp_rw [hdrift, intervalIntegral.integral_smul_const]
    have hftc : ∫ τ in (0 : ℝ)..t, Real.exp (-τ) = 1 - Real.exp (-t) := by
      have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-τ)) τ := fun τ _ ↦
        (((hasDerivAt_id τ).neg.exp).neg).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)]
      simp; ring
    rw [hftc]
  have hsol : γ 1 = graphonODE rUni rPair G 1 (configStepL2 σ₀) := by
    rw [hx₀_eq]
    exact eq_graphonODE_of_integral rUni rPair G zero_le_one hγ_cont hγ_norm hγ_int
      ⟨zero_le_one, le_rfl⟩
  rw [← hsol]
  refine (hγ_coe 1 false).mono fun u hu hle ↦ ?_
  have h12 : ¬ (1 / 2 < u) := not_lt.mpr hle
  rw [hu]; simp only [Bool.false_eq_true, ite_false, h12, ite_false]

/-- Fixed `S = Bool`, `G ≡ 1`, and unaligned `K_R = 1` piecewise Lipschitz rates (`P_R` split at
`1 / 2`) for which deterministic graphon sampling has `kernelL2OpNorm (G - G^N) = 0`, yet for
every `C_A, C_B : ℝ` there exists an odd `N` with
`C_A / N + C_B * kernelL2OpNorm (G - G^N) < ‖expectedParticleStateL2 ... 1 σ₀ - graphonODE ...‖`. -/
theorem exists_counterexample_theorem1_unaligned_rate :
    ∃ (P_R : IocPartition 1) (rUni : ℝ → Bool → Bool → ℝ)
      (rPair : ℝ → ℝ → Bool → Bool → Bool → ℝ) (G : ℝ → ℝ → ℝ),
      IsGraphon G ∧
      IsWeightGraphon G ∧
      IsSymmKernelOnIoc G ∧
      IsPiecewiseLipschitzOn trivialIocPartition 0 G ∧
      IsPiecewiseLipschitzRates P_R 1 0 rUni rPair ∧
      ∀ C_A C_B : ℝ, ∃ (N : ℕ) (σ₀ : Fin N → Bool),
        0 < N ∧
        kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (detSampleMatrix G N) u v) = 0 ∧
        C_A / (N : ℝ) +
            C_B * kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (detSampleMatrix G N) u v) <
          ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
              (detSampleMatrix G N) 1 σ₀ -
            graphonODE rUni rPair G 1 (configStepL2 σ₀)‖ := by
  let P_R : IocPartition 1 := twoCellPartition (1 / 2) (by norm_num) (by norm_num)
  let rUni : ℝ → Bool → Bool → ℝ :=
    fun u s s' ↦ if s = false ∧ s' = true ∧ 1 / 2 < u then 1 else 0
  let rPair : ℝ → ℝ → Bool → Bool → Bool → ℝ := fun _ _ _ _ _ ↦ 0
  let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hG_pl : IsPiecewiseLipschitzOn trivialIocPartition 0 G :=
    ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ ↦ by simp [G]⟩
  have hG : IsGraphon G := ⟨hG_pl.aestronglyMeasurable, fun _ _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩⟩
  refine ⟨P_R, rUni, rPair, G, hG, hG.isWeightGraphon, fun _ _ _ _ ↦ rfl, hG_pl,
    ce3_rates_pl, ?_⟩
  intro C_A _
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (max C_A 0 + 1) ^ 2)
  let N : ℕ := 2 * m + 1
  have hN : 0 < N := by omega
  let σ₀ : Fin N → Bool := fun _ ↦ false
  let GN := detSampleMatrix G N
  have hGN_err : kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) = 0 := by
    have hle := kernelL2OpNorm_sub_detSampleKernel_le_of_gridAligned hG_pl hN
      (isGridAlignedPartition_trivialIocPartition N)
    norm_num at hle; exact le_antisymm hle (kernelL2OpNorm_nonneg _)
  let mIdx : Fin N := ⟨m, by omega⟩
  let q := particleJumpRate (sampleUniRates rUni N) (samplePairRates rPair N) GN
  let g : (Fin N → Bool) → ℝ := fun σ ↦ configIndicator σ mIdx false
  have hg_gen : ∀ σ : Fin N → Bool, ProbabilityTheory.jumpGenerator q g σ = -1 * g σ := fun σ ↦ by
    rw [jumpGenerator_particleJumpRate, Finset.sum_eq_single mIdx]
    · have hgp : 1 / 2 < gridPoint N mIdx := half_lt_gridPoint_mid m
      simp only [Fintype.sum_bool]
      cases hsm : σ mIdx
      · have hupd : Function.update σ mIdx false = σ := by
          ext k; by_cases hk : k = mIdx <;> simp [hk, hsm]
        have hgp' : 2⁻¹ < gridPoint N mIdx := by linarith
        simp [g, discreteTransitionRate_def, sampleUniRates_apply, samplePairRates_apply, rUni,
          rPair, hgp', hsm, hupd]
      · simp [g, discreteTransitionRate_def, sampleUniRates_apply, samplePairRates_apply, rUni,
          rPair, hsm]
    · intro k _ hk
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
      have hsame : g (Function.update σ k s') = g σ := by
        dsimp [g]; simp [configIndicator_apply, hk.symm]
      rw [hsame, sub_self, mul_zero]
    · intro hm_univ; exact absurd (Finset.mem_univ mIdx) hm_univ
  have hprob : ProbabilityTheory.jumpSemigroup q 1 g σ₀ = Real.exp (-1) := by
    rw [jumpSemigroup_eq_exp_mul_of_jumpGenerator_eq q g 1 hg_gen σ₀ 1]; simp [g, σ₀]
  have he_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) zero_lt_two]
    linarith [Real.exp_one_gt_d9]
  refine ⟨N, σ₀, hN, hGN_err, ?_⟩
  rw [hGN_err, mul_zero, add_zero]
  exact norm_expected_sub_ode_gt_div rUni rPair G σ₀ false (c₀ := 1 / 2) (C := C_A) (by norm_num)
    hprob (ce3_ode_solution N hN) (by nlinarith) fun _ ↦ by
      have hmax : C_A ^ 2 < (max C_A 0 + 1) ^ 2 := by nlinarith [le_max_left C_A 0]
      have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
      have heq : 2 * C_A ^ 2 / (1 / 2 : ℝ) ^ 2 = 8 * C_A ^ 2 := by ring
      linarith

/-! ### 5. Counterexample 4: Corollary 1 with Globally Constant `K_R = 0` and Unaligned `K_G = 1` -/

private lemma ce4_setup :
    let P_G := twoCellPartition (1 / 2) (by norm_num) (by norm_num)
    let rUni : ℝ → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
    let rPair : ℝ → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun _ _ s s' sl ↦ if s = 0 ∧ s' = 1 ∧ sl = 2 then 1 else 0
    let G : ℝ → ℝ → ℝ := fun u v ↦ if 1 / 2 < u ∧ 1 / 2 < v then 1 else 1 / 10
    IsPiecewiseLipschitzOn P_G 0 G ∧ IsGraphon G ∧
      IsPiecewiseLipschitzRates trivialIocPartition 1 0 rUni rPair := by
  intro P_G rUni rPair G
  have hG_pl : IsPiecewiseLipschitzOn P_G 0 G :=
    isPiecewiseLipschitzOn_twoCell_const (by norm_num) (by norm_num) G (1 / 10) (1 / 10) (1 / 10) 1
      (fun u hu _ _ ↦ by
        dsimp [G]; rw [ite_eq_right_iff]; intro h; exact absurd h.1 (not_lt.mpr hu.2))
      (fun u hu _ _ ↦ by
        dsimp [G]; rw [ite_eq_right_iff]; intro h; exact absurd h.1 (not_lt.mpr hu.2))
      (fun _ _ v hv ↦ by
        dsimp [G]; rw [ite_eq_right_iff]; intro h; exact absurd h.2 (not_lt.mpr hv.2))
      (fun u hu v hv ↦ by
        dsimp [G]; rw [ite_eq_left_iff]; intro hnot; exact absurd ⟨hu.1, hv.1⟩ hnot)
  have hG : IsGraphon G := ⟨hG_pl.aestronglyMeasurable, fun u _ v _ ↦ by
    dsimp [G]; split_ifs <;> norm_num⟩
  have hR_pl : IsPiecewiseLipschitzRates trivialIocPartition 1 0 rUni rPair :=
    isPiecewiseLipschitzRates_const_trivial (fun _ _ ↦ 0)
      (fun s s' sl ↦ if s = 0 ∧ s' = 1 ∧ sl = 2 then 1 else 0)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
      (fun s s' sl _ ↦ by split_ifs <;> norm_num) (fun s s' sl ↦ by split_ifs <;> norm_num)
  exact ⟨hG_pl, hG, hR_pl⟩

private lemma ce4_ode_solution (m : ℕ) (hm : 1 ≤ m) :
    let rUni : ℝ → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
    let rPair : ℝ → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun _ _ s s' sl ↦ if s = 0 ∧ s' = 1 ∧ sl = 2 then 1 else 0
    let G : ℝ → ℝ → ℝ := fun u v ↦ if 1 / 2 < u ∧ 1 / 2 < v then 1 else 1 / 10
    let N : ℕ := 2 * m + 1
    let σ₀ : Fin N → Fin 3 := fun k ↦ if k.1 ≤ m then 0 else 2
    ∀ᵐ u ∂unitIocMeasure, u ≤ 1 / 2 →
      (graphonODE rUni rPair G 1 (configStepL2 σ₀) 0 : ℝ → ℝ) u =
        Real.exp (-((m : ℝ) / (10 * (N : ℝ)))) := by
  intro rUni rPair G N σ₀
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p : ℝ := ((m + 1 : ℕ) : ℝ) / (N : ℝ)
  have hp_half : 1 / 2 < p := by
    rw [div_lt_div_iff₀ zero_lt_two hNpos]
    have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hp_lt_one : p < 1 := by rw [div_lt_one hNpos]; exact_mod_cast (by omega : m + 1 < 2 * m + 1)
  let α₁ : ℝ := (m : ℝ) / (10 * (N : ℝ))
  let α₂ : ℝ := (m : ℝ) / (N : ℝ)
  have h1_sub_p : 1 - p = α₂ := by
    have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
    dsimp [p, α₂]; field_simp [hNpos.ne']; linarith
  have hSetup := ce4_setup
  let ind₁ := iocIndL2 0 (1 / 2)
  let ind₂ := iocIndL2 (1 / 2) p
  let ind₃ := iocIndL2 p 1
  let w₁ : GraphonStateL2 (Fin 3) :=
    WithLp.toLp 2 fun s ↦ if s = 0 then ind₁ else if s = 1 then -ind₁ else 0
  let w₂ : GraphonStateL2 (Fin 3) :=
    WithLp.toLp 2 fun s ↦ if s = 0 then ind₂ else if s = 1 then -ind₂ else 0
  let c₀ : GraphonStateL2 (Fin 3) :=
    WithLp.toLp 2 fun s ↦ if s = 1 then ind₁ + ind₂ else if s = 2 then ind₃ else 0
  let γ : ℝ → GraphonStateL2 (Fin 3) := fun t ↦
    c₀ + Real.exp (-α₁ * t) • w₁ + Real.exp (-α₂ * t) • w₂
  have hγ_coe (τ : ℝ) (s : Fin 3) : (γ τ s : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦
      if s = 0 then (if u ≤ 1 / 2 then Real.exp (-α₁ * τ) else
        if u ≤ p then Real.exp (-α₂ * τ) else 0)
      else if s = 1 then (if u ≤ 1 / 2 then 1 - Real.exp (-α₁ * τ) else
        if u ≤ p then 1 - Real.exp (-α₂ * τ) else 0)
      else if p < u then 1 else 0 := by
    fin_cases s
    · have heq : γ τ (0 : Fin 3) = Real.exp (-α₁ * τ) • ind₁ + Real.exp (-α₂ * τ) • ind₂ := by
        simp [γ, c₀, w₁, w₂]
      change ((γ τ (0 : Fin 3) : UnitIocL2) : ℝ → ℝ) =ᵐ[unitIocMeasure] _
      rw [heq]
      refine (coeFn_halfPartComb (p := p) (Real.exp (-α₁ * τ)) (Real.exp (-α₂ * τ))).mono
        fun u hu ↦ ?_
      rw [hu]; simp
    · have heq : γ τ (1 : Fin 3) =
          (1 - Real.exp (-α₁ * τ)) • ind₁ + (1 - Real.exp (-α₂ * τ)) • ind₂ := by
        simp only [γ, c₀, w₁, w₂, PiLp.add_apply, PiLp.smul_apply, Fin.isValue, Fin.reduceEq,
          ite_true, ite_false]; module
      change ((γ τ (1 : Fin 3) : UnitIocL2) : ℝ → ℝ) =ᵐ[unitIocMeasure] _
      rw [heq]
      refine (coeFn_halfPartComb (p := p) (1 - Real.exp (-α₁ * τ))
        (1 - Real.exp (-α₂ * τ))).mono fun u hu ↦ ?_
      rw [hu]; simp
    · have heq : γ τ (2 : Fin 3) = ind₃ := by simp [γ, c₀, w₁, w₂]
      filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_iocIndL2 p 1] with u hu hi3
      change (γ τ (2 : Fin 3) : ℝ → ℝ) u = _
      rw [heq, hi3]; by_cases h2 : p < u
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h2, hu.2⟩)]; simp [h2]
      · rw [Set.indicator_of_notMem (s := Set.Ioc p 1) (fun h ↦ h2 h.1)]; simp [h2]
  have hγ0_eq : configStepL2 σ₀ = γ 0 := by
    ext s : 1; rw [Lp.ext_iff, configStepL2_apply]
    filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_vecStepL2 (fun k ↦ configIndicator σ₀ k s),
      hγ_coe 0 s] with u hu hstep hgs
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
    have hmem_p : k.1 ≤ m ↔ u ≤ p := by
      rw [mem_iocCell] at hk
      refine ⟨fun hkm ↦ hk.2.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_succ hkm) hNpos.le), fun hup ↦ ?_⟩
      by_contra hgt; push Not at hgt
      have hp_le : p ≤ (k.1 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hgt)
        hNpos.le
      linarith [hk.1]
    rw [hstep, vecStepFun_apply_of_mem _ hk, hgs]
    have hs_cas : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> decide
    rcases hs_cas with rfl | rfl | rfl
    · by_cases hkm : k.1 ≤ m
      · have hup : u ≤ p := hmem_p.mp hkm
        have hσ0 : σ₀ k = 0 := ite_eq_left_iff.mpr fun hnot ↦ absurd hkm hnot
        simp only [Fin.isValue, mul_zero, Real.exp_zero, configIndicator_apply, hσ0, ↓reduceIte]
        by_cases hu12 : u ≤ 1 / 2
        · simp only [hu12, ↓reduceIte]
        · simp only [hu12, hup, ↓reduceIte]
      · have hpu : p < u := lt_of_not_ge (fun h ↦ hkm (hmem_p.mpr h))
        have hnp : ¬ (u ≤ p) := not_le.mpr hpu
        have h12 : ¬ (u ≤ 1 / 2) := not_le.mpr (hp_half.trans hpu)
        have hσ2 : σ₀ k = 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hkm
        simp only [Fin.isValue, configIndicator_apply, hσ2, ↓reduceIte, Fin.reduceEq, h12, hnp]
    · by_cases hkm : k.1 ≤ m
      · have hup : u ≤ p := hmem_p.mp hkm
        have hσ0 : σ₀ k = 0 := ite_eq_left_iff.mpr fun hnot ↦ absurd hkm hnot
        simp only [Fin.isValue, mul_zero, Real.exp_zero, sub_self, configIndicator_apply, hσ0,
          Fin.reduceEq, ↓reduceIte]
        by_cases hu12 : u ≤ 1 / 2
        · simp only [hu12, ↓reduceIte]
        · simp only [hu12, hup, ↓reduceIte]
      · have hpu : p < u := lt_of_not_ge (fun h ↦ hkm (hmem_p.mpr h))
        have hnp : ¬ (u ≤ p) := not_le.mpr hpu
        have h12 : ¬ (u ≤ 1 / 2) := not_le.mpr (hp_half.trans hpu)
        have hσ2 : σ₀ k = 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hkm
        simp only [Fin.isValue, configIndicator_apply, hσ2, Fin.reduceEq, ↓reduceIte, h12, hnp]
    · by_cases hkm : k.1 ≤ m
      · have hup : u ≤ p := hmem_p.mp hkm
        have hσ0 : σ₀ k = 0 := ite_eq_left_iff.mpr fun hnot ↦ absurd hkm hnot
        simp only [Fin.isValue, Fin.reduceEq, configIndicator_apply, hσ0, ↓reduceIte,
          not_lt.mpr hup]
      · have hpu : p < u := lt_of_not_ge (fun h ↦ hkm (hmem_p.mpr h))
        have hσ2 : σ₀ k = 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hkm
        simp only [Fin.isValue, Fin.reduceEq, configIndicator_apply, hσ2, hpu, ↓reduceIte]
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    ((continuous_const.add ((Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).smul continuous_const)).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        continuous_const)).continuousOn
  have hγ_norm : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖γ τ‖ ≤ 2 := fun τ hτ ↦ by
    have he1_nn : 0 ≤ Real.exp (-α₁ * τ) := (Real.exp_pos _).le
    have he1_le : Real.exp (-α₁ * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hτ.1)
    have he2_nn : 0 ≤ Real.exp (-α₂ * τ) := (Real.exp_pos _).le
    have he2_le : Real.exp (-α₂ * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hτ.1)
    refine le_of_sq_le_sq ?_ zero_le_two
    rw [norm_sq_graphonStateL2, Fin.sum_univ_three]
    have hint_s (s : Fin 3) : ∫ u, (γ τ s u) ^ 2 ∂unitIocMeasure ≤ 1 := by
      refine (integral_mono_ae ((Lp.memLp (γ τ s)).integrable_sq) (integrable_const 1)
        ((hγ_coe τ s).mono fun u hu ↦ ?_)).trans_eq (by simp)
      change (γ τ s u) ^ 2 ≤ 1; rw [hu]
      fin_cases s <;> simp only [Fin.isValue] <;> split_ifs <;> nlinarith
    linarith [hint_s 0, hint_s 1, hint_s 2]
  have hdrift : ∀ τ : ℝ, graphonDrift rUni rPair G (γ τ) =
      (-α₁ * Real.exp (-α₁ * τ)) • w₁ + (-α₂ * Real.exp (-α₂ * τ)) • w₂ := fun τ ↦ by
    ext s : 1; rw [Lp.ext_iff]
    let rhs : UnitIocL2 := ((-α₁ * Real.exp (-α₁ * τ)) • w₁ +
      (-α₂ * Real.exp (-α₂ * τ)) • w₂) s
    have hrhs_coe : (rhs : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦
        if s = 0 then (if u ≤ 1 / 2 then -α₁ * Real.exp (-α₁ * τ) else
          if u ≤ p then -α₂ * Real.exp (-α₂ * τ) else 0)
        else if s = 1 then (if u ≤ 1 / 2 then α₁ * Real.exp (-α₁ * τ) else
          if u ≤ p then α₂ * Real.exp (-α₂ * τ) else 0)
        else 0 := by
      fin_cases s
      · have heq : rhs = (-α₁ * Real.exp (-α₁ * τ)) • ind₁ +
            (-α₂ * Real.exp (-α₂ * τ)) • ind₂ := by simp [rhs, w₁, w₂]
        rw [heq]
        refine (coeFn_halfPartComb (p := p) (-α₁ * Real.exp (-α₁ * τ))
          (-α₂ * Real.exp (-α₂ * τ))).mono fun u hu ↦ ?_
        rw [hu]; simp
      · have heq : rhs = (α₁ * Real.exp (-α₁ * τ)) • ind₁ +
            (α₂ * Real.exp (-α₂ * τ)) • ind₂ := by
          have hw1 : w₁ (1 : Fin 3) = -ind₁ := rfl
          have hw2 : w₂ (1 : Fin 3) = -ind₂ := rfl
          change (-α₁ * Real.exp (-α₁ * τ)) • w₁ (1 : Fin 3) +
            (-α₂ * Real.exp (-α₂ * τ)) • w₂ (1 : Fin 3) = _
          rw [hw1, hw2]; module
        rw [heq]
        refine (coeFn_halfPartComb (p := p) (α₁ * Real.exp (-α₁ * τ))
          (α₂ * Real.exp (-α₂ * τ))).mono fun u hu ↦ ?_
        rw [hu]; simp
      · have heq : rhs = 0 := by simp [rhs, w₁, w₂]
        rw [heq]
        exact (Lp.coeFn_zero ℝ 2 unitIocMeasure).mono fun u _ ↦ by simp
    filter_upwards [coeFn_graphonDrift hSetup.2.2.isBoundedRates
        hSetup.2.1.isBoundedKernelOnIoc (γ τ) s, hrhs_coe, hγ_coe τ 0] with u hd hrhs h0u
    have hint_u (s' : Fin 3) : ∫ v, (∑ sl : Fin 3,
        continuumPairMatrix rPair u v s s' sl * G u v * γ τ sl v) ∂unitIocMeasure =
        if s' = 0 then (if s = 0 then -1 else if s = 1 then 1 else 0) *
          ((1 - p) * (if 1 / 2 < u then 1 else 1 / 10)) else 0 := by
      have hae_v : (fun v ↦ ∑ sl : Fin 3,
          continuumPairMatrix rPair u v s s' sl * G u v * γ τ sl v) =ᵐ[unitIocMeasure]
          (Set.Ioc p 1).indicator (fun _ ↦
            (if s' = 0 then (if s = 0 then -1 else if s = 1 then 1 else 0) else 0) *
              (if 1 / 2 < u then 1 else 1 / 10)) := by
        filter_upwards [ae_mem_Ioc_unitIocMeasure, hγ_coe τ 2] with v hv hv2
        rw [Fin.sum_univ_three]
        have hmat0 : continuumPairMatrix rPair u v s s' 0 = 0 := by
          fin_cases s <;> fin_cases s' <;> simp [continuumPairMatrix_apply, rPair]
        have hmat1 : continuumPairMatrix rPair u v s s' 1 = 0 := by
          fin_cases s <;> fin_cases s' <;> simp [continuumPairMatrix_apply, rPair]
        have hmat2 : continuumPairMatrix rPair u v s s' 2 =
            if s' = 0 then (if s = 0 then -1 else if s = 1 then 1 else 0) else 0 := by
          fin_cases s <;> fin_cases s' <;> simp [continuumPairMatrix_apply, rPair]
        rw [hmat0, hmat1, hmat2, hv2]; simp only [Fin.isValue, Fin.reduceEq, ite_false, zero_mul,
          zero_add]
        by_cases hvp : p < v
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hvp, hv.2⟩)]
          have h12v : 1 / 2 < v := hp_half.trans hvp
          have hGeq : G u v = if 1 / 2 < u then 1 else 1 / 10 := by
            dsimp [G]; simp only [h12v, and_true]
          rw [hGeq]
          have hv_ind : (if p < v then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hvp h
          rw [hv_ind, mul_one]
        · rw [Set.indicator_of_notMem (s := Set.Ioc p 1) (fun h ↦ hvp h.1)]
          simp only [hvp, ite_false, mul_zero]
      rw [integral_congr_ae hae_v,
        integral_indicator_Ioc_unitIocMeasure (by positivity) hp_lt_one.le le_rfl _]
      split_ifs <;> ring
    have huni0 : ∑ s' : Fin 3, continuumUniMatrix rUni u s s' * γ τ s' u = 0 :=
      Finset.sum_eq_zero fun s' _ ↦ by simp [continuumUniMatrix_apply, rUni]
    rw [hd, huni0, zero_add, Fin.sum_univ_three, hint_u 0, hint_u 1, hint_u 2]
    change _ = (rhs : ℝ → ℝ) u; rw [hrhs, h0u, h1_sub_p]
    have hα1_eq : (1 / 10 : ℝ) * α₂ = α₁ := by dsimp [α₁, α₂]; ring
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [h10, h20, ↓reduceIte, mul_zero, add_zero]
    have hs_cas : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> decide
    rcases hs_cas with rfl | rfl | rfl
    · simp only [Fin.isValue, ↓reduceIte]
      by_cases hu1 : u ≤ 1 / 2
      · have h12 : ¬ (1 / 2 < u) := not_lt.mpr hu1
        simp only [hu1, h12, ↓reduceIte]
        calc Real.exp (-α₁ * τ) * (-1 * (α₂ * (1 / 10)))
            = -((1 / 10 : ℝ) * α₂) * Real.exp (-α₁ * τ) := by ring
          _ = -α₁ * Real.exp (-α₁ * τ) := by rw [hα1_eq]
      · have h12 : 1 / 2 < u := lt_of_not_ge hu1
        by_cases hu2 : u ≤ p
        · simp only [hu1, h12, hu2, ↓reduceIte]; ring
        · simp only [hu1, h12, hu2, ↓reduceIte, zero_mul]
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      by_cases hu1 : u ≤ 1 / 2
      · have h12 : ¬ (1 / 2 < u) := not_lt.mpr hu1
        simp only [hu1, h12, ↓reduceIte]
        calc Real.exp (-α₁ * τ) * (1 * (α₂ * (1 / 10)))
            = ((1 / 10 : ℝ) * α₂) * Real.exp (-α₁ * τ) := by ring
          _ = α₁ * Real.exp (-α₁ * τ) := by rw [hα1_eq]
      · have h12 : 1 / 2 < u := lt_of_not_ge hu1
        by_cases hu2 : u ≤ p
        · simp only [hu1, h12, hu2, ↓reduceIte]; ring
        · simp only [hu1, h12, hu2, ↓reduceIte, zero_mul]
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul]; simp only [mul_zero]
  have hγ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ t = γ 0 + ∫ τ in (0 : ℝ)..t, graphonDrift rUni rPair G (γ τ) := fun t _ ↦ by
    simp only [hdrift]
    have hi1 : IntervalIntegrable (fun τ ↦ (-α₁ * Real.exp (-α₁ * τ)) • w₁) volume 0 t :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (-α₁)).smul continuous_const).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun τ ↦ (-α₂ * Real.exp (-α₂ * τ)) • w₂) volume 0 t :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (-α₂)).smul continuous_const).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const]
    have hftc (α : ℝ) : ∫ τ in (0 : ℝ)..t, -α * Real.exp (-α * τ) = Real.exp (-α * t) - 1 := by
      have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * τ)) τ := fun τ _ ↦ by
        have hmul : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) τ := by
          simpa using (hasDerivAt_id τ).const_mul (-α)
        exact hmul.exp.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          (-α)).intervalIntegrable 0 t)]
      simp
    rw [hftc α₁, hftc α₂]; dsimp [γ]; simp only [mul_zero, Real.exp_zero, one_smul]; module
  have hsol : γ 1 = graphonODE rUni rPair G 1 (configStepL2 σ₀) := by
    rw [hγ0_eq]
    exact eq_graphonODE_of_integral rUni rPair G zero_le_one hγ_cont hγ_norm hγ_int
      ⟨zero_le_one, le_rfl⟩
  rw [← hsol]; exact (hγ_coe 1 0).mono fun u hu hle ↦ by
    rw [hu]; simp only [Fin.isValue, ↓reduceIte, hle, mul_one]; rfl

private lemma goodTail_update_one {N m : ℕ} (σ : Fin N → Fin 3) {k : Fin N} (hsk : σ k = 0) :
    ((∀ j : Fin N, j.1 ≤ m → Function.update σ k 1 j ≠ 2) ∧
      (∀ j : Fin N, m < j.1 → Function.update σ k 1 j = 2)) ↔
    ((∀ j : Fin N, j.1 ≤ m → σ j ≠ 2) ∧ (∀ j : Fin N, m < j.1 → σ j = 2)) := by
  by_cases hkm : k.1 ≤ m
  · constructor <;> rintro ⟨ha, hb⟩ <;> refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hjk : j = k
      · subst hjk; simp [hsk]
      · have := ha j hj; rwa [Function.update_of_ne hjk] at this
    · have := hb j hj; rwa [Function.update_of_ne (by intro he; subst he; omega)] at this
    · by_cases hjk : j = k
      · subst hjk; simp
      · rw [Function.update_of_ne hjk]; exact ha j hj
    · rw [Function.update_of_ne (by intro he; subst he; omega)]; exact hb j hj
  · constructor <;> rintro ⟨_, hb⟩
    · exact absurd (hb k (by omega)) (by simp)
    · exact absurd (hb k (by omega)) (by simp [hsk])

/-- Fixed `S = Fin 3`, globally constant (`K_R = 0`) rates on `trivialIocPartition`, and an
unaligned `K_G = 1` symmetric `(0, 1]`-valued step graphon `G` (`P_G` split at `1 / 2`) for which
for every `C : ℝ` there exist `N > 0` and `σ₀ : Fin N → Fin 3` with
`C / N < ‖expectedParticleStateL2 ... 1 σ₀ - graphonODE ... 1 (configStepL2 σ₀)‖`. -/
theorem exists_counterexample_corollary1_unaligned_graphon :
    ∃ (P_G : IocPartition 1) (rUni : ℝ → Fin 3 → Fin 3 → ℝ)
      (rPair : ℝ → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ) (G : ℝ → ℝ → ℝ),
      IsGraphon G ∧
      IsWeightGraphon G ∧
      IsSymmKernelOnIoc G ∧
      IsPiecewiseLipschitzOn P_G 0 G ∧
      IsPiecewiseLipschitzRates trivialIocPartition 1 0 rUni rPair ∧
      ∀ C : ℝ, ∃ (N : ℕ) (σ₀ : Fin N → Fin 3),
        0 < N ∧
        C / (N : ℝ) <
          ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
              (detSampleMatrix G N) 1 σ₀ -
            graphonODE rUni rPair G 1 (configStepL2 σ₀)‖ := by
  let P_G : IocPartition 1 := twoCellPartition (1 / 2) (by norm_num) (by norm_num)
  let rUni : ℝ → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let rPair : ℝ → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun _ _ s s' sl ↦ if s = 0 ∧ s' = 1 ∧ sl = 2 then 1 else 0
  let G : ℝ → ℝ → ℝ := fun u v ↦ if 1 / 2 < u ∧ 1 / 2 < v then 1 else 1 / 10
  have hSetup := ce4_setup
  refine ⟨P_G, rUni, rPair, G, hSetup.2.1, hSetup.2.1.isWeightGraphon,
    fun u _ v _ ↦ by dsimp [G]; simp only [and_comm], hSetup.1, hSetup.2.2, ?_⟩
  intro C
  let c₀ : ℝ := Real.exp (-(1 / 10 : ℝ)) - Real.exp (-(1 / 3 : ℝ))
  have hc₀_pos : 0 < c₀ :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num : -(1 / 3 : ℝ) < -(1 / 10 : ℝ)))
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 * (max C 0 + 1) ^ 2 / c₀ ^ 2))
  have hm1 : 1 ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  let N : ℕ := 2 * m + 1
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let σ₀ : Fin N → Fin 3 := fun k ↦ if k.1 ≤ m then 0 else 2
  let GN := detSampleMatrix G N
  let mIdx : Fin N := ⟨m, by omega⟩
  let q := particleJumpRate (sampleUniRates rUni N) (samplePairRates rPair N) GN
  have hq : ProbabilityTheory.HasNonnegOffDiag q :=
    hasNonnegOffDiag_particleJumpRate
      (fun _ _ _ _ ↦ by simp [sampleUniRates_apply, rUni])
      (fun _ _ _ _ _ _ ↦ by simp [samplePairRates_apply, rPair]; split_ifs <;> norm_num)
      (fun k l ↦ by change 0 ≤ detSampleMatrix G N k l; rw [detSampleMatrix_apply]
                    dsimp [G]; split_ifs <;> norm_num)
  let h : (Fin N → Fin 3) → ℝ :=
    fun σ ↦ if (∀ k : Fin N, k.1 ≤ m → σ k ≠ 2) ∧ (∀ k : Fin N, m < k.1 → σ k = 2) then 1 else 0
  let g : (Fin N → Fin 3) → ℝ :=
    fun σ ↦ if σ mIdx = 0 ∧ (∀ k : Fin N, k.1 ≤ m → σ k ≠ 2) ∧
      (∀ k : Fin N, m < k.1 → σ k = 2) then 1 else 0
  have hrate_zero : ∀ (σ : Fin N → Fin 3) (k : Fin N) (s s' : Fin 3),
      ¬ (s = 0 ∧ s' = 1 ∧ σ k = 0) →
      discreteTransitionRate (sampleUniRates rUni N) (samplePairRates rPair N) GN
        (configIndicator σ) k s s' = 0 := fun σ k s s' hs ↦ by
    rw [discreteTransitionRate_def]
    by_cases hsk : σ k = s
    · have hpair : ∑ l : Fin N, ∑ sl : Fin 3,
          samplePairRates rPair N k l s s' sl * (GN k l / (N : ℝ)) * configIndicator σ l sl = 0 :=
        Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun sl _ ↦ by
          by_cases hs0 : s = 0 ∧ s' = 1 ∧ sl = 2
          · exfalso; exact hs ⟨hs0.1, hs0.2.1, hsk.trans hs0.1⟩
          · simp [samplePairRates_apply, rPair, hs0]
      rw [hpair, mul_zero, add_zero]
      simp [sampleUniRates_apply, rUni]
    · have hci : configIndicator σ k s = 0 := by
        simp only [configIndicator_apply, ite_eq_right_iff]
        intro heq; exact absurd heq hsk
      rw [hci, zero_mul, zero_mul, add_zero]
  have hh_gen : ∀ σ, ProbabilityTheory.jumpGenerator q h σ = 0 := fun σ ↦ by
    rw [jumpGenerator_particleJumpRate]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦
      Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases hs : s = 0 ∧ s' = 1 ∧ σ k = 0
    · rcases hs with ⟨rfl, rfl, hsk⟩
      simp only [h, goodTail_update_one σ hsk, sub_self, mul_zero]
    · rw [hrate_zero σ k s s' hs, zero_mul]
  have hh_sem : ProbabilityTheory.jumpSemigroup q 1 h σ₀ = 1 := by
    rw [jumpSemigroup_eq_exp_mul_of_jumpGenerator_eq q h 0
      (fun σ ↦ by rw [hh_gen σ, neg_zero, zero_mul]) σ₀ 1]
    have hh0 : h σ₀ = 1 := by
      dsimp [h]; split_ifs with ht
      · rfl
      · exfalso; exact ht ⟨fun k hk ↦ by simp [σ₀, hk], fun k hk ↦ by simp [σ₀, not_le.mpr hk]⟩
    simp [hh0]
  have hg_gen : ∀ σ, ProbabilityTheory.jumpGenerator q g σ = -((m : ℝ) / (N : ℝ)) * g σ :=
    fun σ ↦ by
      rw [jumpGenerator_particleJumpRate, Finset.sum_eq_single mIdx]
      · rw [Finset.sum_eq_single 0, Finset.sum_eq_single 1]
        · by_cases hg1 : σ mIdx = 0 ∧ (∀ k : Fin N, k.1 ≤ m → σ k ≠ 2) ∧
              (∀ k : Fin N, m < k.1 → σ k = 2)
          · have hg_val : g σ = 1 := by
              dsimp [g]; simp only [ite_eq_left_iff]; intro hnot; exact absurd hg1 hnot
            have hupd_val : g (Function.update σ mIdx 1) = 0 := by dsimp [g]; simp
            rw [hg_val, hupd_val, zero_sub, mul_neg_one, mul_one, discreteTransitionRate_def]
            have h0 : sampleUniRates rUni N mIdx 0 1 = 0 := by simp [rUni]
            have hci : configIndicator σ mIdx 0 = 1 := by simp [configIndicator_apply, hg1.1]
            rw [h0, mul_zero, zero_add, hci, one_mul]
            have hsum_l : ∀ l : Fin N, ∑ sl : Fin 3,
                samplePairRates rPair N mIdx l 0 1 sl * (GN mIdx l / (N : ℝ)) *
                  configIndicator σ l sl =
                if m < l.1 then (1 : ℝ) / (N : ℝ) else 0 := fun l ↦ by
              rw [Fin.sum_univ_three]
              simp only [Fin.isValue, samplePairRates_apply, rPair, true_and]
              norm_num [configIndicator_apply]
              by_cases hl : m < l.1
              · have hgl : 1 / 2 < gridPoint N l := by
                  rw [gridPoint_def, lt_div_iff₀ hNpos]
                  have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
                  have hl1 : (m : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast hl
                  have hl2 : ((l.1 + 1 : ℕ) : ℝ) = (l.1 : ℝ) + 1 := by exact_mod_cast rfl
                  linarith
                have hGN1 : GN mIdx l = 1 := by
                  change detSampleMatrix G N mIdx l = 1
                  rw [detSampleMatrix_apply]; dsimp [G]
                  have hm' := half_lt_gridPoint_mid m
                  simp only [ite_eq_left_iff]; intro hnot; exact absurd ⟨hm', hgl⟩ hnot
                simp [hl, hg1.2.2 l hl, hGN1]
              · have hσne : σ l ≠ 2 := hg1.2.1 l (by omega)
                simp [hl, hσne]
            simp_rw [hsum_l, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
            have hcard : (Finset.univ.filter fun l : Fin N ↦ m < l.1).card = m := by
              rw [← Fintype.card_coe]
              refine (Fintype.card_congr ?_).trans (Fintype.card_fin m)
              exact ⟨fun l ↦ ⟨l.1.1 - (m + 1), by
                  have hl' : m < l.1.1 := (Finset.mem_filter.mp l.2).2
                  have hlt : l.1.1 < 2 * m + 1 := l.1.2
                  omega⟩,
                fun i ↦ ⟨⟨m + 1 + i.1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩,
                fun l ↦ by
                  ext; dsimp
                  have hl' : m < l.1.1 := (Finset.mem_filter.mp l.2).2
                  have hlt : l.1.1 < 2 * m + 1 := l.1.2
                  omega,
                fun i ↦ by ext; dsimp; omega⟩
            rw [hcard]; ring
          · have hg_val : g σ = 0 := by
              dsimp [g]; simp only [ite_eq_right_iff]; intro hyes; exact absurd hyes hg1
            rw [hg_val, mul_zero]
            by_cases hσm : σ mIdx = 0
            · have hg_upd : g (Function.update σ mIdx 1) = 0 := by dsimp [g]; simp
              rw [hg_upd, sub_zero, mul_zero]
            · rw [discreteTransitionRate_of_eq_zero _ _ _ (by simp [configIndicator_apply, hσm]) 1,
                zero_mul]
        · intro s' _ hs'; rw [hrate_zero σ mIdx 0 s' (by tauto), zero_mul]
        · intro h1; exact absurd (Finset.mem_univ 1) h1
        · intro s _ hs; refine Finset.sum_eq_zero fun s' _ ↦ ?_
          rw [hrate_zero σ mIdx s s' (by tauto), zero_mul]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · intro k _ hk
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
        by_cases hs : s = 0 ∧ s' = 1 ∧ σ k = 0
        · rcases hs with ⟨rfl, rfl, hsk⟩
          have hupd_m : Function.update σ k 1 mIdx = σ mIdx := Function.update_of_ne hk.symm 1 σ
          have heq : g (Function.update σ k 1) = g σ := by
            dsimp [g]; simp only [hupd_m, goodTail_update_one σ hsk]
          rw [heq, sub_self, mul_zero]
        · rw [hrate_zero σ k s s' hs, zero_mul]
      · intro hm_univ; exact absurd (Finset.mem_univ mIdx) hm_univ
  have hg_sem : ProbabilityTheory.jumpSemigroup q 1 g σ₀ = Real.exp (-((m : ℝ) / (N : ℝ))) := by
    rw [jumpSemigroup_eq_exp_mul_of_jumpGenerator_eq q g ((m : ℝ) / (N : ℝ)) hg_gen σ₀ 1]
    have hg0 : g σ₀ = 1 := by
      dsimp [g]; split_ifs with ht
      · rfl
      · exfalso; exact ht ⟨by simp [σ₀, mIdx], fun k hk ↦ by simp [σ₀, hk],
          fun k hk ↦ by simp [σ₀, not_le.mpr hk]⟩
    simp [hg0]
  have hprob : ProbabilityTheory.jumpSemigroup q 1 (fun σ ↦ configIndicator σ mIdx 0) σ₀ =
      Real.exp (-((m : ℝ) / (N : ℝ))) := by
    have hle1 : ∀ σ, g σ ≤ configIndicator σ mIdx 0 := fun σ ↦ by
      dsimp [g]; rw [configIndicator_apply]; split_ifs with h1 h2
      · rfl
      · exact absurd h1.1 h2
      · norm_num
      · rfl
    have hle2 : ∀ σ, configIndicator σ mIdx 0 ≤ g σ + (1 - h σ) := fun σ ↦ by
      dsimp [g, h]; rw [configIndicator_apply]
      by_cases hm0 : σ mIdx = 0
      · have hc1 : (if σ mIdx = 0 then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hc ↦ absurd hm0 hc
        by_cases htail : (∀ k : Fin N, k.1 ≤ m → σ k ≠ 2) ∧ (∀ k : Fin N, m < k.1 → σ k = 2)
        · have hg1 : g σ = 1 := ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hm0, htail⟩ hc
          have hh1 : h σ = 1 := ite_eq_left_iff.mpr fun hc ↦ absurd htail hc
          dsimp [g, h] at hg1 hh1; rw [hc1, hg1, hh1]; norm_num
        · have hh0 : h σ = 0 := ite_eq_right_iff.mpr fun hc ↦ absurd hc htail
          have hg0 : g σ = 0 := ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 htail
          dsimp [g, h] at hg0 hh0; rw [hc1, hg0, hh0]; norm_num
      · have hc0 : (if σ mIdx = 0 then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hm0
        rw [hc0]; split_ifs <;> norm_num
    have h1 := ProbabilityTheory.jumpSemigroup_mono hq zero_le_one hle1 σ₀
    have h2 := ProbabilityTheory.jumpSemigroup_mono hq zero_le_one hle2 σ₀
    have h1h : ProbabilityTheory.jumpSemigroup q 1 (fun σ ↦ 1 - h σ) σ₀ = 0 := by
      rw [show (fun σ ↦ 1 - h σ) = (fun _ ↦ (1 : ℝ)) - h from rfl, map_sub, Pi.sub_apply,
        ProbabilityTheory.jumpSemigroup_const, hh_sem, sub_self]
    have hadd : ProbabilityTheory.jumpSemigroup q 1 (fun σ ↦ g σ + (1 - h σ)) σ₀ =
        Real.exp (-((m : ℝ) / (N : ℝ))) := by
      rw [show (fun σ ↦ g σ + (1 - h σ)) = g + (fun σ ↦ 1 - h σ) from rfl, map_add,
        Pi.add_apply, hg_sem, h1h, add_zero]
    linarith
  have hgap_exp : c₀ ≤ Real.exp (-((m : ℝ) / (10 * (N : ℝ)))) -
      Real.exp (-((m : ℝ) / (N : ℝ))) := by
    have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h1 : (1 / 3 : ℝ) ≤ (m : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]; linarith
    have h2 : (m : ℝ) / (10 * (N : ℝ)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.exp_le_exp.mpr (by linarith : -(1 / 10 : ℝ) ≤ -((m : ℝ) / (10 * (N : ℝ)))),
      Real.exp_le_exp.mpr (by linarith : -((m : ℝ) / (N : ℝ)) ≤ -(1 / 3 : ℝ))]
  have hsq_gap : c₀ ^ 2 ≤
      (Real.exp (-((m : ℝ) / (N : ℝ))) - Real.exp (-((m : ℝ) / (10 * (N : ℝ))))) ^ 2 := by
    rw [show (Real.exp (-((m : ℝ) / (N : ℝ))) - Real.exp (-((m : ℝ) / (10 * (N : ℝ))))) ^ 2 =
      (Real.exp (-((m : ℝ) / (10 * (N : ℝ)))) - Real.exp (-((m : ℝ) / (N : ℝ)))) ^ 2 by ring]
    exact pow_le_pow_left₀ hc₀_pos.le hgap_exp 2
  refine ⟨N, σ₀, hN, norm_expected_sub_ode_gt_div rUni rPair G σ₀ 0 (C := C) hc₀_pos hprob
    (ce4_ode_solution m hm1) hsq_gap fun _ ↦ ?_⟩
  have hm_gt : 2 * (max C 0 + 1) ^ 2 / c₀ ^ 2 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hmax : C ^ 2 < (max C 0 + 1) ^ 2 := by nlinarith [le_max_left C 0]
  have hdiv : 2 * C ^ 2 / c₀ ^ 2 < 2 * (max C 0 + 1) ^ 2 / c₀ ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (pow_pos hc₀_pos 2)
  have hN2 : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
  linarith [hdiv.trans hm_gt, (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))]

end Papers.arxiv_2405_08623
