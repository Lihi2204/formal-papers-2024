module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Statistical Mechanics Formulation and Hierarchical Replicated System

Formalization of Section 3 and the compact-interval moment-method step of Section 4
(`main.tex`, `arXiv:2408.16799v1`) of Takashi Takahashi,
*Replica Analysis for Ensemble Techniques in Variable Selection*: Boltzmann concentration as
`\beta \to \infty`, two-level hierarchical replicated system, finite-integer `K`-point
correlations, real-exponent `(n_1, n_2) \to (0, 0)` limits, strict non-factorization witness, and
compact-interval Weierstrass moment-method convergence.

## Main declarations

- Boltzmann: `boltzmannWeight`, `boltzmannWeight_def`, `partitionFunc`, `partitionFunc_def`,
  `boltzmannDensity`, `boltzmannDensity_def`, `boltzmannExpect`, `boltzmannExpect_def`,
  `boltzmannMass`, `boltzmannMass_def`, `boltzmannWeight_pos`, `partitionFunc_nonneg`,
  `partitionFunc_pos`, `boltzmannDensity_nonneg`, `integral_boltzmannDensity_eq_one`,
  `boltzmannExpect_const`, `boltzmannExpect_eq_div`, `le_boltzmannExpect_cost`,
  `tendsto_boltzmannMass_excess_zero`.
- Replicated system: `replicatedUnnormDensity`, `replicatedUnnormDensity_def`,
  `replicatedPartition`, `replicatedPartition_def`, `replicatedDensity`, `replicatedDensity_def`,
  `replicatedExpect`, `replicatedExpect_def`, `replicatedPartition_pos`,
  `integral_replicatedUnnormDensity_eq_replicatedPartition`, `integral_replicatedDensity_eq_one`,
  `replicatedExpect_kPoint_sameOuter`, `replicatedExpect_kPoint_diffOuter`,
  `erratum_kPoint_missing_partition_norm`.
- Real-replica limits and moment method: `replicatedPartitionReal`, `replicatedPartitionReal_def`,
  `replicaContSameOuter`, `replicaContSameOuter_def`, `replicaContDiffOuter`,
  `replicaContDiffOuter_def`, `replicatedPartitionReal_nat`, `replicaContSameOuter_nat`,
  `replicaContDiffOuter_nat`, `tendsto_replicatedPartitionReal`, `tendsto_replicaContSameOuter`,
  `tendsto_replicaContDiffOuter`, `tendsto_integral_comp_of_tendsto_moments_Icc`,
  `exists_replicatedExpect_mul_ne`.

## Source correspondence

`main.tex` (`arXiv:2408.16799v1`):
- `\eqref{eq: boltzmann dist general}` (lines 266–271): `boltzmannWeight`, `partitionFunc`,
  `boltzmannDensity`, `boltzmannExpect`, `boltzmannMass`, `integral_boltzmannDensity_eq_one`,
  `tendsto_boltzmannMass_excess_zero`.
- `\eqref{eq: replicated system}` and lines 293–302: `replicatedPartition`,
  `replicatedUnnormDensity`, `replicatedDensity`, `replicatedExpect`,
  `integral_replicatedUnnormDensity_eq_replicatedPartition`, `integral_replicatedDensity_eq_one`,
  `exists_replicatedExpect_mul_ne`.
- `\eqref{eq: K-point correlation at finite n}` and
  `\eqref{eq: generalized K point correlation function}` (lines 313–405):
  `replicatedExpect_kPoint_sameOuter`, `replicatedExpect_kPoint_diffOuter`,
  `replicatedPartitionReal`, `replicaContSameOuter`, `replicaContDiffOuter`,
  `tendsto_replicatedPartitionReal`, `tendsto_replicaContSameOuter`,
  `tendsto_replicaContDiffOuter`, `erratum_kPoint_missing_partition_norm`.
- `\eqref{eq: average behavior SS}`, `\eqref{eq: average behavior SS general}`, and
  `\eqref{eq: average behavior dKO general}` (lines 423–475, 570–591):
  `tendsto_integral_comp_of_tendsto_moments_Icc`.

## Formalization Notes

- In `main.tex` (`\label{eq: K-point correlation at finite n}`,
  `arXiv:2408.16799v1`), the finite-integer `K`-point correlation formulas omit the prefactor
  `1 / \mathcal{Z}_{\mathbf{n}}^{(\beta)}`. Here `erratum_kPoint_missing_partition_norm` gives a
  concrete finite-system counterexample (`LHS = 1 \neq 2 = RHS`), while
  `replicatedExpect_kPoint_sameOuter`
  and `replicatedExpect_kPoint_diffOuter` prove the exact normalized identities.
-/

@[expose] public section

namespace Papers.arxiv_2408_16799
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private lemma integral_pos_of_forall_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (hf : Integrable f μ) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hf_pos x).le) hf,
    show Function.support f = Set.univ from Set.eq_univ_iff_forall.mpr fun x ↦ (hf_pos x).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ)

/-! ### Boltzmann distribution and zero-temperature concentration -/

section Boltzmann
variable {Θ : Type*}

/-- Unnormalized Boltzmann weight `\exp(-\beta L(\theta))` at inverse temperature `\beta`. -/
noncomputable def boltzmannWeight (β : ℝ) (L : Θ → ℝ) (θ : Θ) : ℝ := Real.exp (-β * L θ)
/-- Defining formula for `Papers.arxiv_2408_16799.boltzmannWeight`. -/
lemma boltzmannWeight_def (β : ℝ) (L : Θ → ℝ) (θ : Θ) :
    boltzmannWeight β L θ = Real.exp (-β * L θ) := rfl
/-- The Boltzmann weight is strictly positive everywhere. -/
theorem boltzmannWeight_pos (β : ℝ) (L : Θ → ℝ) (θ : Θ) : 0 < boltzmannWeight β L θ :=
  Real.exp_pos _
variable [MeasurableSpace Θ]
/-- Partition function `Z^{(\beta)} = \int \exp(-\beta L(\theta)) \, d\mu_\Theta(\theta)`. -/
noncomputable def partitionFunc (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) : ℝ :=
  ∫ θ, boltzmannWeight β L θ ∂μΘ
/-- Defining formula for `Papers.arxiv_2408_16799.partitionFunc`. -/
lemma partitionFunc_def (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) :
    partitionFunc μΘ β L = ∫ θ, boltzmannWeight β L θ ∂μΘ := rfl
/-- Normalized Boltzmann density `p_{\mathrm{B}}^{(\beta)}(\theta)` w.r.t. `\mu_\Theta`. -/
noncomputable def boltzmannDensity (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) (θ : Θ) : ℝ :=
  boltzmannWeight β L θ / partitionFunc μΘ β L
/-- Defining formula for `Papers.arxiv_2408_16799.boltzmannDensity`. -/
lemma boltzmannDensity_def (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) (θ : Θ) :
    boltzmannDensity μΘ β L θ = boltzmannWeight β L θ / partitionFunc μΘ β L := rfl
/-- Expectation `\langle f \rangle` of an observable `f` under the Boltzmann distribution. -/
noncomputable def boltzmannExpect (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) (f : Θ → ℝ) : ℝ :=
  ∫ θ, f θ * boltzmannDensity μΘ β L θ ∂μΘ
/-- Defining formula for `Papers.arxiv_2408_16799.boltzmannExpect`. -/
lemma boltzmannExpect_def (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) (f : Θ → ℝ) :
    boltzmannExpect μΘ β L f = ∫ θ, f θ * boltzmannDensity μΘ β L θ ∂μΘ := rfl
/-- Boltzmann probability mass of a set `s \subseteq \Theta`. -/
noncomputable def boltzmannMass (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) (s : Set Θ) : ℝ :=
  ∫ θ in s, boltzmannDensity μΘ β L θ ∂μΘ
/-- Defining formula for `Papers.arxiv_2408_16799.boltzmannMass`. -/
lemma boltzmannMass_def (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) (s : Set Θ) :
    boltzmannMass μΘ β L s = ∫ θ in s, boltzmannDensity μΘ β L θ ∂μΘ := rfl
/-- The partition function is always nonnegative. -/
theorem partitionFunc_nonneg (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) : 0 ≤ partitionFunc μΘ β L :=
  integral_nonneg fun θ ↦ (boltzmannWeight_pos β L θ).le
/-- When `\mu_\Theta \neq 0` and the Boltzmann weight is integrable, `Z^{(\beta)} > 0`. -/
theorem partitionFunc_pos {μΘ : Measure Θ} [NeZero μΘ] {β : ℝ} {L : Θ → ℝ}
    (hint : Integrable (boltzmannWeight β L) μΘ) : 0 < partitionFunc μΘ β L :=
  integral_pos_of_forall_pos (boltzmannWeight_pos β L) hint
/-- The Boltzmann density is nonnegative everywhere. -/
theorem boltzmannDensity_nonneg (μΘ : Measure Θ) (β : ℝ) (L : Θ → ℝ) (θ : Θ) :
    0 ≤ boltzmannDensity μΘ β L θ :=
  div_nonneg (boltzmannWeight_pos β L θ).le (partitionFunc_nonneg μΘ β L)
/-- The Boltzmann density integrates to `1` whenever `0 < Z^{(\beta)}`. -/
theorem integral_boltzmannDensity_eq_one {μΘ : Measure Θ} {β : ℝ} {L : Θ → ℝ}
    (hZ : 0 < partitionFunc μΘ β L) : ∫ θ, boltzmannDensity μΘ β L θ ∂μΘ = 1 := by
  simp only [boltzmannDensity, integral_div]; exact div_self hZ.ne'
/-- The Boltzmann expectation of a constant equals that constant when `0 < Z^{(\beta)}`. -/
theorem boltzmannExpect_const {μΘ : Measure Θ} {β : ℝ} {L : Θ → ℝ} (hZ : 0 < partitionFunc μΘ β L)
    (c : ℝ) : boltzmannExpect μΘ β L (fun _ ↦ c) = c := by
  simp only [boltzmannExpect, integral_const_mul, integral_boltzmannDensity_eq_one hZ, mul_one]
/-- The Boltzmann expectation equals the unnormalized integral divided by `Z^{(\beta)}`. -/
theorem boltzmannExpect_eq_div (μΘ : Measure Θ) (β : ℝ) (L f : Θ → ℝ) :
    boltzmannExpect μΘ β L f = (∫ θ, f θ * boltzmannWeight β L θ ∂μΘ) / partitionFunc μΘ β L := by
  simp only [boltzmannExpect, boltzmannDensity, ← mul_div_assoc, integral_div]
/-- If `m \le L(\theta)` everywhere, then the Boltzmann expectation of `L` is at least `m`. -/
theorem le_boltzmannExpect_cost {μΘ : Measure Θ} {β : ℝ} {L : Θ → ℝ} {m : ℝ}
    (hZ : 0 < partitionFunc μΘ β L) (hm : ∀ θ, m ≤ L θ)
    (hint : Integrable (fun θ ↦ L θ * boltzmannDensity μΘ β L θ) μΘ) :
    m ≤ boltzmannExpect μΘ β L L := by
  have hw : Integrable (boltzmannWeight β L) μΘ := by
    by_contra h_not; have h0 : partitionFunc μΘ β L = 0 := integral_undef h_not; linarith
  exact (boltzmannExpect_const hZ m).symm.trans_le <| integral_mono ((hw.div_const _).const_mul m)
    hint fun θ ↦ mul_le_mul_of_nonneg_right (hm θ) (boltzmannDensity_nonneg μΘ β L θ)

/-- Zero-temperature concentration: as `\beta \to +\infty`, the Boltzmann mass of
`\{\theta \mid m + \varepsilon \le L(\theta)\}` tends to `0` whenever `m \le L(\theta)` everywhere,
`\{\theta \mid L(\theta) < m + \varepsilon/2\}` has positive finite measure, and
`\exp(-\beta_0 (L(\theta) - m))` is integrable at some `\beta_0 \ge 0`. -/
theorem tendsto_boltzmannMass_excess_zero {μΘ : Measure Θ} {L : Θ → ℝ} {m ε β₀ : ℝ}
    (hL : Measurable L) (hε : 0 < ε) (hm : ∀ θ, m ≤ L θ)
    (hU_pos : 0 < μΘ {θ | L θ < m + ε / 2}) (hU_fin : μΘ {θ | L θ < m + ε / 2} ≠ ⊤) (hβ₀ : 0 ≤ β₀)
    (hint₀ : Integrable (fun θ ↦ Real.exp (-β₀ * (L θ - m))) μΘ) :
    Tendsto (fun β ↦ boltzmannMass μΘ β L {θ | m + ε ≤ L θ}) atTop (𝓝 0) := by
  let g : ℝ → Θ → ℝ := fun β θ ↦ Real.exp (-β * (L θ - m))
  let U : Set Θ := {θ | L θ < m + ε / 2}; let S : Set Θ := {θ | m + ε ≤ L θ}
  have hU_m : MeasurableSet U := measurableSet_lt hL measurable_const
  have hS_m : MeasurableSet S := measurableSet_le measurable_const hL
  have hU_rp : 0 < μΘ.real U := ENNReal.toReal_pos hU_pos.ne' hU_fin
  let C₀ : ℝ := ∫ θ, g β₀ θ ∂μΘ; let K : ℝ := C₀ * Real.exp (β₀ * ε) / μΘ.real U
  have h_bd : ∀ᶠ β in atTop, boltzmannMass μΘ β L S ≤ K * Real.exp (-β * (ε / 2)) := by
    refine eventually_atTop.mpr ⟨β₀, fun β hβ ↦ ?_⟩
    have hgb : Integrable (g β) μΘ := hint₀.mono'
      (((hL.sub measurable_const).const_mul (-β)).exp).aestronglyMeasurable (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sub_nonneg.mpr (hm θ))))
    have h_low : μΘ.real U * Real.exp (-β * (ε / 2)) ≤ ∫ θ, g β θ ∂μΘ :=
      (by rw [setIntegral_const, smul_eq_mul] :
        μΘ.real U * Real.exp (-β * (ε / 2)) = ∫ _ in U, Real.exp (-β * (ε / 2)) ∂μΘ).trans_le <|
        (setIntegral_mono_on (integrableOn_const hU_fin) hgb.integrableOn hU_m fun θ hθ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_lt_iff_lt_add'.mpr hθ).le
            (neg_nonpos.mpr (hβ₀.trans hβ)))).trans
          (setIntegral_le_integral hgb (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
    have h_num : ∫ θ in S, g β θ ∂μΘ ≤ Real.exp (-(β - β₀) * ε) * C₀ :=
      (setIntegral_mono_on hgb.integrableOn (hint₀.const_mul _).integrableOn hS_m fun θ hθ ↦ by
        rw [show g β θ = Real.exp (-(β - β₀) * (L θ - m)) * g β₀ θ by
          dsimp only [g]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (by have : m + ε ≤ L θ := hθ; linarith) (neg_nonpos.mpr (sub_nonneg.mpr hβ))))
          (Real.exp_pos _).le).trans <| (integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint₀ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
          (Real.exp_pos _).le)
    have hw : ∀ θ, boltzmannWeight β L θ = Real.exp (-β * m) * g β θ := fun θ ↦ by
      dsimp only [boltzmannWeight, g]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    rw [show boltzmannMass μΘ β L S = (∫ θ in S, g β θ ∂μΘ) / (∫ θ, g β θ ∂μΘ) by
      simp only [boltzmannMass, boltzmannDensity, partitionFunc, hw, integral_div,
        integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']]
    have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    refine (div_le_div₀ (by positivity) h_num (by positivity) h_low).trans_eq ?_
    have h_exp : Real.exp (-(β - β₀) * ε) / Real.exp (-β * (ε / 2)) =
        Real.exp (β₀ * ε) * Real.exp (-β * (ε / 2)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    dsimp only [K]; rw [show (Real.exp (-(β - β₀) * ε) * C₀) / (μΘ.real U * Real.exp (-β * (ε / 2)))
      = (C₀ / μΘ.real U) * (Real.exp (-(β - β₀) * ε) / Real.exp (-β * (ε / 2))) by ring, h_exp]
    ring
  have h_lim : Tendsto (fun β : ℝ ↦ K * Real.exp (-β * (ε / 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := K)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const (half_pos hε)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (Eventually.of_forall fun β ↦
      setIntegral_nonneg hS_m fun θ _ ↦ boltzmannDensity_nonneg μΘ β L θ) h_bd
end Boltzmann

/-! ### Hierarchical replicated system and analytic continuation definitions -/

section ReplicatedDefs
variable {ΩD ΩA Θ : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]

/-- Unnormalized density of the hierarchical replicated system over `(Fin n₁ → Fin n₂ → Θ)`. -/
noncomputable def replicatedUnnormDensity (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) (θ : Fin n₁ → Fin n₂ → Θ) : ℝ :=
  ∫ d, ∏ a₁ : Fin n₁, ∫ a, ∏ a₂ : Fin n₂, boltzmannWeight β (L d a) (θ a₁ a₂) ∂(κ d) ∂μD
/-- Defining formula for `Papers.arxiv_2408_16799.replicatedUnnormDensity`. -/
lemma replicatedUnnormDensity_def (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) (θ : Fin n₁ → Fin n₂ → Θ) :
    replicatedUnnormDensity μD κ β L n₁ n₂ θ =
      ∫ d, ∏ a₁ : Fin n₁, ∫ a, ∏ a₂ : Fin n₂, boltzmannWeight β (L d a) (θ a₁ a₂) ∂(κ d) ∂μD := rfl
variable [MeasurableSpace Θ]
/-- Replicated partition function of the two-level hierarchical replicated system. -/
noncomputable def replicatedPartition (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) : ℝ :=
  ∫ d, (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD
/-- Defining formula for `Papers.arxiv_2408_16799.replicatedPartition`. -/
lemma replicatedPartition_def (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) : replicatedPartition μD κ μΘ β L n₁ n₂ =
      ∫ d, (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := rfl
/-- Normalized probability density `p_{\mathbf{n}}^{(\beta)}` of the replicated system. -/
noncomputable def replicatedDensity (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) (θ : Fin n₁ → Fin n₂ → Θ) : ℝ :=
  replicatedUnnormDensity μD κ β L n₁ n₂ θ / replicatedPartition μD κ μΘ β L n₁ n₂
/-- Defining formula for `Papers.arxiv_2408_16799.replicatedDensity`. -/
lemma replicatedDensity_def (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) (θ : Fin n₁ → Fin n₂ → Θ) :
    replicatedDensity μD κ μΘ β L n₁ n₂ θ =
      replicatedUnnormDensity μD κ β L n₁ n₂ θ / replicatedPartition μD κ μΘ β L n₁ n₂ := rfl
/-- Expectation `\langle f \rangle_{\mathbf{n}}` against `\mu_\Theta^{\otimes (n_1 \times n_2)}`. -/
noncomputable def replicatedExpect (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) (f : (Fin n₁ → Fin n₂ → Θ) → ℝ) : ℝ :=
  ∫ θ, f θ * replicatedDensity μD κ μΘ β L n₁ n₂ θ
    ∂Measure.pi (fun _ : Fin n₁ ↦ Measure.pi (fun _ : Fin n₂ ↦ μΘ))
/-- Defining formula for `Papers.arxiv_2408_16799.replicatedExpect`. -/
lemma replicatedExpect_def (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) (f : (Fin n₁ → Fin n₂ → Θ) → ℝ) :
    replicatedExpect μD κ μΘ β L n₁ n₂ f = ∫ θ, f θ * replicatedDensity μD κ μΘ β L n₁ n₂ θ
      ∂Measure.pi (fun _ : Fin n₁ ↦ Measure.pi (fun _ : Fin n₂ ↦ μΘ)) := rfl
/-- Real-exponent analytic continuation of `replicatedPartition` to `n₁, n₂ : ℝ`. -/
noncomputable def replicatedPartitionReal (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℝ) : ℝ :=
  ∫ d, (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD
/-- Defining formula for `Papers.arxiv_2408_16799.replicatedPartitionReal`. -/
lemma replicatedPartitionReal_def (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℝ) : replicatedPartitionReal μD κ μΘ β L n₁ n₂ =
      ∫ d, (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := rfl
/-- Real-exponent continuation of the same-outer-index `K`-point correlation to `n₁, n₂ : ℝ`. -/
noncomputable def replicaContSameOuter (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (ψ : Θ → ℝ) (K : ℕ) (n₁ n₂ : ℝ) : ℝ :=
  (1 / replicatedPartitionReal μD κ μΘ β L n₁ n₂) *
    ∫ d, ((∫ a, (boltzmannExpect μΘ β (L d a) ψ) ^ K * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
        (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) *
      (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD
/-- Defining formula for `Papers.arxiv_2408_16799.replicaContSameOuter`. -/
lemma replicaContSameOuter_def (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (ψ : Θ → ℝ) (K : ℕ) (n₁ n₂ : ℝ) :
    replicaContSameOuter μD κ μΘ β L ψ K n₁ n₂ = (1 / replicatedPartitionReal μD κ μΘ β L n₁ n₂) *
      ∫ d, ((∫ a, (boltzmannExpect μΘ β (L d a) ψ) ^ K * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
          (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) *
        (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := rfl
/-- Real-exponent continuation of the distinct-outer-index `K`-point correlation to `n₁, n₂ : ℝ`. -/
noncomputable def replicaContDiffOuter (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (ψ : Θ → ℝ) (K : ℕ) (n₁ n₂ : ℝ) : ℝ :=
  (1 / replicatedPartitionReal μD κ μΘ β L n₁ n₂) *
    ∫ d, ((∫ a, boltzmannExpect μΘ β (L d a) ψ * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
        (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) ^ K *
      (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD
/-- Defining formula for `Papers.arxiv_2408_16799.replicaContDiffOuter`. -/
lemma replicaContDiffOuter_def (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ) (β : ℝ)
    (L : ΩD → ΩA → Θ → ℝ) (ψ : Θ → ℝ) (K : ℕ) (n₁ n₂ : ℝ) :
    replicaContDiffOuter μD κ μΘ β L ψ K n₁ n₂ = (1 / replicatedPartitionReal μD κ μΘ β L n₁ n₂) *
      ∫ d, ((∫ a, boltzmannExpect μΘ β (L d a) ψ * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
          (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) ^ K *
        (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := rfl
/-- At natural numbers `(n₁, n₂)`, `replicatedPartitionReal` equals `replicatedPartition`. -/
theorem replicatedPartitionReal_nat (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (μΘ : Measure Θ)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (n₁ n₂ : ℕ) :
    replicatedPartitionReal μD κ μΘ β L (n₁ : ℝ) (n₂ : ℝ) =
      replicatedPartition μD κ μΘ β L n₁ n₂ := by
  simp only [replicatedPartitionReal, replicatedPartition, Real.rpow_natCast]
end ReplicatedDefs

section Helpers
private lemma measurable_fin_prod {n : ℕ} {X : Type*} [MeasurableSpace X] {g : Fin n → X → ℝ}
    (hg : ∀ i, Measurable (g i)) : Measurable (fun x : Fin n → X ↦ ∏ i : Fin n, g i (x i)) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
private lemma prod_fin_mem_ite_eq {n K : ℕ} (S : Finset (Fin n)) (hS : S.card = K) (A B : ℝ)
    (hB : B ≠ 0) : (∏ c : Fin n, if c ∈ S then A else B) = (A / B) ^ K * B ^ n := by
  have hK_le : K ≤ n := by simpa [hS, Fintype.card_fin] using Finset.card_le_univ S
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c ↦ c ∈ S)]
  have hp1 : ∏ c ∈ Finset.univ.filter (fun c ↦ c ∈ S), (if c ∈ S then A else B) = A ^ K := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_congr (g := fun _ ↦ A) rfl fun c hc ↦ by simp only [hc, ↓reduceIte],
      Finset.prod_const, hS]
  have hp2 : ∏ c ∈ Finset.univ.filter (fun c ↦ ¬ c ∈ S), (if c ∈ S then A else B) =
      B ^ (n - K) := by
    rw [Finset.prod_congr (g := fun _ ↦ B) rfl fun c hc ↦ by
      simp only [(Finset.mem_filter.mp hc).2, ↓reduceIte], Finset.prod_const]
    congr 1; simp [Finset.filter_not, Finset.card_sdiff, hS]
  rw [hp1, hp2, div_pow, div_mul_eq_mul_div]
  conv_rhs => rw [← Nat.add_sub_of_le hK_le, pow_add]
  field_simp [pow_ne_zero K hB]
private lemma rpow_le_rpow_add_neg {x r y : ℝ} (hx : 0 < x) (hy : |y| ≤ r) :
    x ^ y ≤ x ^ r + x ^ (-r) := by
  rcases abs_le.mp hy with ⟨hy1, hy2⟩; rcases le_total 1 x with hx1 | hx1
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hx1 hy2)
      (Real.rpow_nonneg hx.le _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx.le _)
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 hy1)
private lemma rpow_le_one_add_pow {u : ℝ} (z : ℝ) {m : ℕ} (hu : 0 < u) (hz0 : 0 ≤ z)
    (hzm : z ≤ m) : u ^ z ≤ 1 + u ^ m := by
  rcases le_total 1 u with hu1 | hu1
  · exact ((Real.rpow_le_rpow_of_exponent_le hu1 hzm).trans_eq (Real.rpow_natCast u m)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact ((Real.rpow_le_rpow_of_exponent_ge hu hu1 hz0).trans_eq (Real.rpow_zero u)).trans
      (le_add_of_nonneg_right (pow_nonneg hu.le m))
private lemma rpow_le_one_add_add_inv {t y : ℝ} (ht : 0 < t) (hy : |y| ≤ 1) :
    t ^ y ≤ 1 + t + t⁻¹ := by
  rcases le_total 0 y with hy0 | hy0
  · have h1 := rpow_le_one_add_pow y (m := 1) ht hy0 (by simpa using (abs_le.mp hy).2)
    linarith [pow_one t, (inv_pos.mpr ht).le]
  · have h1 := rpow_le_one_add_pow (-y) (m := 1) (inv_pos.mpr ht) (neg_nonneg.mpr hy0)
      (by simpa using neg_le.mp (abs_le.mp hy).1)
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg, pow_one] at h1; linarith [ht.le]
private lemma rpow_sub_nat_le_of_abs_le_one {t y : ℝ} (ht : 0 < t) (hy : |y| ≤ 1) (K : ℕ) :
    t ^ (y - (K : ℝ)) ≤ 2 + t + (t⁻¹) ^ (K + 1) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [Nat.cast_zero, sub_zero, zero_add, pow_one]; linarith [rpow_le_one_add_add_inv ht hy]
  · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    have h1 := rpow_le_one_add_pow ((K : ℝ) - y) (m := K + 1) (inv_pos.mpr ht)
      (by linarith [(abs_le.mp hy).2]) (by push_cast; linarith [(abs_le.mp hy).1])
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub] at h1; linarith [ht.le]
private lemma inv_integral_le_integral_inv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (hf : Integrable f μ)
    (hf_inv : Integrable (fun x ↦ (f x)⁻¹) μ) : (∫ x, f x ∂μ)⁻¹ ≤ ∫ x, (f x)⁻¹ ∂μ := by
  let t : ℝ := ∫ x, f x ∂μ
  let s : ℝ := ∫ x, (f x)⁻¹ ∂μ
  have ht : 0 < t := integral_pos_of_forall_pos hf_pos hf
  have hs : 0 < s := integral_pos_of_forall_pos (fun x ↦ inv_pos.mpr (hf_pos x)) hf_inv
  have h_le : 0 ≤ ∫ x, (s * f x - 2 * Real.sqrt (t * s) + t * (f x)⁻¹) ∂μ := by
    refine integral_nonneg fun x ↦ ?_; dsimp only [Pi.zero_apply]
    have h_expand : (Real.sqrt s * Real.sqrt (f x) - Real.sqrt t / Real.sqrt (f x)) ^ 2 =
        s * f x - 2 * Real.sqrt (t * s) + t * (f x)⁻¹ := by
      rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le,
        Real.sq_sqrt (hf_pos x).le, Real.sqrt_mul ht.le]
      field_simp [(Real.sqrt_pos.mpr (hf_pos x)).ne']
    linarith [sq_nonneg (Real.sqrt s * Real.sqrt (f x) - Real.sqrt t / Real.sqrt (f x))]
  have h_eval : ∫ x, (s * f x - 2 * Real.sqrt (t * s) + t * (f x)⁻¹) ∂μ =
      2 * (t * s - Real.sqrt (t * s)) := by
    rw [integral_add (f := fun x ↦ s * f x - 2 * Real.sqrt (t * s)) (g := fun x ↦ t * (f x)⁻¹)
      ((hf.const_mul s).sub (integrable_const _)) (hf_inv.const_mul t),
      integral_sub (f := fun x ↦ s * f x) (g := fun _ ↦ 2 * Real.sqrt (t * s))
        (hf.const_mul s) (integrable_const _)]
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [t, s]; ring
  rw [h_eval] at h_le
  have h_sq : t * s ≤ (t * s) ^ 2 := by
    simpa [Real.mul_self_sqrt (mul_pos ht hs).le, sq] using
      mul_self_le_mul_self (Real.sqrt_nonneg _) (by linarith : Real.sqrt (t * s) ≤ t * s)
  exact le_of_mul_le_mul_left (by rw [mul_inv_cancel₀ ht.ne']; nlinarith [mul_pos ht hs]) ht
private lemma nhds_prod_abs_le_mem {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), |p.1| ≤ 1 ∧ |p.2| ≤ r := by
  rw [nhds_prod_eq]; exact (Filter.Eventually.mono (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)) fun _ hx ↦ abs_le.mpr hx).prod_mk
    (Filter.Eventually.mono (Icc_mem_nhds (neg_lt_zero.mpr hr) hr) fun _ hy ↦ abs_le.mpr hy)
private lemma prod_subset_boltzmannExpect {ΩD ΩA Θ : Type*} [MeasurableSpace Θ] {μΘ : Measure Θ}
    {β : ℝ} {L : ΩD → ΩA → Θ → ℝ} {n₂ : ℕ} {S : Finset (Fin n₂)} {g : Θ → ℝ} (d : ΩD) (a : ΩA)
    (hZ_pos : 0 < partitionFunc μΘ β (L d a)) :
    (∏ c₂ : Fin n₂, ∫ θ₀, (if c₂ ∈ S then g θ₀ else 1) * boltzmannWeight β (L d a) θ₀ ∂μΘ) =
      (boltzmannExpect μΘ β (L d a) g) ^ S.card * (partitionFunc μΘ β (L d a)) ^ n₂ := by
  have h_step : ∀ c₂ : Fin n₂,
      (∫ θ₀, (if c₂ ∈ S then g θ₀ else 1) * boltzmannWeight β (L d a) θ₀ ∂μΘ) =
      if c₂ ∈ S then boltzmannExpect μΘ β (L d a) g * partitionFunc μΘ β (L d a)
      else partitionFunc μΘ β (L d a) := fun c₂ ↦ by
    by_cases hc₂ : c₂ ∈ S
    · simp only [hc₂, ↓reduceIte, boltzmannExpect_eq_div, div_mul_cancel₀ _ hZ_pos.ne']
    · simp only [hc₂, ↓reduceIte, one_mul, partitionFunc]
  simp_rw [h_step, prod_fin_mem_ite_eq S rfl _ _ hZ_pos.ne', mul_div_cancel_right₀ _ hZ_pos.ne']
private noncomputable def rowWeight {ΩD ΩA Θ : Type*} [MeasurableSpace ΩA] (κ : ΩD → Measure ΩA)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (n₂ : ℕ) (d : ΩD) (r : Fin n₂ → Θ) : ℝ :=
  ∫ a, ∏ a₂ : Fin n₂, boltzmannWeight β (L d a) (r a₂) ∂(κ d)
private lemma rowWeight_nonneg {ΩD ΩA Θ : Type*} [MeasurableSpace ΩA] (κ : ΩD → Measure ΩA)
    (β : ℝ) (L : ΩD → ΩA → Θ → ℝ) (n₂ : ℕ) (d : ΩD) (r : Fin n₂ → Θ) :
    0 ≤ rowWeight κ β L n₂ d r :=
  integral_nonneg fun a ↦ Finset.prod_nonneg fun a₂ _ ↦ (boltzmannWeight_pos β (L d a) (r a₂)).le
private lemma partitionFunc_and_inner_pos {ΩD ΩA Θ : Type*} [MeasurableSpace ΩA]
    [MeasurableSpace Θ] {κ : ΩD → Measure ΩA} [∀ d, IsProbabilityMeasure (κ d)] {μΘ : Measure Θ}
    [NeZero μΘ] {β : ℝ} {L : ΩD → ΩA → Θ → ℝ} {n₂ : ℕ}
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d)) :
    (∀ d a, 0 < partitionFunc μΘ β (L d a)) ∧
      (∀ d, 0 < ∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) := by
  have hZ_pos : ∀ d a, 0 < partitionFunc μΘ β (L d a) := fun d a ↦ partitionFunc_pos (hZ_int d a)
  exact ⟨hZ_pos, fun d ↦ integral_pos_of_forall_pos (fun a ↦ pow_pos (hZ_pos d a) n₂) (hκ_int d)⟩
private lemma integrable_and_integral_rowWeight {ΩD ΩA Θ : Type*} [MeasurableSpace ΩA]
    [MeasurableSpace Θ] {κ : ΩD → Measure ΩA} [∀ d, IsProbabilityMeasure (κ d)] {μΘ : Measure Θ}
    [SigmaFinite μΘ] {β : ℝ} {L : ΩD → ΩA → Θ → ℝ}
    (hL_d : ∀ d, Measurable (fun p : ΩA × Θ ↦ L d p.1 p.2)) {n₂ : ℕ} {ψ : Fin n₂ → Θ → ℝ}
    (hψ : ∀ c₂, Measurable (ψ c₂)) (d : ΩD)
    (hψ_int : ∀ a c₂, Integrable (fun θ₀ ↦ ψ c₂ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    (hκ_int : Integrable (fun a ↦
      ∏ c₂ : Fin n₂, ∫ θ₀, |ψ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ) (κ d)) :
    Integrable (fun r : Fin n₂ → Θ ↦ (∏ c₂, ψ c₂ (r c₂)) * rowWeight κ β L n₂ d r)
        (Measure.pi fun _ ↦ μΘ) ∧
      (∫ r : Fin n₂ → Θ, (∏ c₂, ψ c₂ (r c₂)) * rowWeight κ β L n₂ d r ∂(Measure.pi fun _ ↦ μΘ) =
        ∫ a, ∏ c₂ : Fin n₂, ∫ θ₀, ψ c₂ θ₀ * boltzmannWeight β (L d a) θ₀ ∂μΘ ∂(κ d)) := by
  let μRow : Measure (Fin n₂ → Θ) := Measure.pi fun _ ↦ μΘ
  let f_ra : (Fin n₂ → Θ) × ΩA → ℝ :=
    fun p ↦ ∏ c₂ : Fin n₂, ψ c₂ (p.1 c₂) * boltzmannWeight β (L d p.2) (p.1 c₂)
  have hw_d : Measurable (fun p : ΩA × Θ ↦ boltzmannWeight β (L d p.1) p.2) :=
    ((hL_d d).const_mul (-β)).exp
  have hr : ∀ c₂ : Fin n₂, Measurable (fun p : (Fin n₂ → Θ) × ΩA ↦ p.1 c₂) :=
    fun c₂ ↦ (measurable_pi_apply c₂).comp measurable_fst
  have hf_m : Measurable f_ra := Finset.measurable_prod Finset.univ fun c₂ _ ↦
    ((hψ c₂).comp (hr c₂)).mul (hw_d.comp (measurable_snd.prodMk (hr c₂)))
  have h_norm : ∀ a : ΩA, ∫ r, ‖f_ra (r, a)‖ ∂μRow =
      ∏ c₂ : Fin n₂, ∫ θ₀, |ψ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ := fun a ↦ by
    have h_abs : ∀ r : Fin n₂ → Θ, ‖f_ra (r, a)‖ =
        ∏ c₂ : Fin n₂, |ψ c₂ (r c₂)| * boltzmannWeight β (L d a) (r c₂) := fun r ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f_ra]; rw [Finset.abs_prod]
      exact Finset.prod_congr rfl fun c₂ _ ↦ by
        rw [abs_mul, abs_of_pos (boltzmannWeight_pos β (L d a) (r c₂))]
    simp_rw [h_abs]
    exact integral_fin_nat_prod_eq_prod (fun c₂ θ₀ ↦ |ψ c₂ θ₀| * boltzmannWeight β (L d a) θ₀)
  have hf_int : Integrable f_ra (μRow.prod (κ d)) :=
    (integrable_prod_iff' hf_m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun a ↦ Integrable.fin_nat_prod fun c₂ ↦ hψ_int a c₂,
        by simp_rw [h_norm]; exact hκ_int⟩
  have h_eq : ∀ r : Fin n₂ → Θ, (∏ c₂, ψ c₂ (r c₂)) * rowWeight κ β L n₂ d r =
      ∫ a, f_ra (r, a) ∂(κ d) := fun r ↦ by
    rw [rowWeight, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a ↦ Finset.prod_mul_distrib.symm)
  simp_rw [h_eq]; refine ⟨hf_int.integral_prod_left, ?_⟩; rw [integral_integral_swap hf_int]
  exact integral_congr_ae (ae_of_all _ fun a ↦
    integral_fin_nat_prod_eq_prod (fun c₂ θ₀ ↦ ψ c₂ θ₀ * boltzmannWeight β (L d a) θ₀))

section MeasurableHelpers
variable {ΩD ΩA Θ : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA] [MeasurableSpace Θ]
private lemma measurable_boltzmannWeight {β : ℝ} {L : ΩD → ΩA → Θ → ℝ}
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ΩD × ΩA × Θ ↦ boltzmannWeight β (L p.1 p.2.1) p.2.2) :=
  (hL.const_mul (-β)).exp
private lemma stronglyMeasurable_partitionFunc {μΘ : Measure Θ} [SigmaFinite μΘ] {β : ℝ}
    {L : ΩD → ΩA → Θ → ℝ} (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) :
    StronglyMeasurable (fun p : ΩD × ΩA ↦ partitionFunc μΘ β (L p.1 p.2)) :=
  (((measurable_boltzmannWeight hL).comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable).integral_prod_right'
private lemma measurable_boltzmannExpect {μΘ : Measure Θ} [SigmaFinite μΘ] {β : ℝ}
    {L : ΩD → ΩA → Θ → ℝ} (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2))
    {ψ : Θ → ℝ} (hψ : Measurable ψ) :
    Measurable (fun p : ΩD × ΩA ↦ boltzmannExpect μΘ β (L p.1 p.2) ψ) := by
  have hw : StronglyMeasurable (fun q : (ΩD × ΩA) × Θ ↦
      ψ q.2 * boltzmannWeight β (L q.1.1 q.1.2) q.2) :=
    ((hψ.comp measurable_snd).mul ((measurable_boltzmannWeight hL).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).stronglyMeasurable
  simp only [boltzmannExpect_eq_div]
  exact hw.integral_prod_right'.measurable.div
    (stronglyMeasurable_partitionFunc (μΘ := μΘ) (β := β) hL).measurable
private lemma measurable_rowWeight {κ : ΩD → Measure ΩA} (hκ : Measurable κ)
    [∀ d, IsProbabilityMeasure (κ d)] {β : ℝ} {L : ΩD → ΩA → Θ → ℝ}
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) (n₂ : ℕ) :
    Measurable (fun p : ΩD × (Fin n₂ → Θ) ↦ rowWeight κ β L n₂ p.1 p.2) := by
  let κK : Kernel ΩD ΩA := ⟨κ, hκ⟩
  have hκK : IsMarkovKernel κK := ⟨inferInstance⟩
  let κRow : Kernel (ΩD × (Fin n₂ → Θ)) ΩA := κK.comap Prod.fst measurable_fst
  have hm : Measurable (fun q : (ΩD × (Fin n₂ → Θ)) × ΩA ↦
      ∏ a₂ : Fin n₂, boltzmannWeight β (L q.1.1 q.2) (q.1.2 a₂)) :=
    Finset.measurable_prod Finset.univ fun a₂ _ ↦ (measurable_boltzmannWeight hL).comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk
        ((measurable_pi_apply a₂).comp measurable_fst.snd)))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κRow)).measurable
private lemma integral_prod_replicatedUnnormDensity {μD : Measure ΩD} [IsProbabilityMeasure μD]
    {κ : ΩD → Measure ΩA} (hκ : Measurable κ) [∀ d, IsProbabilityMeasure (κ d)] {μΘ : Measure Θ}
    [SigmaFinite μΘ] {β : ℝ} {L : ΩD → ΩA → Θ → ℝ}
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {n₁ n₂ : ℕ}
    {φ : Fin n₁ → Fin n₂ → Θ → ℝ} (hφ : ∀ c₁ c₂, Measurable (φ c₁ c₂))
    (hφ_int : ∀ d a c₁ c₂, Integrable (fun θ₀ ↦ φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    (hκ_int : ∀ d c₁, Integrable (fun a ↦
      ∏ c₂ : Fin n₂, ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ) (κ d))
    (hD_int : Integrable (fun d ↦ ∏ c₁ : Fin n₁,
      ∫ a, ∏ c₂ : Fin n₂, ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ ∂(κ d)) μD) :
    ∫ θ, (∏ c₁ : Fin n₁, ∏ c₂ : Fin n₂, φ c₁ c₂ (θ c₁ c₂)) *
        replicatedUnnormDensity μD κ β L n₁ n₂ θ
      ∂Measure.pi (fun _ : Fin n₁ ↦ Measure.pi (fun _ : Fin n₂ ↦ μΘ)) =
      ∫ d, ∏ c₁ : Fin n₁,
        ∫ a, ∏ c₂ : Fin n₂, ∫ θ₀, φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀ ∂μΘ ∂(κ d) ∂μD := by
  let μRow : Measure (Fin n₂ → Θ) := Measure.pi fun _ ↦ μΘ
  let μMat : Measure (Fin n₁ → Fin n₂ → Θ) := Measure.pi fun _ ↦ μRow
  have hL_d : ∀ d, Measurable (fun p : ΩA × Θ ↦ L d p.1 p.2) :=
    fun d ↦ hL.comp (measurable_const.prodMk measurable_id)
  have hRW_m := measurable_rowWeight hκ (β := β) hL n₂
  let F_mat : (Fin n₁ → Fin n₂ → Θ) × ΩD → ℝ :=
    fun p ↦ ∏ c₁ : Fin n₁, (∏ c₂ : Fin n₂, φ c₁ c₂ (p.1 c₁ c₂)) * rowWeight κ β L n₂ p.2 (p.1 c₁)
  have h_proj : ∀ c₁ : Fin n₁, Measurable (fun p : (Fin n₁ → Fin n₂ → Θ) × ΩD ↦ p.1 c₁) :=
    fun c₁ ↦ (measurable_pi_apply c₁).comp measurable_fst
  have hF_m : Measurable F_mat := Finset.measurable_prod Finset.univ fun c₁ _ ↦
    ((measurable_fin_prod (hφ c₁)).comp (h_proj c₁)).mul
      (hRW_m.comp (measurable_snd.prodMk (h_proj c₁)))
  have h_row := fun d c₁ ↦ integrable_and_integral_rowWeight hL_d (hφ c₁) d
    (fun a c₂ ↦ hφ_int d a c₁ c₂) (hκ_int d c₁)
  have h_norm : ∀ d : ΩD, ∫ θ, ‖F_mat (θ, d)‖ ∂μMat = ∏ c₁ : Fin n₁, ∫ a, ∏ c₂ : Fin n₂,
      ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ ∂(κ d) := fun d ↦ by
    have h_abs : ∀ θ : Fin n₁ → Fin n₂ → Θ, ‖F_mat (θ, d)‖ =
        ∏ c₁ : Fin n₁, (∏ c₂ : Fin n₂, |φ c₁ c₂ (θ c₁ c₂)|) * rowWeight κ β L n₂ d (θ c₁) :=
      fun θ ↦ by
        rw [Real.norm_eq_abs]; dsimp only [F_mat]; rw [Finset.abs_prod]
        exact Finset.prod_congr rfl fun c₁ _ ↦ by
          rw [abs_mul, Finset.abs_prod, abs_of_nonneg (rowWeight_nonneg κ β L n₂ d (θ c₁))]
    simp_rw [h_abs]; dsimp only [μMat]
    rw [integral_fin_nat_prod_eq_prod
      (fun c₁ (r : Fin n₂ → Θ) ↦ (∏ c₂, |φ c₁ c₂ (r c₂)|) * rowWeight κ β L n₂ d r)]
    exact Finset.prod_congr rfl fun c₁ _ ↦ (integrable_and_integral_rowWeight hL_d
      (ψ := fun c₂ θ₀ ↦ |φ c₁ c₂ θ₀|) (fun c₂ ↦ continuous_abs.measurable.comp (hφ c₁ c₂)) d
      (fun a c₂ ↦ (hφ_int d a c₁ c₂).abs.congr (ae_of_all _ fun θ₀ ↦ by
        dsimp only; rw [abs_mul, abs_of_pos (boltzmannWeight_pos β (L d a) θ₀)]))
      (by simpa only [abs_abs] using hκ_int d c₁)).2
  have hF_int : Integrable F_mat (μMat.prod μD) :=
    (integrable_prod_iff' hF_m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun d ↦ Integrable.fin_nat_prod fun c₁ ↦ (h_row d c₁).1,
        by simp_rw [h_norm]; exact hD_int⟩
  have h_eq : ∀ θ : Fin n₁ → Fin n₂ → Θ,
      (∏ c₁ : Fin n₁, ∏ c₂ : Fin n₂, φ c₁ c₂ (θ c₁ c₂)) *
        replicatedUnnormDensity μD κ β L n₁ n₂ θ = ∫ d, F_mat (θ, d) ∂μD := fun θ ↦ by
    rw [replicatedUnnormDensity, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun d ↦ Finset.prod_mul_distrib.symm)
  change ∫ θ, (∏ c₁ : Fin n₁, ∏ c₂ : Fin n₂, φ c₁ c₂ (θ c₁ c₂)) *
    replicatedUnnormDensity μD κ β L n₁ n₂ θ ∂μMat = _
  simp_rw [h_eq]; rw [integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun d ↦ ?_); dsimp only [F_mat, μMat]
  rw [integral_fin_nat_prod_eq_prod
    (fun c₁ (r : Fin n₂ → Θ) ↦ (∏ c₂, φ c₁ c₂ (r c₂)) * rowWeight κ β L n₂ d r)]
  exact Finset.prod_congr rfl fun c₁ _ ↦ (h_row d c₁).2
private lemma tendsto_inner_mul_rpow {κ : ΩD → Measure ΩA}
    {Z g : ΩD × ΩA → ℝ} {r : ℝ} (hr : 0 < r) (hZ_pos : ∀ d a, 0 < Z (d, a))
    (hZ_meas : Measurable Z) (hg_meas : Measurable g)
    (hκ_g : ∀ d, Integrable (fun a ↦ |g (d, a)| * (Z (d, a) ^ r + Z (d, a) ^ (-r))) (κ d)) :
    ∀ d, Tendsto (fun p : ℝ × ℝ ↦ ∫ a, g (d, a) * Z (d, a) ^ p.2 ∂(κ d)) (𝓝 (0, 0))
      (𝓝 (∫ a, g (d, a) ∂(κ d))) := fun d ↦ by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a ↦ |g (d, a)| * (Z (d, a) ^ r + Z (d, a) ^ (-r)))
    (Eventually.of_forall fun p ↦ ((hg_meas.comp (measurable_const.prodMk measurable_id)).mul
      ((hZ_meas.comp (measurable_const.prodMk measurable_id)).pow_const p.2)).aestronglyMeasurable)
    ?_ (hκ_g d) ?_
  · filter_upwards [nhds_prod_abs_le_mem hr] with p hp; exact ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hZ_pos d a).le _)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_add_neg (hZ_pos d a) hp.2) (abs_nonneg _)
  · refine ae_of_all _ fun a ↦ ?_
    have h_pow : Tendsto (fun p : ℝ × ℝ ↦ Z (d, a) ^ p.2) (𝓝 (0, 0)) (𝓝 1) := by
      simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := Z (d, a))).rpow
        (continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))) (Or.inl (hZ_pos d a).ne')
    simpa only [mul_one] using (tendsto_const_nhds (x := g (d, a))).mul h_pow
omit [MeasurableSpace Θ] in
private lemma inner_rpow_pos_and_bounds {κ : ΩD → Measure ΩA} [∀ d, IsProbabilityMeasure (κ d)]
    {Z : ΩD → ΩA → ℝ} {r : ℝ} (hr : 0 < r) (hZ_pos : ∀ d a, 0 < Z d a)
    (hZ_meas : Measurable (fun p : ΩD × ΩA ↦ Z p.1 p.2))
    (hκ_r : ∀ d, Integrable (fun a ↦ (Z d a) ^ r) (κ d))
    (hκ_neg_r : ∀ d, Integrable (fun a ↦ (Z d a) ^ (-r)) (κ d)) :
    (∀ d n₂, |n₂| ≤ r → 0 < ∫ a, (Z d a) ^ n₂ ∂(κ d)) ∧
      (∀ d n₂, |n₂| ≤ r → ∫ a, (Z d a) ^ n₂ ∂(κ d) ≤ ∫ a, ((Z d a) ^ r + (Z d a) ^ (-r)) ∂(κ d)) ∧
      (∀ d n₂, |n₂| ≤ r → (∫ a, (Z d a) ^ n₂ ∂(κ d))⁻¹ ≤
        ∫ a, ((Z d a) ^ r + (Z d a) ^ (-r)) ∂(κ d)) ∧
      (∀ d, Tendsto (fun p : ℝ × ℝ ↦ ∫ a, (Z d a) ^ p.2 ∂(κ d)) (𝓝 (0, 0)) (𝓝 1)) := by
  have h_sum_int : ∀ d, Integrable (fun a ↦ (Z d a) ^ r + (Z d a) ^ (-r)) (κ d) :=
    fun d ↦ (hκ_r d).add (hκ_neg_r d)
  have h_int : ∀ d n₂, |n₂| ≤ r → Integrable (fun a ↦ (Z d a) ^ n₂) (κ d) := fun d n₂ hn₂ ↦
    (h_sum_int d).mono'
      ((hZ_meas.comp (measurable_const.prodMk measurable_id)).pow_const n₂).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_pos d a).le _)]
        exact rpow_le_rpow_add_neg (hZ_pos d a) hn₂)
  have h_ub : ∀ d n₂, |n₂| ≤ r → ∫ a, (Z d a) ^ n₂ ∂(κ d) ≤
      ∫ a, ((Z d a) ^ r + (Z d a) ^ (-r)) ∂(κ d) := fun d n₂ hn₂ ↦
    integral_mono (h_int d n₂ hn₂) (h_sum_int d) fun a ↦ rpow_le_rpow_add_neg (hZ_pos d a) hn₂
  have h_inv_ub : ∀ d n₂, |n₂| ≤ r → (∫ a, (Z d a) ^ n₂ ∂(κ d))⁻¹ ≤
      ∫ a, ((Z d a) ^ r + (Z d a) ^ (-r)) ∂(κ d) := fun d n₂ hn₂ ↦ by
    have h_eq : (fun a ↦ ((Z d a) ^ n₂)⁻¹) = fun a ↦ (Z d a) ^ (-n₂) :=
      funext fun a ↦ (Real.rpow_neg (hZ_pos d a).le _).symm
    refine (inv_integral_le_integral_inv (fun a ↦ Real.rpow_pos_of_pos (hZ_pos d a) _)
      (h_int d n₂ hn₂) (by rw [h_eq]; exact h_int d (-n₂) (by simpa [abs_neg] using hn₂))).trans ?_
    rw [h_eq]; exact h_ub d (-n₂) (by simpa [abs_neg] using hn₂)
  have h_lim := tendsto_inner_mul_rpow (κ := κ) (Z := fun p ↦ Z p.1 p.2) (g := fun _ ↦ (1 : ℝ))
    hr hZ_pos hZ_meas measurable_const (fun d ↦ by simpa only [abs_one, one_mul] using h_sum_int d)
  exact ⟨fun d n₂ hn₂ ↦ integral_pos_of_forall_pos (fun a ↦ Real.rpow_pos_of_pos (hZ_pos d a) _)
    (h_int d n₂ hn₂), h_ub, h_inv_ub,
    fun d ↦ by simpa only [one_mul, integral_const, probReal_univ, smul_eq_mul] using h_lim d⟩
private lemma abs_integral_mul_rpow_le {Z G : ΩD × ΩA → ℝ} {r : ℝ} (hZ_pos : ∀ d a, 0 < Z (d, a))
    (hZ_meas : Measurable Z) (hG : Measurable G) {κd : Measure ΩA} {d : ΩD} {n₂ : ℝ}
    (hn₂ : |n₂| ≤ r)
    (hκ_G : Integrable (fun a ↦ |G (d, a)| * (Z (d, a) ^ r + Z (d, a) ^ (-r))) κd) :
    |∫ a, G (d, a) * Z (d, a) ^ n₂ ∂κd| ≤
      ∫ a, |G (d, a)| * (Z (d, a) ^ r + Z (d, a) ^ (-r)) ∂κd := by
  have h_int : Integrable (fun a ↦ G (d, a) * Z (d, a) ^ n₂) κd := hκ_G.mono'
    ((hG.comp (measurable_const.prodMk measurable_id)).mul
      ((hZ_meas.comp (measurable_const.prodMk measurable_id)).pow_const n₂)).aestronglyMeasurable
    (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hZ_pos d a).le _)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_add_neg (hZ_pos d a) hn₂) (abs_nonneg _))
  refine (norm_integral_le_integral_norm _).trans (integral_mono h_int.norm hκ_G fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hZ_pos d a).le _)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_add_neg (hZ_pos d a) hn₂) (abs_nonneg _)
end MeasurableHelpers
end Helpers

/-! ### Normalization, finite-integer K-point correlations, and real replica limits -/

section MainTheorems
variable {ΩD ΩA Θ : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA] [MeasurableSpace Θ]
  {μD : Measure ΩD} [IsProbabilityMeasure μD] {κ : ΩD → Measure ΩA}
  [∀ d, IsProbabilityMeasure (κ d)] {μΘ : Measure Θ} {β : ℝ} {L : ΩD → ΩA → Θ → ℝ}

/-- Positivity of the replicated partition function when `\mu_\Theta \neq 0`. -/
theorem replicatedPartition_pos [NeZero μΘ] {n₁ n₂ : ℕ}
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_int : Integrable (fun d ↦ (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    0 < replicatedPartition μD κ μΘ β L n₁ n₂ :=
  integral_pos_of_forall_pos
    (fun d ↦ pow_pos ((partitionFunc_and_inner_pos hZ_int hκ_int).2 d) n₁) hD_int
variable [SigmaFinite μΘ]
/-- Integrating `replicatedUnnormDensity` over `\mu_\Theta^{\otimes (n_1 \times n_2)}` yields
`replicatedPartition`. -/
theorem integral_replicatedUnnormDensity_eq_replicatedPartition (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {n₁ n₂ : ℕ}
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_int : Integrable (fun d ↦ (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    ∫ θ, replicatedUnnormDensity μD κ β L n₁ n₂ θ
      ∂Measure.pi (fun _ : Fin n₁ ↦ Measure.pi (fun _ : Fin n₂ ↦ μΘ)) =
      replicatedPartition μD κ μΘ β L n₁ n₂ := by
  have h := integral_prod_replicatedUnnormDensity (μD := μD) hκ (μΘ := μΘ) (β := β) hL
    (φ := fun (_ : Fin n₁) (_ : Fin n₂) (_ : Θ) ↦ (1 : ℝ)) (fun _ _ ↦ measurable_const)
    (fun d a _ _ ↦ by simpa only [one_mul] using hZ_int d a)
    (fun d _ ↦ by simpa only [abs_one, one_mul, partitionFunc, Finset.prod_const,
      Finset.card_fin] using hκ_int d)
    (by simpa only [abs_one, one_mul, partitionFunc, Finset.prod_const, Finset.card_fin]
      using hD_int)
  simpa only [Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_fin,
    replicatedPartition, partitionFunc] using h
/-- The normalized replicated density integrates to `1` over the product reference space. -/
theorem integral_replicatedDensity_eq_one [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {n₁ n₂ : ℕ}
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_int : Integrable (fun d ↦ (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    ∫ θ, replicatedDensity μD κ μΘ β L n₁ n₂ θ
      ∂Measure.pi (fun _ : Fin n₁ ↦ Measure.pi (fun _ : Fin n₂ ↦ μΘ)) = 1 := by
  simp only [replicatedDensity, integral_div]
  rw [integral_replicatedUnnormDensity_eq_replicatedPartition hκ hL hZ_int hκ_int hD_int]
  exact div_self (replicatedPartition_pos hZ_int hκ_int hD_int).ne'
private lemma replicatedExpect_prod_ite_eq [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {n₁ n₂ K : ℕ}
    (S₁ : Finset (Fin n₁)) (hS₁ : S₁.card = K) {φ : Fin n₁ → Fin n₂ → Θ → ℝ}
    (hφ : ∀ c₁ c₂, Measurable (φ c₁ c₂)) {f : (Fin n₁ → Fin n₂ → Θ) → ℝ}
    (hf : ∀ θ, (∏ c₁ : Fin n₁, ∏ c₂ : Fin n₂, φ c₁ c₂ (θ c₁ c₂)) = f θ) {g_eval g_abs : ΩD → ΩA → ℝ}
    (h_eval : ∀ d a c₁, (∏ c₂ : Fin n₂, ∫ θ₀, φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀ ∂μΘ) =
      if c₁ ∈ S₁ then g_eval d a * (partitionFunc μΘ β (L d a)) ^ n₂
      else (partitionFunc μΘ β (L d a)) ^ n₂)
    (h_abs : ∀ d a c₁, (∏ c₂ : Fin n₂, ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ) =
      if c₁ ∈ S₁ then g_abs d a * (partitionFunc μΘ β (L d a)) ^ n₂
      else (partitionFunc μΘ β (L d a)) ^ n₂)
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hφ_int : ∀ d a c₁ c₂, Integrable (fun θ₀ ↦ φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hκ_abs : ∀ d, Integrable (fun a ↦ g_abs d a * (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_abs : Integrable (fun d ↦ ((∫ a, g_abs d a * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
      (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) ^ K *
      (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    replicatedExpect μD κ μΘ β L n₁ n₂ f = (1 / replicatedPartition μD κ μΘ β L n₁ n₂) *
      ∫ d, ((∫ a, g_eval d a * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
        (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) ^ K *
        (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := by
  let Z : ΩD → ΩA → ℝ := fun d a ↦ partitionFunc μΘ β (L d a)
  have hκ_pos := (partitionFunc_and_inner_pos hZ_int hκ_int).2
  have hκ_phi_int : ∀ d c₁, Integrable (fun a ↦ ∏ c₂ : Fin n₂,
      ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ) (κ d) := fun d c₁ ↦ by
    simp_rw [h_abs d _ c₁]; by_cases hc : c₁ ∈ S₁
    · simpa only [hc, ↓reduceIte] using hκ_abs d
    · simpa only [hc, ↓reduceIte] using hκ_int d
  have h_ite_int : ∀ (d : ΩD) (g : ΩD → ΩA → ℝ) (c₁ : Fin n₁),
      (∫ a, (if c₁ ∈ S₁ then g d a * (Z d a) ^ n₂ else (Z d a) ^ n₂) ∂(κ d)) =
      if c₁ ∈ S₁ then ∫ a, g d a * (Z d a) ^ n₂ ∂(κ d) else ∫ a, (Z d a) ^ n₂ ∂(κ d) :=
    fun d g c₁ ↦ by by_cases hc : c₁ ∈ S₁ <;> simp [hc]
  have hD_phi_int : Integrable (fun d ↦ ∏ c₁ : Fin n₁, ∫ a, ∏ c₂ : Fin n₂,
      ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ ∂(κ d)) μD := by
    have h_inner : ∀ d c₁, (∫ a, ∏ c₂ : Fin n₂,
        ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ ∂(κ d)) =
        if c₁ ∈ S₁ then ∫ a, g_abs d a * (Z d a) ^ n₂ ∂(κ d) else ∫ a, (Z d a) ^ n₂ ∂(κ d) :=
      fun d c₁ ↦ by simp_rw [h_abs d _ c₁]; exact h_ite_int d g_abs c₁
    simp_rw [h_inner]
    exact hD_abs.congr (ae_of_all _ fun d ↦ (prod_fin_mem_ite_eq S₁ hS₁ _ _ (hκ_pos d).ne').symm)
  have h_main := integral_prod_replicatedUnnormDensity (μD := μD) hκ (μΘ := μΘ) (β := β) hL
    hφ hφ_int hκ_phi_int hD_phi_int
  have h_expect : replicatedExpect μD κ μΘ β L n₁ n₂ f =
      (1 / replicatedPartition μD κ μΘ β L n₁ n₂) * ∫ θ,
        (∏ c₁ : Fin n₁, ∏ c₂ : Fin n₂, φ c₁ c₂ (θ c₁ c₂)) * replicatedUnnormDensity μD κ β L n₁ n₂ θ
        ∂Measure.pi (fun _ : Fin n₁ ↦ Measure.pi (fun _ : Fin n₂ ↦ μΘ)) := by
    simp only [replicatedExpect, replicatedDensity, ← hf, ← mul_div_assoc, integral_div]; ring
  rw [h_expect, h_main]; congr 1; refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
  have h_inner : ∀ c₁, (∫ a, ∏ c₂ : Fin n₂,
      ∫ θ₀, φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀ ∂μΘ ∂(κ d)) =
      if c₁ ∈ S₁ then ∫ a, g_eval d a * (Z d a) ^ n₂ ∂(κ d) else ∫ a, (Z d a) ^ n₂ ∂(κ d) :=
    fun c₁ ↦ by simp_rw [h_eval d _ c₁]; exact h_ite_int d g_eval c₁
  simp_rw [h_inner]
  exact prod_fin_mem_ite_eq S₁ hS₁ _ _ (hκ_pos d).ne'

/-- Exact generalized `K`-point correlation formula for replicas sharing outer index `b₁ : Fin n₁`
with pairwise distinct inner indices `a₂ : Fin K → Fin n₂`. -/
theorem replicatedExpect_kPoint_sameOuter [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {ψ : Θ → ℝ} (hψ : Measurable ψ)
    {n₁ n₂ K : ℕ} (b₁ : Fin n₁) {a₂ : Fin K → Fin n₂} (ha₂ : Function.Injective a₂)
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hψ_int : ∀ d a, Integrable (fun θ₀ ↦ ψ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hκ_ψ_int : ∀ d, Integrable (fun a ↦ (boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|)) ^ K *
      (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_ψ_int : Integrable (fun d ↦ ((∫ a, (boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|)) ^ K *
      (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) / (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) *
      (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    replicatedExpect μD κ μΘ β L n₁ n₂ (fun θ ↦ ∏ k : Fin K, ψ (θ b₁ (a₂ k))) =
      (1 / replicatedPartition μD κ μΘ β L n₁ n₂) * ∫ d,
        ((∫ a, (boltzmannExpect μΘ β (L d a) ψ) ^ K * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
          (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) *
          (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := by
  classical
  have hZ_pos := (partitionFunc_and_inner_pos hZ_int hκ_int).1
  let S : Finset (Fin n₂) := Finset.univ.image a₂
  have hS : S.card = K := by simpa [S] using Finset.card_image_of_injective Finset.univ ha₂
  let φ : Fin n₁ → Fin n₂ → Θ → ℝ := fun c₁ c₂ θ₀ ↦ if c₁ = b₁ ∧ c₂ ∈ S then ψ θ₀ else 1
  have h_prod : ∀ θ : Fin n₁ → Fin n₂ → Θ,
      (∏ c₁ : Fin n₁, ∏ c₂ : Fin n₂, φ c₁ c₂ (θ c₁ c₂)) = ∏ k : Fin K, ψ (θ b₁ (a₂ k)) := fun θ ↦ by
    have h_out : ∀ c₁, (∏ c₂, φ c₁ c₂ (θ c₁ c₂)) =
        if c₁ = b₁ then ∏ c₂ ∈ S, ψ (θ b₁ c₂) else 1 := fun c₁ ↦ by
      by_cases hc : c₁ = b₁
      · simp only [φ, hc, true_and, ↓reduceIte]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c₂ ↦ c₂ ∈ S),
          Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.prod_congr (g := fun c₂ ↦ ψ (θ b₁ c₂)) rfl fun x hx ↦ by
            simp only [hx, ↓reduceIte],
          Finset.prod_eq_one (s := Finset.univ.filter (fun c₂ ↦ ¬ c₂ ∈ S)) fun x hx ↦ by
            simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte], mul_one]
      · simp only [φ, hc, false_and, ↓reduceIte, Finset.prod_const_one]
    rw [Finset.prod_congr rfl (fun c₁ _ ↦ h_out c₁), Finset.prod_ite_eq']
    simp [S, Finset.prod_image fun x _ y _ hxy ↦ ha₂ hxy]
  have h_gen : ∀ (g : Θ → ℝ) (d : ΩD) (a : ΩA) (c₁ : Fin n₁),
      (∏ c₂ : Fin n₂, ∫ θ₀, (if c₁ = b₁ ∧ c₂ ∈ S then g θ₀ else 1) *
        boltzmannWeight β (L d a) θ₀ ∂μΘ) = if c₁ ∈ ({b₁} : Finset (Fin n₁)) then
        (boltzmannExpect μΘ β (L d a) g) ^ K * (partitionFunc μΘ β (L d a)) ^ n₂
      else (partitionFunc μΘ β (L d a)) ^ n₂ := fun g d a c₁ ↦ by
    by_cases hc : c₁ = b₁
    · subst hc; simp only [Finset.mem_singleton, ↓reduceIte, true_and]
      simpa [hS] using prod_subset_boltzmannExpect (μΘ := μΘ) (S := S) (g := g) d a (hZ_pos d a)
    · simp [Finset.mem_singleton, hc, partitionFunc]
  have h_abs : ∀ d a c₁, (∏ c₂ : Fin n₂, ∫ θ₀, |φ c₁ c₂ θ₀| * boltzmannWeight β (L d a) θ₀ ∂μΘ) =
      if c₁ ∈ ({b₁} : Finset (Fin n₁)) then (boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|)) ^ K *
        (partitionFunc μΘ β (L d a)) ^ n₂ else (partitionFunc μΘ β (L d a)) ^ n₂ := fun d a c₁ ↦ by
    simp_rw [show ∀ c₂ θ₀, |φ c₁ c₂ θ₀| = if c₁ = b₁ ∧ c₂ ∈ S then |ψ θ₀| else 1 from
      fun c₂ θ₀ ↦ by by_cases h : c₁ = b₁ ∧ c₂ ∈ S <;> simp [φ, h]]
    exact h_gen (fun θ₀ ↦ |ψ θ₀|) d a c₁
  have hφ_m : ∀ c₁ c₂, Measurable (φ c₁ c₂) := fun c₁ c₂ ↦ by
    by_cases h : c₁ = b₁ ∧ c₂ ∈ S
    · simpa only [φ, h, and_self, ↓reduceIte] using hψ
    · simpa only [φ, h, ↓reduceIte] using measurable_const
  have hφ_i := fun d a c₁ c₂ ↦ by
    by_cases hc : c₁ = b₁ ∧ c₂ ∈ S
    · exact (by simpa only [φ, hc, and_self, ↓reduceIte] using hψ_int d a :
        Integrable (fun θ₀ ↦ φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    · simpa only [φ, hc, ↓reduceIte, one_mul] using hZ_int d a
  simpa only [pow_one] using replicatedExpect_prod_ite_eq hκ hL ({b₁} : Finset (Fin n₁))
    (Finset.card_singleton b₁) hφ_m h_prod (fun d a c₁ ↦ h_gen ψ d a c₁) h_abs hZ_int hφ_i
    hκ_int hκ_ψ_int (by simpa only [pow_one] using hD_ψ_int)

/-- Exact generalized `K`-point correlation formula for replicas with pairwise distinct outer
indices `a₁ : Fin K → Fin n₁` and arbitrary inner indices `a₂ : Fin K → Fin n₂`. -/
theorem replicatedExpect_kPoint_diffOuter [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {ψ : Θ → ℝ} (hψ : Measurable ψ)
    {n₁ n₂ K : ℕ} {a₁ : Fin K → Fin n₁} (ha₁ : Function.Injective a₁) (a₂ : Fin K → Fin n₂)
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hψ_int : ∀ d a, Integrable (fun θ₀ ↦ ψ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hκ_ψ_int : ∀ d, Integrable (fun a ↦ boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|) *
      (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_ψ_int : Integrable (fun d ↦ ((∫ a, boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|) *
      (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) / (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) ^
      K * (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    replicatedExpect μD κ μΘ β L n₁ n₂ (fun θ ↦ ∏ k : Fin K, ψ (θ (a₁ k) (a₂ k))) =
      (1 / replicatedPartition μD κ μΘ β L n₁ n₂) * ∫ d,
        ((∫ a, boltzmannExpect μΘ β (L d a) ψ * (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) /
          (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) ^ K *
          (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := by
  classical
  have hZ_pos := (partitionFunc_and_inner_pos hZ_int hκ_int).1
  let S₁ : Finset (Fin n₁) := Finset.univ.image a₁
  have hS₁ : S₁.card = K := by simpa [S₁] using Finset.card_image_of_injective Finset.univ ha₁
  let φ : Fin n₁ → Fin n₂ → Θ → ℝ :=
    fun c₁ c₂ θ₀ ↦ ∏ _k ∈ Finset.univ.filter (fun k ↦ a₁ k = c₁ ∧ a₂ k = c₂), ψ θ₀
  have h_prod : ∀ θ : Fin n₁ → Fin n₂ → Θ,
      (∏ c₁ : Fin n₁, ∏ c₂ : Fin n₂, φ c₁ c₂ (θ c₁ c₂)) = ∏ k : Fin K, ψ (θ (a₁ k) (a₂ k)) := by
    intro θ
    have h_step1 : ∀ c₁, (∏ c₂, φ c₁ c₂ (θ c₁ c₂)) =
        ∏ k ∈ Finset.univ.filter (fun k ↦ a₁ k = c₁), ψ (θ c₁ (a₂ k)) := fun c₁ ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ.filter (fun k ↦ a₁ k = c₁))
        (t := (Finset.univ : Finset (Fin n₂))) (g := a₂) (fun k _ ↦ Finset.mem_univ (a₂ k))
        (fun k ↦ ψ (θ c₁ (a₂ k)))]
      exact Finset.prod_congr rfl fun c₂ _ ↦ by
        rw [Finset.filter_filter]
        exact Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.2]
    simp_rw [h_step1, ← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin K)))
      (t := (Finset.univ : Finset (Fin n₁))) (g := a₁) (fun k _ ↦ Finset.mem_univ (a₁ k))
      (fun k ↦ ψ (θ (a₁ k) (a₂ k)))]
    exact Finset.prod_congr rfl fun c₁ _ ↦ Finset.prod_congr rfl fun k hk ↦ by
      rw [(Finset.mem_filter.mp hk).2]
  have hφ_c1 : ∀ c₁ ∈ S₁, ∃ k₀ : Fin K,
      ∀ c₂ θ₀, φ c₁ c₂ θ₀ = if c₂ = a₂ k₀ then ψ θ₀ else 1 := fun c₁ hc₁ ↦ by
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hc₁; refine ⟨k₀, fun c₂ θ₀ ↦ ?_⟩
    have hf : Finset.univ.filter (fun k ↦ a₁ k = c₁ ∧ a₂ k = c₂) =
        if c₂ = a₂ k₀ then {k₀} else ∅ := by
      ext k
      by_cases hc₂ : c₂ = a₂ k₀ <;>
        simp only [hc₂, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      · exact ⟨fun hk ↦ ha₁ (hk.1.trans hk₀.symm), fun hk ↦ by subst hk; exact ⟨hk₀, rfl⟩⟩
      · intro hka hkb; exact hc₂ (hkb.symm.trans (congrArg a₂ (ha₁ (hka.trans hk₀.symm))))
    dsimp only [φ]; rw [hf]; by_cases hc₂ : c₂ = a₂ k₀ <;> simp [hc₂]
  have hφ_not : ∀ c₁ ∉ S₁, ∀ c₂ θ₀, φ c₁ c₂ θ₀ = 1 := fun c₁ hc₁ c₂ θ₀ ↦ by
    have hf : Finset.univ.filter (fun k ↦ a₁ k = c₁ ∧ a₂ k = c₂) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hka _; exact hc₁ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hka⟩)
    simp only [φ, hf, Finset.prod_empty]
  have h_gen : ∀ (F : Fin n₁ → Fin n₂ → Θ → ℝ) (g : Θ → ℝ),
      (∀ c₁ ∈ S₁, ∃ k₀ : Fin K, ∀ c₂ θ₀, F c₁ c₂ θ₀ = if c₂ ∈ ({a₂ k₀} : Finset (Fin n₂))
        then g θ₀ else 1) → (∀ c₁ ∉ S₁, ∀ c₂ θ₀, F c₁ c₂ θ₀ = 1) → ∀ d a c₁,
      (∏ c₂ : Fin n₂, ∫ θ₀, F c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀ ∂μΘ) =
        if c₁ ∈ S₁ then boltzmannExpect μΘ β (L d a) g * (partitionFunc μΘ β (L d a)) ^ n₂
        else (partitionFunc μΘ β (L d a)) ^ n₂ := fun F g h_in h_out d a c₁ ↦ by
    by_cases hc₁ : c₁ ∈ S₁
    · obtain ⟨k₀, hk₀_eq⟩ := h_in c₁ hc₁; simp only [hc₁, ↓reduceIte, hk₀_eq]
      simpa using prod_subset_boltzmannExpect (μΘ := μΘ) (S := {a₂ k₀}) (g := g) d a (hZ_pos d a)
    · simp [hc₁, h_out c₁ hc₁, partitionFunc]
  have hφ_i : ∀ d a c₁ c₂, Integrable (fun θ₀ ↦ φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ :=
    fun d a c₁ c₂ ↦ by
      by_cases hc₁ : c₁ ∈ S₁
      · obtain ⟨k₀, hk₀_eq⟩ := hφ_c1 c₁ hc₁
        rw [show (fun θ₀ ↦ φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀) =
          fun θ₀ ↦ (if c₂ = a₂ k₀ then ψ θ₀ else 1) * boltzmannWeight β (L d a) θ₀ from
          funext fun θ₀ ↦ by rw [hk₀_eq c₂]]
        by_cases hc₂ : c₂ = a₂ k₀
        · simpa only [hc₂, ↓reduceIte] using hψ_int d a
        · simpa only [hc₂, ↓reduceIte, one_mul] using hZ_int d a
      · rw [show (fun θ₀ ↦ φ c₁ c₂ θ₀ * boltzmannWeight β (L d a) θ₀) =
          boltzmannWeight β (L d a) from funext fun θ₀ ↦ by rw [hφ_not c₁ hc₁ c₂ θ₀, one_mul]]
        exact hZ_int d a
  refine replicatedExpect_prod_ite_eq hκ hL S₁ hS₁
    (fun c₁ c₂ ↦ Finset.measurable_prod _ fun _ _ ↦ hψ) h_prod
    (h_gen φ ψ (fun c₁ hc₁ ↦ by
      obtain ⟨k₀, hk⟩ := hφ_c1 c₁ hc₁; exact ⟨k₀, fun c₂ θ₀ ↦ by simpa using hk c₂ θ₀⟩) hφ_not)
    (h_gen (fun c₁ c₂ θ₀ ↦ |φ c₁ c₂ θ₀|) (fun θ₀ ↦ |ψ θ₀|) (fun c₁ hc₁ ↦ by
      obtain ⟨k₀, hk⟩ := hφ_c1 c₁ hc₁
      exact ⟨k₀, fun c₂ θ₀ ↦ by rw [hk c₂ θ₀]; by_cases h : c₂ = a₂ k₀ <;> simp [h]⟩)
      (fun c₁ hc₁ c₂ θ₀ ↦ by simp [hφ_not c₁ hc₁ c₂ θ₀]))
    hZ_int hφ_i hκ_int hκ_ψ_int hD_ψ_int
/-- At natural numbers `(n₁, n₂)`, `replicaContSameOuter` agrees with the exact finite-integer
same-outer-index `K`-point correlation expectation. -/
theorem replicaContSameOuter_nat [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {ψ : Θ → ℝ} (hψ : Measurable ψ)
    {n₁ n₂ K : ℕ} (b₁ : Fin n₁) {a₂ : Fin K → Fin n₂} (ha₂ : Function.Injective a₂)
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hψ_int : ∀ d a, Integrable (fun θ₀ ↦ ψ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hκ_ψ_int : ∀ d, Integrable (fun a ↦ (boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|)) ^ K *
      (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_ψ_int : Integrable (fun d ↦ ((∫ a, (boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|)) ^ K *
      (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) / (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) *
      (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    replicaContSameOuter μD κ μΘ β L ψ K (n₁ : ℝ) (n₂ : ℝ) =
      replicatedExpect μD κ μΘ β L n₁ n₂ (fun θ ↦ ∏ k : Fin K, ψ (θ b₁ (a₂ k))) := by
  rw [replicatedExpect_kPoint_sameOuter hκ hL hψ b₁ ha₂ hZ_int hψ_int hκ_int hκ_ψ_int hD_ψ_int]
  simp only [replicaContSameOuter, replicatedPartitionReal_nat, Real.rpow_natCast]
/-- At natural numbers `(n₁, n₂)`, `replicaContDiffOuter` agrees with the exact finite-integer
distinct-outer-index `K`-point correlation expectation. -/
theorem replicaContDiffOuter_nat [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {ψ : Θ → ℝ} (hψ : Measurable ψ)
    {n₁ n₂ K : ℕ} {a₁ : Fin K → Fin n₁} (ha₁ : Function.Injective a₁) (a₂ : Fin K → Fin n₂)
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hψ_int : ∀ d a, Integrable (fun θ₀ ↦ ψ θ₀ * boltzmannWeight β (L d a) θ₀) μΘ)
    (hκ_int : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hκ_ψ_int : ∀ d, Integrable (fun a ↦ boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|) *
      (partitionFunc μΘ β (L d a)) ^ n₂) (κ d))
    (hD_ψ_int : Integrable (fun d ↦ ((∫ a, boltzmannExpect μΘ β (L d a) (fun θ₀ ↦ |ψ θ₀|) *
      (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) / (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d))) ^
      K * (∫ a, (partitionFunc μΘ β (L d a)) ^ n₂ ∂(κ d)) ^ n₁) μD) :
    replicaContDiffOuter μD κ μΘ β L ψ K (n₁ : ℝ) (n₂ : ℝ) =
      replicatedExpect μD κ μΘ β L n₁ n₂ (fun θ ↦ ∏ k : Fin K, ψ (θ (a₁ k) (a₂ k))) := by
  rw [replicatedExpect_kPoint_diffOuter hκ hL hψ ha₁ a₂ hZ_int hψ_int hκ_int hκ_ψ_int hD_ψ_int]
  simp only [replicaContDiffOuter, replicatedPartitionReal_nat, Real.rpow_natCast]

/-- As `(n₁, n₂) → (0, 0)`, `replicatedPartitionReal` converges to `1` by dominated convergence. -/
theorem tendsto_replicatedPartitionReal [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {r : ℝ} (hr : 0 < r)
    (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hκ_r : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ r) (κ d))
    (hκ_neg_r : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ (-r)) (κ d))
    (hD_B : Integrable (fun d ↦ ∫ a,
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) μD) :
    Tendsto (fun p : ℝ × ℝ ↦ replicatedPartitionReal μD κ μΘ β L p.1 p.2) (𝓝 (0, 0)) (𝓝 1) := by
  let κK : Kernel ΩD ΩA := ⟨κ, hκ⟩
  have hκK : IsMarkovKernel κK := ⟨inferInstance⟩
  have hZ_meas := (stronglyMeasurable_partitionFunc (μΘ := μΘ) (β := β) hL).measurable
  obtain ⟨h_pos_n₂, h_ub, h_inv_ub, h_lim⟩ :=
    inner_rpow_pos_and_bounds hr (fun d a ↦ partitionFunc_pos (hZ_int d a)) hZ_meas hκ_r hκ_neg_r
  have h_lim1 : ∫ _ : ΩD, (1 : ℝ) ∂μD = 1 := by simp
  dsimp only [replicatedPartitionReal]; rw [← h_lim1]
  refine tendsto_integral_filter_of_dominated_convergence (fun d ↦ 1 + 2 * ∫ a,
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d))
    (Eventually.of_forall fun p : ℝ × ℝ ↦
      (((hZ_meas.pow_const p.2).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κK)).measurable.pow_const p.1).aestronglyMeasurable)
    (by
      filter_upwards [nhds_prod_abs_le_mem hr] with p hp
      exact ae_of_all _ fun d ↦ by
        have ht := h_pos_n₂ d p.2 hp.2; rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
        linarith [rpow_le_one_add_add_inv ht hp.1, h_ub d p.2 hp.2, h_inv_ub d p.2 hp.2])
    ((integrable_const _).add (hD_B.const_mul 2)) (ae_of_all _ fun d ↦ by
      simpa only [Real.rpow_zero] using
        (h_lim d).rpow (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))) (Or.inl one_ne_zero))
omit [MeasurableSpace Θ] [SigmaFinite μΘ] [IsProbabilityMeasure μD] in
private lemma tendsto_replicaCont_pow (hκ : Measurable κ) {Z : ΩD → ΩA → ℝ}
    (hZ_pos : ∀ d a, 0 < Z d a) (hZ_meas : Measurable (fun p : ΩD × ΩA ↦ Z p.1 p.2))
    {G : ΩD × ΩA → ℝ} (hG : Measurable G) {M : ℕ} {r : ℝ} (hr : 0 < r)
    (h_pos_n₂ : ∀ d n₂, |n₂| ≤ r → 0 < ∫ a, (Z d a) ^ n₂ ∂(κ d))
    (h_lim_den : ∀ d, Tendsto (fun p : ℝ × ℝ ↦ ∫ a, (Z d a) ^ p.2 ∂(κ d)) (𝓝 (0, 0)) (𝓝 1))
    {part : ℝ → ℝ → ℝ} (h_part_lim : Tendsto (fun p : ℝ × ℝ ↦ part p.1 p.2) (𝓝 (0, 0)) (𝓝 1))
    (hκ_G : ∀ d, Integrable (fun a ↦ |G (d, a)| * ((Z d a) ^ r + (Z d a) ^ (-r))) (κ d))
    {bound : ΩD → ℝ} (h_bound_int : Integrable bound μD)
    (h_bound_le : ∀ p : ℝ × ℝ, |p.1| ≤ 1 → |p.2| ≤ r → ∀ d,
      |∫ a, G (d, a) * (Z d a) ^ p.2 ∂(κ d)| ^ M *
        (∫ a, (Z d a) ^ p.2 ∂(κ d)) ^ (p.1 - (M : ℝ)) ≤ bound d) :
    Tendsto (fun p : ℝ × ℝ ↦ (1 / part p.1 p.2) * ∫ d, ((∫ a, G (d, a) * (Z d a) ^ p.2 ∂(κ d)) /
      (∫ a, (Z d a) ^ p.2 ∂(κ d))) ^ M * (∫ a, (Z d a) ^ p.2 ∂(κ d)) ^ p.1 ∂μD)
      (𝓝 (0, 0)) (𝓝 (∫ d, (∫ a, G (d, a) ∂(κ d)) ^ M ∂μD)) := by
  let κK : Kernel ΩD ΩA := ⟨κ, hκ⟩
  have hκK : IsMarkovKernel κK := ⟨inferInstance⟩
  have h_part : Tendsto (fun p : ℝ × ℝ ↦ 1 / part p.1 p.2) (𝓝 (0, 0)) (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := (1 : ℝ))).div h_part_lim
      one_ne_zero
  have h_num_lim := tendsto_inner_mul_rpow (κ := κ) (Z := fun p ↦ Z p.1 p.2) (g := G) hr hZ_pos
    hZ_meas hG hκ_G
  have h_outer : Tendsto (fun p : ℝ × ℝ ↦ ∫ d, ((∫ a, G (d, a) * (Z d a) ^ p.2 ∂(κ d)) /
      (∫ a, (Z d a) ^ p.2 ∂(κ d))) ^ M * (∫ a, (Z d a) ^ p.2 ∂(κ d)) ^ p.1 ∂μD)
      (𝓝 (0, 0)) (𝓝 (∫ d, (∫ a, G (d, a) ∂(κ d)) ^ M ∂μD)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ h_bound_int ?_
    · refine Eventually.of_forall fun p ↦ ?_
      have h1 := (hG.mul (hZ_meas.pow_const p.2)).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κK)
      have h2 := (hZ_meas.pow_const p.2).stronglyMeasurable.integral_kernel_prod_right' (κ := κK)
      exact (((h1.measurable.div h2.measurable).pow_const M).mul
        (h2.measurable.pow_const p.1)).aestronglyMeasurable
    · filter_upwards [nhds_prod_abs_le_mem hr] with p hp; refine ae_of_all _ fun d ↦ ?_
      have ht_pos := h_pos_n₂ d p.2 hp.2
      rw [show ((∫ a, G (d, a) * (Z d a) ^ p.2 ∂(κ d)) / (∫ a, (Z d a) ^ p.2 ∂(κ d))) ^ M *
          (∫ a, (Z d a) ^ p.2 ∂(κ d)) ^ p.1 = (∫ a, G (d, a) * (Z d a) ^ p.2 ∂(κ d)) ^ M *
          (∫ a, (Z d a) ^ p.2 ∂(κ d)) ^ (p.1 - (M : ℝ)) by
        rw [div_pow, div_eq_mul_inv, mul_assoc]; congr 1
        rw [← Real.rpow_natCast _ M, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos,
          add_comm (-(M : ℝ)), sub_eq_add_neg],
        Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      exact h_bound_le p hp.1 hp.2 d
    · refine ae_of_all _ fun d ↦ ?_
      have h_pow : Tendsto (fun p : ℝ × ℝ ↦ (∫ a, (Z d a) ^ p.2 ∂(κ d)) ^ p.1)
          (𝓝 (0, 0)) (𝓝 1) := by
        simpa only [Real.rpow_zero] using
          (h_lim_den d).rpow (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))) (Or.inl one_ne_zero)
      have h_rat : Tendsto (fun p : ℝ × ℝ ↦ ((∫ a, G (d, a) * (Z d a) ^ p.2 ∂(κ d)) /
          (∫ a, (Z d a) ^ p.2 ∂(κ d))) ^ M) (𝓝 (0, 0)) (𝓝 ((∫ a, G (d, a) ∂(κ d)) ^ M)) := by
        simpa only [Pi.div_apply, div_one] using
          (((h_num_lim d).div (h_lim_den d) one_ne_zero).pow M)
      simpa only [mul_one] using h_rat.mul h_pow
  simpa only [one_mul] using h_part.mul h_outer
/-- As `(n₁, n₂) → (0, 0)`, `replicaContSameOuter` converges to
`\mathbb{E}_D[\mathbb{E}_{D^*|D}[\langle \psi \rangle^K]]` by dominated convergence. -/
theorem tendsto_replicaContSameOuter [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {ψ : Θ → ℝ} (hψ : Measurable ψ)
    {K : ℕ} {r : ℝ} (hr : 0 < r) (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hκ_r : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ r) (κ d))
    (hκ_neg_r : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ (-r)) (κ d))
    (hD_B : Integrable (fun d ↦ ∫ a,
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) μD)
    (hκ_ψ : ∀ d, Integrable (fun a ↦ |boltzmannExpect μΘ β (L d a) ψ| ^ K *
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r))) (κ d))
    (hD_ψ : Integrable (fun d ↦ (∫ a, |boltzmannExpect μΘ β (L d a) ψ| ^ K *
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) *
      (1 + (∫ a, ((partitionFunc μΘ β (L d a)) ^ r +
        (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) ^ 2)) μD) :
    Tendsto (fun p : ℝ × ℝ ↦ replicaContSameOuter μD κ μΘ β L ψ K p.1 p.2)
      (𝓝 (0, 0)) (𝓝 (∫ d, ∫ a, (boltzmannExpect μΘ β (L d a) ψ) ^ K ∂(κ d) ∂μD)) := by
  let Z : ΩD → ΩA → ℝ := fun d a ↦ partitionFunc μΘ β (L d a)
  have hZ_pos : ∀ d a, 0 < Z d a := fun d a ↦ partitionFunc_pos (hZ_int d a)
  have hZ_meas : Measurable (fun p : ΩD × ΩA ↦ Z p.1 p.2) :=
    (stronglyMeasurable_partitionFunc (μΘ := μΘ) (β := β) hL).measurable
  have hE_meas := measurable_boltzmannExpect (μΘ := μΘ) (β := β) hL hψ
  obtain ⟨h_pos_n₂, _, h_inv_ub, h_lim_den⟩ :=
    inner_rpow_pos_and_bounds hr hZ_pos hZ_meas hκ_r hκ_neg_r
  have h_res := tendsto_replicaCont_pow hκ hZ_pos hZ_meas
    (G := fun p ↦ (boltzmannExpect μΘ β (L p.1 p.2) ψ) ^ K) (hE_meas.pow_const K) (M := 1) hr
    h_pos_n₂ h_lim_den (tendsto_replicatedPartitionReal hκ hL hr hZ_int hκ_r hκ_neg_r hD_B)
    (fun d ↦ by simpa only [abs_pow] using hκ_ψ d) hD_ψ fun p hp1 hp2 d ↦ by
      have ht_pos := h_pos_n₂ d p.2 hp2
      have h_num : |∫ a, boltzmannExpect μΘ β (L d a) ψ ^ K * Z d a ^ p.2 ∂(κ d)| ^ 1 ≤
          ∫ a, |boltzmannExpect μΘ β (L d a) ψ| ^ K * (Z d a ^ r + Z d a ^ (-r)) ∂(κ d) := by
        simpa only [pow_one, abs_pow] using abs_integral_mul_rpow_le (Z := fun q ↦ Z q.1 q.2)
          (G := fun q ↦ (boltzmannExpect μΘ β (L q.1 q.2) ψ) ^ K) hZ_pos hZ_meas
          (hE_meas.pow_const K) hp2 (by simpa only [abs_pow] using hκ_ψ d)
      let t := ∫ a, (Z d a) ^ p.2 ∂(κ d)
      have h_exp : t ^ (p.1 - ((1 : ℕ) : ℝ)) ≤
          1 + (∫ a, (Z d a ^ r + Z d a ^ (-r)) ∂(κ d)) ^ 2 := by
        have h1 := rpow_le_one_add_pow (1 - p.1) (m := 2) (inv_pos.mpr ht_pos)
          (by linarith [(abs_le.mp hp1).2]) (by push_cast; linarith [(abs_le.mp hp1).1])
        rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_sub] at h1
        simp only [Nat.cast_one]
        linarith [pow_le_pow_left₀ (inv_pos.mpr ht_pos).le (h_inv_ub d p.2 hp2) 2]
      exact mul_le_mul h_num h_exp (Real.rpow_nonneg ht_pos.le _) (integral_nonneg fun a ↦
        mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg (hZ_pos d a).le _)
          (Real.rpow_nonneg (hZ_pos d a).le _)))
  simpa [replicaContSameOuter] using h_res
/-- As `(n₁, n₂) → (0, 0)`, `replicaContDiffOuter` converges to
`\mathbb{E}_D[(\mathbb{E}_{D^*|D}[\langle \psi \rangle])^K]` by dominated convergence. -/
theorem tendsto_replicaContDiffOuter [NeZero μΘ] (hκ : Measurable κ)
    (hL : Measurable (fun p : ΩD × ΩA × Θ ↦ L p.1 p.2.1 p.2.2)) {ψ : Θ → ℝ} (hψ : Measurable ψ)
    {K : ℕ} {r : ℝ} (hr : 0 < r) (hZ_int : ∀ d a, Integrable (boltzmannWeight β (L d a)) μΘ)
    (hκ_r : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ r) (κ d))
    (hκ_neg_r : ∀ d, Integrable (fun a ↦ (partitionFunc μΘ β (L d a)) ^ (-r)) (κ d))
    (hD_B : Integrable (fun d ↦ ∫ a,
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) μD)
    (hκ_ψ : ∀ d, Integrable (fun a ↦ |boltzmannExpect μΘ β (L d a) ψ| *
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r))) (κ d))
    (hD_ψ : Integrable (fun d ↦ (∫ a, |boltzmannExpect μΘ β (L d a) ψ| *
      ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) ^ K *
      (2 + (∫ a, ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) +
        (∫ a, ((partitionFunc μΘ β (L d a)) ^ r + (partitionFunc μΘ β (L d a)) ^ (-r)) ∂(κ d)) ^
          (K + 1))) μD) :
    Tendsto (fun p : ℝ × ℝ ↦ replicaContDiffOuter μD κ μΘ β L ψ K p.1 p.2)
      (𝓝 (0, 0)) (𝓝 (∫ d, (∫ a, boltzmannExpect μΘ β (L d a) ψ ∂(κ d)) ^ K ∂μD)) := by
  let Z : ΩD → ΩA → ℝ := fun d a ↦ partitionFunc μΘ β (L d a)
  have hZ_pos : ∀ d a, 0 < Z d a := fun d a ↦ partitionFunc_pos (hZ_int d a)
  have hZ_meas : Measurable (fun p : ΩD × ΩA ↦ Z p.1 p.2) :=
    (stronglyMeasurable_partitionFunc (μΘ := μΘ) (β := β) hL).measurable
  have hE_meas := measurable_boltzmannExpect (μΘ := μΘ) (β := β) hL hψ
  obtain ⟨h_pos_n₂, h_ub, h_inv_ub, h_lim_den⟩ :=
    inner_rpow_pos_and_bounds hr hZ_pos hZ_meas hκ_r hκ_neg_r
  simpa [replicaContDiffOuter] using tendsto_replicaCont_pow hκ hZ_pos hZ_meas
    (G := fun p ↦ boltzmannExpect μΘ β (L p.1 p.2) ψ) hE_meas (M := K) hr h_pos_n₂ h_lim_den
    (tendsto_replicatedPartitionReal hκ hL hr hZ_int hκ_r hκ_neg_r hD_B) hκ_ψ hD_ψ
    fun p hp1 hp2 d ↦ by
      have ht_pos := h_pos_n₂ d p.2 hp2
      have h_num := pow_le_pow_left₀ (abs_nonneg _)
        (abs_integral_mul_rpow_le hZ_pos hZ_meas hE_meas hp2 (hκ_ψ d)) K
      have h_exp : (∫ a, Z d a ^ p.2 ∂(κ d)) ^ (p.1 - (K : ℝ)) ≤
          2 + (∫ a, (Z d a ^ r + Z d a ^ (-r)) ∂(κ d)) +
            (∫ a, (Z d a ^ r + Z d a ^ (-r)) ∂(κ d)) ^ (K + 1) := by
        linarith [rpow_sub_nat_le_of_abs_le_one ht_pos hp1 K, h_ub d p.2 hp2,
          pow_le_pow_left₀ (inv_pos.mpr ht_pos).le (h_inv_ub d p.2 hp2) (K + 1)]
      exact mul_le_mul h_num h_exp (Real.rpow_nonneg ht_pos.le _)
        (pow_nonneg (integral_nonneg fun a ↦ mul_nonneg (abs_nonneg _)
          (add_nonneg (Real.rpow_nonneg (hZ_pos d a).le _)
            (Real.rpow_nonneg (hZ_pos d a).le _))) K)
end MainTheorems

/-! ### Compact-interval Weierstrass moment-method theorem -/

section MomentMethod
private lemma integrable_comp_of_continuousOn_Icc {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [IsFiniteMeasure μX] {W : X → ℝ} (hW : Measurable W) {a b : ℝ} (hW_mem : ∀ ω, W ω ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) : Integrable (fun ω ↦ g (W ω)) μX := by
  let gMap : C(Set.Icc a b, ℝ) := ⟨fun x ↦ g x, continuousOn_iff_continuous_domRestrict.mp hg⟩
  have hw : Measurable (fun ω ↦ (⟨W ω, hW_mem ω⟩ : Set.Icc a b)) := hW.subtype_mk
  exact (integrable_const ‖gMap‖).mono' (gMap.continuous.measurable.comp hw).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ContinuousMap.norm_coe_le_norm gMap ⟨W ω, hW_mem ω⟩)
private lemma abs_integral_sub_le_of_Icc {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [IsProbabilityMeasure μX] {W : X → ℝ} (hW : Measurable W) {a b δ : ℝ}
    (hW_mem : ∀ ω, W ω ∈ Set.Icc a b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hfg : ∀ x ∈ Set.Icc a b, |f x - g x| ≤ δ) :
    |(∫ ω, f (W ω) ∂μX) - ∫ ω, g (W ω) ∂μX| ≤ δ := by
  have hf_int := integrable_comp_of_continuousOn_Icc μX hW hW_mem hf
  have hg_int := integrable_comp_of_continuousOn_Icc μX hW hW_mem hg
  rw [← integral_sub hf_int hg_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono (hf_int.sub hg_int).norm (integrable_const δ) fun ω ↦ ?_).trans_eq
      (by simp [integral_const, probReal_univ])
  rw [Real.norm_eq_abs]; exact hfg (W ω) (hW_mem ω)
private lemma integrable_and_integral_sum_pow {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [IsFiniteMeasure μX] {W : X → ℝ} (hW : Measurable W) {a b : ℝ} (hW_mem : ∀ ω, W ω ∈ Set.Icc a b)
    (c : ℕ → ℝ) (n : ℕ) : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, c k * (W ω) ^ k) μX ∧
      (∫ ω, (∑ k ∈ Finset.range n, c k * (W ω) ^ k) ∂μX =
        ∑ k ∈ Finset.range n, c k * ∫ ω, (W ω) ^ k ∂μX) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_term : Integrable (fun ω ↦ c n * (W ω) ^ n) μX :=
      (integrable_comp_of_continuousOn_Icc μX hW hW_mem
        (continuous_pow n).continuousOn).const_mul (c n)
    simp_rw [Finset.sum_range_succ]
    exact ⟨ih.1.add h_term, by rw [integral_add ih.1 h_term, ih.2, integral_const_mul]⟩
private lemma tendsto_sum_range {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hu : ∀ k, Tendsto (u k) atTop (𝓝 (v k))) (n : ℕ) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range n, u k N) atTop (𝓝 (∑ k ∈ Finset.range n, v k)) := by
  induction n with
  | zero => simp
  | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hu n)

/-- Compact-interval Weierstrass moment-method convergence: if measurable random variables
`Y N : Ω_N N → ℝ` and `Z : Ω → ℝ` taking values in `[a, b]` (`a ≤ b`) on probability spaces have
converging integer moments `∫ ω, (Y N ω) ^ K ∂(μ N) → ∫ ω, (Z ω) ^ K ∂ν` as `N → ∞` for every
`K : ℕ`, then `∫ ω, φ (Y N ω) ∂(μ N) → ∫ ω, φ (Z ω) ∂ν` for every `φ : ℝ → ℝ` continuous on
`[a, b]`. -/
theorem tendsto_integral_comp_of_tendsto_moments_Icc
    {Ω_N : ℕ → Type*} [∀ N, MeasurableSpace (Ω_N N)] (μ : ∀ N, Measure (Ω_N N))
    [∀ N, IsProbabilityMeasure (μ N)] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {Y : ∀ N, Ω_N N → ℝ} (hY : ∀ N, Measurable (Y N)) {Z : Ω → ℝ}
    (hZ : Measurable Z) {a b : ℝ} (hab : a ≤ b) (hY_mem : ∀ N ω, Y N ω ∈ Set.Icc a b)
    (hZ_mem : ∀ ω, Z ω ∈ Set.Icc a b)
    (hmom : ∀ K : ℕ, Tendsto (fun N ↦ ∫ ω, (Y N ω) ^ K ∂(μ N)) atTop (𝓝 (∫ ω, (Z ω) ^ K ∂ν)))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) :
    Tendsto (fun N ↦ ∫ ω, φ (Y N ω) ∂(μ N)) atTop (𝓝 (∫ ω, φ (Z ω) ∂ν)) := by
  have hne : Nonempty (Set.Icc a b) := (Set.nonempty_Icc.mpr hab).to_subtype
  let φMap : C(Set.Icc a b, ℝ) := ⟨fun x ↦ φ x, continuousOn_iff_continuous_domRestrict.mp hφ⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨p, hp_norm⟩ := exists_polynomial_near_continuousMap a b φMap (ε / 3) (by positivity)
  have hp : ∀ x ∈ Set.Icc a b, |p.eval x - φ x| < ε / 3 := fun x hx ↦ by
    have hp_pt := (ContinuousMap.norm_lt_iff_of_nonempty _).mp hp_norm ⟨x, hx⟩
    have h_app : φMap ⟨x, hx⟩ = φ x := rfl
    simpa only [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, h_app, Real.norm_eq_abs] using hp_pt
  have hp_cont : ContinuousOn (fun x ↦ p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  have h_poly : Tendsto (fun N ↦ ∫ ω, p.eval (Y N ω) ∂(μ N)) atTop (𝓝 (∫ ω, p.eval (Z ω) ∂ν)) := by
    rw [show (fun N ↦ ∫ ω, p.eval (Y N ω) ∂(μ N)) = fun N ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ∫ ω, (Y N ω) ^ k ∂(μ N) from funext fun N ↦ by
      simp_rw [Polynomial.eval_eq_sum_range]
      exact (integrable_and_integral_sum_pow (μ N) (hY N) (hY_mem N) p.coeff (p.natDegree + 1)).2,
      show ∫ ω, p.eval (Z ω) ∂ν = ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ∫ ω, (Z ω) ^ k ∂ν by
      simp_rw [Polynomial.eval_eq_sum_range]
      exact (integrable_and_integral_sum_pow ν hZ hZ_mem p.coeff (p.natDegree + 1)).2]
    exact tendsto_sum_range (fun k ↦ (tendsto_const_nhds (x := p.coeff k)).mul (hmom k)) _
  have hZ_err : |(∫ ω, p.eval (Z ω) ∂ν) - ∫ ω, φ (Z ω) ∂ν| ≤ ε / 3 :=
    abs_integral_sub_le_of_Icc ν hZ hZ_mem hp_cont hφ fun x hx ↦ (hp x hx).le
  filter_upwards [Metric.tendsto_nhds.mp h_poly (ε / 3) (by positivity)] with N hN
  have hY_err : |(∫ ω, φ (Y N ω) ∂(μ N)) - ∫ ω, p.eval (Y N ω) ∂(μ N)| ≤ ε / 3 :=
    abs_integral_sub_le_of_Icc (μ N) (hY N) (hY_mem N) hφ hp_cont fun x hx ↦ by
      rw [abs_sub_comm]; exact (hp x hx).le
  rw [Real.dist_eq] at hN ⊢
  let d₁ := (∫ ω, φ (Y N ω) ∂(μ N)) - ∫ ω, p.eval (Y N ω) ∂(μ N)
  let d₂ := (∫ ω, p.eval (Y N ω) ∂(μ N)) - ∫ ω, p.eval (Z ω) ∂ν
  let d₃ := (∫ ω, p.eval (Z ω) ∂ν) - ∫ ω, φ (Z ω) ∂ν
  rw [show (∫ ω, φ (Y N ω) ∂(μ N)) - ∫ ω, φ (Z ω) ∂ν = d₁ + d₂ + d₃ by dsimp [d₁, d₂, d₃]; ring]
  linarith [abs_add_three d₁ d₂ d₃]
end MomentMethod

/-! ### Erratum counterexample and strict non-factorization witness -/

section Witnesses
private lemma injective_fin2_ite {α : Type*} {x y : α} (hxy : x ≠ y) :
    Function.Injective (fun k : Fin 2 ↦ if k = 0 then x else y) := by
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · dsimp only [Fin.isValue] at hij; exact absurd hij hxy
  · dsimp only [Fin.isValue] at hij; exact absurd hij.symm hxy
  · rfl
/-- Counterexample showing that omitting `1 / \mathcal{Z}_{\mathbf{n}}^{(\beta)}` in the
finite-integer `K`-point correlation formula yields `2 \neq 1` on `\Theta = \mathrm{Bool}` with
counting measure, `L = 0`, `\beta = 1`, `n_1 = n_2 = K = 1`, and `\psi = 1`. -/
theorem erratum_kPoint_missing_partition_norm :
    let μD : Measure Unit := Measure.dirac ()
    let κ : Unit → Measure Unit := fun _ ↦ Measure.dirac (); let μΘ : Measure Bool := Measure.count
    let L : Unit → Unit → Bool → ℝ := fun _ _ _ ↦ 0; let β : ℝ := 1; let ψ : Bool → ℝ := fun _ ↦ 1
    let b₁ : Fin 1 := 0; let a₂ : Fin 1 → Fin 1 := id
    replicatedExpect μD κ μΘ β L 1 1 (fun θ ↦ ∏ k : Fin 1, ψ (θ b₁ (a₂ k))) = 1 ∧
      (∫ d, ((∫ a, (boltzmannExpect μΘ β (L d a) ψ) ^ 1 * (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d)) /
          (∫ a, (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d))) *
        (∫ a, (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d)) ^ 1 ∂μD) = 2 ∧
      replicatedExpect μD κ μΘ β L 1 1 (fun θ ↦ ∏ k : Fin 1, ψ (θ b₁ (a₂ k))) ≠
        ∫ d, ((∫ a, (boltzmannExpect μΘ β (L d a) ψ) ^ 1 *
          (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d)) /
          (∫ a, (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d))) *
          (∫ a, (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d)) ^ 1 ∂μD := by
  intro μD κ μΘ L β ψ b₁ a₂
  have hne : NeZero μΘ := ⟨by simp [μΘ]⟩
  have hκ_p : ∀ d : Unit, IsProbabilityMeasure (κ d) := fun _ ↦ by dsimp only [κ]; infer_instance
  have hZ_val : ∀ d a, partitionFunc μΘ β (L d a) = 2 := fun d a ↦ by
    change ∫ θ : Bool, boltzmannWeight β (L d a) θ ∂Measure.count = 2
    rw [integral_count, Fintype.sum_bool]; simp [boltzmannWeight, L]; norm_num
  have hE_val : ∀ d a, boltzmannExpect μΘ β (L d a) ψ = 1 := fun d a ↦
    boltzmannExpect_const (by rw [hZ_val d a]; norm_num) 1
  have h_lhs : replicatedExpect μD κ μΘ β L 1 1 (fun θ ↦ ∏ k : Fin 1, ψ (θ b₁ (a₂ k))) = 1 := by
    rw [show (fun θ : Fin 1 → Fin 1 → Bool ↦ ∏ k : Fin 1, ψ (θ b₁ (a₂ k))) = fun _ ↦ 1 by
      ext θ; simp [ψ]]
    simp only [replicatedExpect, one_mul]
    exact integral_replicatedDensity_eq_one (μD := μD) (κ := κ) (μΘ := μΘ) (β := β) (L := L)
      measurable_const measurable_const (fun _ _ ↦ Integrable.of_finite)
      (fun _ ↦ Integrable.of_finite) Integrable.of_finite
  have h_rhs : (∫ d, ((∫ a, (boltzmannExpect μΘ β (L d a) ψ) ^ 1 *
      (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d)) / (∫ a, (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d))) *
      (∫ a, (partitionFunc μΘ β (L d a)) ^ 1 ∂(κ d)) ^ 1 ∂μD) = 2 := by simp [μD, κ, hZ_val, hE_val]
  refine ⟨h_lhs, h_rhs, ?_⟩; rw [h_lhs, h_rhs]; norm_num
/-- Concrete finite-disorder two-state Boltzmann system demonstrating strict non-factorization
across any pair of distinct replica indices `a ≠ b`: quenched disorder over `d \in \mathrm{Bool}`
breaks replica independence so that `\langle \psi(\theta_a)\psi(\theta_b)\rangle = 1/9 \neq 0 =
\langle \psi(\theta_a)\rangle \langle \psi(\theta_b)\rangle`. -/
theorem exists_replicatedExpect_mul_ne :
    let μD : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    let κ : Bool → Measure Unit := fun _ ↦ Measure.dirac (); let μΘ : Measure Bool := Measure.count
    let L : Bool → Unit → Bool → ℝ := fun d _ θ ↦ if d = θ then 0 else 1
    let β : ℝ := Real.log 2; let ψ : Bool → ℝ := fun θ ↦ if θ then 1 else -1
    ∀ a b : Fin 2 × Fin 2, a ≠ b →
      replicatedExpect μD κ μΘ β L 2 2 (fun θ ↦ ψ (θ a.1 a.2) * ψ (θ b.1 b.2)) ≠
        replicatedExpect μD κ μΘ β L 2 2 (fun θ ↦ ψ (θ a.1 a.2)) *
          replicatedExpect μD κ μΘ β L 2 2 (fun θ ↦ ψ (θ b.1 b.2)) := by
  intro μD κ μΘ L β ψ a b hab
  have hne : NeZero μΘ := ⟨by simp [μΘ]⟩
  have hcount_univ : (Measure.count : Measure Bool) Set.univ = 2 := by rw [Measure.count_univ]; simp
  have hprob : IsProbabilityMeasure μD := ⟨by
    rw [show μD = (1 / 2 : ℝ≥0∞) • Measure.count from rfl, smul_apply, smul_eq_mul, hcount_univ,
      one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hκ_prob : ∀ d : Bool, IsProbabilityMeasure (κ d) := fun _ ↦ by dsimp only [κ]; infer_instance
  have hκ_fin : ∀ (g : Bool → Unit → ℝ) (d : Bool), Integrable (g d) (κ d) := fun _ d ↦ by
    have := hκ_prob d; exact Integrable.of_finite
  have h_mL : Measurable (fun p : Bool × Unit × Bool ↦ L p.1 p.2.1 p.2.2) := measurable_of_finite _
  have h_mψ : Measurable ψ := measurable_of_finite _
  have h_Θi : ∀ (g : Bool → Unit → Bool → ℝ) d a', Integrable (g d a') μΘ :=
    fun _ _ _ ↦ Integrable.of_finite
  have h_exp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hZ_val : ∀ d a', partitionFunc μΘ β (L d a') = 3 / 2 := fun d a' ↦ by
    change ∫ θ : Bool, boltzmannWeight β (L d a') θ ∂Measure.count = 3 / 2
    rw [integral_count, Fintype.sum_bool]; cases d <;> simp [boltzmannWeight, L, β, h_exp] <;>
      norm_num
  have hE_val : ∀ d a', boltzmannExpect μΘ β (L d a') ψ = if d then 1 / 3 else -1 / 3 :=
    fun d a' ↦ by
      rw [boltzmannExpect_eq_div, hZ_val d a']
      change (∫ θ : Bool, ψ θ * boltzmannWeight β (L d a') θ ∂Measure.count) / (3 / 2) = _
      rw [integral_count, Fintype.sum_bool]; cases d <;> simp [boltzmannWeight, L, β, ψ, h_exp] <;>
        norm_num
  have h_part : replicatedPartition μD κ μΘ β L 2 2 = (3 / 2 : ℝ) ^ 4 := by
    simp only [replicatedPartition, κ, hZ_val, integral_const, probReal_univ, smul_eq_mul]; norm_num
  have h_single : ∀ c : Fin 2 × Fin 2,
      replicatedExpect μD κ μΘ β L 2 2 (fun θ ↦ ψ (θ c.1 c.2)) = 0 := fun c ↦ by
    let a₂ : Fin 1 → Fin 2 := fun _ ↦ c.2
    rw [show (fun θ : Fin 2 → Fin 2 → Bool ↦ ψ (θ c.1 c.2)) =
        fun θ ↦ ∏ k : Fin 1, ψ (θ c.1 (a₂ k)) by ext θ; simp [a₂],
      replicatedExpect_kPoint_sameOuter (μD := μD) (κ := κ) (μΘ := μΘ) (β := β) (L := L)
        measurable_const h_mL h_mψ c.1 (fun i j _ ↦ Subsingleton.elim i j) (h_Θi _) (h_Θi _)
        (hκ_fin _) (hκ_fin _) Integrable.of_finite, h_part]
    simp [κ, μD, integral_smul_measure, hZ_val, hE_val]; norm_num
  have h_pair : replicatedExpect μD κ μΘ β L 2 2 (fun θ ↦ ψ (θ a.1 a.2) * ψ (θ b.1 b.2)) =
      1 / 9 := by
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext h1 h)
      let a₂ : Fin 2 → Fin 2 := fun k ↦ if k = 0 then a.2 else b.2
      rw [show (fun θ : Fin 2 → Fin 2 → Bool ↦ ψ (θ a.1 a.2) * ψ (θ b.1 b.2)) =
          fun θ ↦ ∏ k : Fin 2, ψ (θ a.1 (a₂ k)) by ext θ; simp [Fin.prod_univ_two, a₂, h1],
        replicatedExpect_kPoint_sameOuter (μD := μD) (κ := κ) (μΘ := μΘ) (β := β) (L := L)
          measurable_const h_mL h_mψ a.1 (injective_fin2_ite h2) (h_Θi _) (h_Θi _) (hκ_fin _)
          (hκ_fin _) Integrable.of_finite, h_part]
      simp [κ, μD, integral_smul_measure, hZ_val, hE_val]; norm_num
    · let a₁ : Fin 2 → Fin 2 := fun k ↦ if k = 0 then a.1 else b.1
      let a₂ : Fin 2 → Fin 2 := fun k ↦ if k = 0 then a.2 else b.2
      rw [show (fun θ : Fin 2 → Fin 2 → Bool ↦ ψ (θ a.1 a.2) * ψ (θ b.1 b.2)) =
          fun θ ↦ ∏ k : Fin 2, ψ (θ (a₁ k) (a₂ k)) by ext θ; simp [Fin.prod_univ_two, a₁, a₂],
        replicatedExpect_kPoint_diffOuter (μD := μD) (κ := κ) (μΘ := μΘ) (β := β) (L := L)
          measurable_const h_mL h_mψ (injective_fin2_ite h1) a₂ (h_Θi _) (h_Θi _) (hκ_fin _)
          (hκ_fin _) Integrable.of_finite, h_part]
      simp [κ, μD, integral_smul_measure, hZ_val, hE_val]; norm_num
  rw [h_pair, h_single a, h_single b]; norm_num
end Witnesses
end Papers.arxiv_2408_16799
