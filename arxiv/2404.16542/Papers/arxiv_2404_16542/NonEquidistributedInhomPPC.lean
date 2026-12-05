module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos, "On
   inhomogeneous Poissonian pair correlations", arXiv:2404.16542v1,
   https://arxiv.org/abs/2404.16542v1, DOI: https://doi.org/10.1017/s0305004125000301. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Defs
public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2404_16542.ProbabilisticPairCorrelationMeasure
public import Papers.arxiv_2404_16542.ProbabilisticPairCorrelation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.StrongLaw

/-!
# Inhomogeneous Poissonian Pair Correlations Without Equidistribution

Formalizes Theorem 1 (`\label{the_theorem}`) of Manuel Hauke and Agamemnon Zafeiropoulos
(*On inhomogeneous Poissonian pair correlations*, `arXiv:2404.16542`): for every
$\gamma \in (0, 1)$, there exists a sequence $x : \mathbb{N} \to [0, 1]$ that has $\gamma$-PPC
(`Real.HasInhomPoissonianPairCorrelations x γ`) yet fails to be uniformly distributed modulo $1$
(`¬ Real.IsEquidistributedModOne x`).

## Main declarations

- `nonUnifDensityLtHalf`, `nonUnifDensityLtHalf_def`: piecewise constant probability density on
  $[0, 1]$ for $0 < \gamma < 1/2$ with $\int_0^1 g(x)\,g(\{x + \gamma\})\,\mathrm{d}x = 1$.
- `nonUnifDensityHalf`, `nonUnifDensityHalf_def`: piecewise constant probability density on
  $[0, 1]$ for $\gamma = 1/2$ with $\int_0^1 g(x)\,g(\{x + 1/2\})\,\mathrm{d}x = 1$.
- `exists_inhomPPC_not_equidistributed_of_density`: general extraction of a deterministic
  non-equidistributed $\gamma$-PPC sequence in $[0, 1]$ from any bounded probability density $g$
  with $\int_0^1 g(x)\,g(\{x + \gamma\})\,\mathrm{d}x = 1$ and non-uniform primitive on $[0, 1]$.
- `exists_inhomPPC_not_equidistributed`: main theorem for all $\gamma \in (0, 1)$ (Theorem 1).

## Source correspondence

- `main.tex`, Section 1 (`\label{the_theorem}`) and Section 2.2
  (lines 251--273).

## Formalization notes

In Section 2.2 (lines 253--254), the parameter condition $\delta < \min(\gamma, 1 - 2\gamma)$ omits
the bound $\delta < 1/4$ needed to ensure $1 - 2\sqrt{\delta} > 0$ on $[\delta, \gamma)$ (see
`Papers/arxiv_2404_16542/ErrataCounterexamples.lean`). Choosing
$\delta = \min(\gamma, \min(1 - 2\gamma, 1/4)) / 4$ satisfies all required inequalities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2404_16542

/-! ### 1. Piecewise constant densities with unit $\gamma$-correlation integral -/

/-- Piecewise constant density on $[0, 1]$ for $0 < \gamma < 1/2$ and
$0 < \delta < \min(\gamma, 1/4)$:
$$g(x) = \begin{cases}
  1/\sqrt{\delta}, & x \in [0, \delta) \cup [\gamma, \gamma + \delta),\\
  (1 - 2\sqrt{\delta})/(\gamma - \delta), & x \in [\delta, \gamma),\\
  0, & \text{otherwise.}
\end{cases}$$ -/
noncomputable def nonUnifDensityLtHalf (γ δ x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) δ ∨ x ∈ Set.Ico γ (γ + δ) then 1 / Real.sqrt δ
  else if x ∈ Set.Ico δ γ then (1 - 2 * Real.sqrt δ) / (γ - δ)
  else 0

/-- Definitional equality for `nonUnifDensityLtHalf`. -/
theorem nonUnifDensityLtHalf_def (γ δ x : ℝ) :
    nonUnifDensityLtHalf γ δ x =
      if x ∈ Set.Ico (0 : ℝ) δ ∨ x ∈ Set.Ico γ (γ + δ) then 1 / Real.sqrt δ
      else if x ∈ Set.Ico δ γ then (1 - 2 * Real.sqrt δ) / (γ - δ)
      else 0 :=
  rfl

private lemma nonUnifDensityLtHalf_eq_sum_indicator {γ δ : ℝ}
    (hδγ : δ < γ) :
    nonUnifDensityLtHalf γ δ = fun x : ℝ ↦
      Set.indicator (Set.Ico (0 : ℝ) δ) (fun _ ↦ 1 / Real.sqrt δ) x +
      Set.indicator (Set.Ico δ γ) (fun _ ↦ (1 - 2 * Real.sqrt δ) / (γ - δ)) x +
      Set.indicator (Set.Ico γ (γ + δ)) (fun _ ↦ 1 / Real.sqrt δ) x := by
  ext x
  rw [nonUnifDensityLtHalf_def, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  by_cases h1 : x ∈ Set.Ico (0 : ℝ) δ
  · have h2 : x ∉ Set.Ico δ γ := fun h ↦ by linarith [h1.2, h.1]
    have h3 : x ∉ Set.Ico γ (γ + δ) := fun h ↦ by linarith [h1.2, hδγ, h.1]
    simp [h1, h2, h3]
  · by_cases h3 : x ∈ Set.Ico γ (γ + δ)
    · have h2 : x ∉ Set.Ico δ γ := fun h ↦ by linarith [h.2, h3.1]
      simp [h1, h2, h3]
    · by_cases h2 : x ∈ Set.Ico δ γ
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

private lemma nonUnifDensityLtHalf_nonneg {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδγ : δ < γ) (hδ4 : δ ≤ 1 / 4) (x : ℝ) :
    0 ≤ nonUnifDensityLtHalf γ δ x := by
  rw [nonUnifDensityLtHalf_def]
  have hsqrt_le : Real.sqrt δ ≤ 1 / 2 := by
    calc Real.sqrt δ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hδ4
      _ = 1 / 2 := by norm_num
  split_ifs
  · positivity
  · exact div_nonneg (by linarith) (sub_pos.mpr hδγ).le
  · exact le_rfl

private lemma nonUnifDensityLtHalf_measurable (γ δ : ℝ) :
    Measurable (nonUnifDensityLtHalf γ δ) := by
  unfold nonUnifDensityLtHalf
  exact Measurable.ite (measurableSet_Ico.union measurableSet_Ico) measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

private lemma nonUnifDensityLtHalf_abs_le {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδγ : δ < γ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, ∀ x : ℝ, |nonUnifDensityLtHalf γ δ x| ≤ C := by
  refine ⟨max (1 / Real.sqrt δ) ((1 - 2 * Real.sqrt δ) / (γ - δ)), fun x ↦ ?_⟩
  rw [abs_of_nonneg (nonUnifDensityLtHalf_nonneg hδ0 hδγ hδ4 x), nonUnifDensityLtHalf_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact le_trans (by positivity) (le_max_left _ _)

private lemma integral_Ico_const_mul {a b c : ℝ} (hab : a ≤ b)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in Set.Ico (0 : ℝ) 1, Set.indicator (Set.Ico a b) (fun _ ↦ c) x ∂volume =
      (b - a) * c := by
  have hsub : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 := Set.Ico_subset_Ico ha.1 hb.2
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_Ico_add3 {f g h : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico 0 1)) (hg : IntegrableOn g (Set.Ico 0 1))
    (hh : IntegrableOn h (Set.Ico 0 1)) :
    ∫ x in Set.Ico (0 : ℝ) 1, (f x + g x + h x) ∂volume =
      (∫ x in Set.Ico (0 : ℝ) 1, f x ∂volume) +
      (∫ x in Set.Ico (0 : ℝ) 1, g x ∂volume) +
      (∫ x in Set.Ico (0 : ℝ) 1, h x ∂volume) :=
  (integral_add (f := fun x ↦ f x + g x) (hf.add hg) hh).trans
    (congrArg (· + _) (integral_add hf hg))

private lemma integral_nonUnifDensityLtHalf {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδγ : δ < γ) (h2γε : 2 * γ + δ < 1) :
    ∫ x in (0 : ℝ)..1, nonUnifDensityLtHalf γ δ x = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc.symm,
    nonUnifDensityLtHalf_eq_sum_indicator hδγ]
  have hfin : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hi1 : IntegrableOn (Set.indicator (Set.Ico (0 : ℝ) δ) (fun _ ↦ 1 / Real.sqrt δ))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  have hi2 : IntegrableOn
      (Set.indicator (Set.Ico δ γ) (fun _ ↦ (1 - 2 * Real.sqrt δ) / (γ - δ)))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  have hi3 : IntegrableOn (Set.indicator (Set.Ico γ (γ + δ)) (fun _ ↦ 1 / Real.sqrt δ))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  rw [integral_Ico_add3 hi1 hi2 hi3]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, by linarith⟩
  have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hγδ_mem : γ + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [integral_Ico_const_mul hδ0.le h0_mem hδ_mem,
    integral_Ico_const_mul hδγ.le hδ_mem hγ_mem,
    integral_Ico_const_mul (le_add_of_nonneg_right hδ0.le) hγ_mem hγδ_mem]
  have hsqrt_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
  have hγδ_ne : γ - δ ≠ 0 := (sub_pos.mpr hδγ).ne'
  calc (δ - 0) * (1 / Real.sqrt δ) + (γ - δ) * ((1 - 2 * Real.sqrt δ) / (γ - δ)) +
        (γ + δ - γ) * (1 / Real.sqrt δ)
      = 2 * (δ / Real.sqrt δ) + (1 - 2 * Real.sqrt δ) := by
          field_simp [hsqrt_ne, hγδ_ne]; ring
    _ = 2 * Real.sqrt δ + (1 - 2 * Real.sqrt δ) := by
          rw [Real.div_sqrt]
    _ = 1 := by ring

private lemma corr_nonUnifDensityLtHalf {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδγ : δ < γ) (h2γε : 2 * γ + δ < 1) :
    ∫ x in (0 : ℝ)..1,
      nonUnifDensityLtHalf γ δ x * Real.periodicModOne (nonUnifDensityLtHalf γ δ) (x + γ) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc.symm]
  have hcongr : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      nonUnifDensityLtHalf γ δ x * Real.periodicModOne (nonUnifDensityLtHalf γ δ) (x + γ) =
        Set.indicator (Set.Ico (0 : ℝ) δ) (fun _ ↦ 1 / δ) x := by
    intro x hx
    rw [Set.indicator_apply]
    by_cases hxδ : x < δ
    · have hmem : x ∈ Set.Ico (0 : ℝ) δ := ⟨hx.1, hxδ⟩
      have hshift_mem : x + γ ∈ Set.Ico γ (γ + δ) := ⟨by linarith [hx.1], by linarith⟩
      have hshift_ico : x + γ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1, hδ0, hδγ], by linarith⟩
      have h1 : x ∈ Set.Ico (0 : ℝ) δ ∨ x ∈ Set.Ico γ (γ + δ) := Or.inl hmem
      have h2 : x + γ ∈ Set.Ico (0 : ℝ) δ ∨ x + γ ∈ Set.Ico γ (γ + δ) := Or.inr hshift_mem
      rw [Real.periodicModOne_eq_of_mem_Ico _ hshift_ico,
        nonUnifDensityLtHalf_def, nonUnifDensityLtHalf_def]
      simp only [h1, h2, ↓reduceIte]
      rw [one_div_mul_one_div, Real.mul_self_sqrt hδ0.le]
      simp only [hmem, ↓reduceIte]
    · have hnot : x ∉ Set.Ico (0 : ℝ) δ := fun h ↦ hxδ h.2
      push Not at hxδ
      by_cases hxγδ : x < γ + δ
      · have hshift_ico : x + γ ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨by linarith [hx.1, hδ0, hδγ], by linarith⟩
        have hshift_not1 : ¬ (x + γ ∈ Set.Ico (0 : ℝ) δ ∨ x + γ ∈ Set.Ico γ (γ + δ)) := by
          rintro (h | h) <;> linarith [h.1, h.2]
        have hshift_not2 : x + γ ∉ Set.Ico δ γ := fun h ↦ by linarith [h.2, hxδ, hδ0]
        have h0 : nonUnifDensityLtHalf γ δ (x + γ) = 0 := by
          rw [nonUnifDensityLtHalf_def]
          simp only [hshift_not1, hshift_not2, ↓reduceIte]
        rw [Real.periodicModOne_eq_of_mem_Ico _ hshift_ico, h0, mul_zero]
        simp only [hnot, ↓reduceIte]
      · push Not at hxγδ
        have hnot1 : ¬ (x ∈ Set.Ico (0 : ℝ) δ ∨ x ∈ Set.Ico γ (γ + δ)) := by
          rintro (h | h) <;> linarith [h.2]
        have hnot2 : x ∉ Set.Ico δ γ := fun h ↦ by linarith [h.2, hxγδ, hδ0]
        have h0 : nonUnifDensityLtHalf γ δ x = 0 := by
          rw [nonUnifDensityLtHalf_def]
          simp only [hnot1, hnot2, ↓reduceIte]
        rw [h0, zero_mul]
        simp only [hnot, ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, by linarith⟩
  rw [integral_Ico_const_mul hδ0.le h0_mem hδ_mem, sub_zero, mul_one_div_cancel hδ0.ne']

private lemma primitive_nonUnifDensityLtHalf_at_delta {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∫ x in (0 : ℝ)..δ, nonUnifDensityLtHalf γ δ x = Real.sqrt δ ∧ Real.sqrt δ ≠ δ := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ δ := by
    rw [ae_iff]
    simp [MeasureTheory.measure_singleton]
  have hcongr : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 δ →
      nonUnifDensityLtHalf γ δ x = 1 / Real.sqrt δ := by
    filter_upwards [hne] with x hne_x hx
    rw [Set.uIoc_of_le hδ0.le, Set.mem_Ioc] at hx
    have hmem : x ∈ Set.Ico (0 : ℝ) δ ∨ x ∈ Set.Ico γ (γ + δ) :=
      Or.inl ⟨hx.1.le, lt_of_le_of_ne hx.2 hne_x⟩
    rw [nonUnifDensityLtHalf_def]
    simp only [hmem, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one_div, Real.div_sqrt]
  · intro heq
    have hsq : δ = δ ^ 2 := by
      calc δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ0.le).symm
        _ = δ ^ 2 := by rw [heq]
    nlinarith

/-- Piecewise constant density on $[0, 1]$ for $\gamma = 1/2$ with $\delta = 1/8$:
$$g(x) = \begin{cases}
  2, & x \in [0, 1/8) \cup [1/2, 5/8),\\
  4/3, & x \in [1/8, 1/2),\\
  0, & \text{otherwise.}
\end{cases}$$ -/
noncomputable def nonUnifDensityHalf (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) (1 / 8) ∨ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) then 2
  else if x ∈ Set.Ico (1 / 8 : ℝ) (1 / 2) then 4 / 3
  else 0

/-- Definitional equality for `nonUnifDensityHalf`. -/
theorem nonUnifDensityHalf_def (x : ℝ) :
    nonUnifDensityHalf x =
      if x ∈ Set.Ico (0 : ℝ) (1 / 8) ∨ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) then 2
      else if x ∈ Set.Ico (1 / 8 : ℝ) (1 / 2) then 4 / 3
      else 0 :=
  rfl

private lemma nonUnifDensityHalf_eq_sum_indicator :
    nonUnifDensityHalf = fun x : ℝ ↦
      Set.indicator (Set.Ico (0 : ℝ) (1 / 8)) (fun _ ↦ (2 : ℝ)) x +
      Set.indicator (Set.Ico (1 / 8 : ℝ) (1 / 2)) (fun _ ↦ (4 / 3 : ℝ)) x +
      Set.indicator (Set.Ico (1 / 2 : ℝ) (5 / 8)) (fun _ ↦ (2 : ℝ)) x := by
  ext x
  rw [nonUnifDensityHalf_def, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  by_cases h1 : x ∈ Set.Ico (0 : ℝ) (1 / 8)
  · have h2 : x ∉ Set.Ico (1 / 8 : ℝ) (1 / 2) := fun h ↦ by linarith [h1.2, h.1]
    have h3 : x ∉ Set.Ico (1 / 2 : ℝ) (5 / 8) := fun h ↦ by linarith [h1.2, h.1]
    simp only [h1, h2, h3, ↓reduceIte, or_false, add_zero]
  · by_cases h3 : x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8)
    · have h2 : x ∉ Set.Ico (1 / 8 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2, h3.1]
      simp only [h1, h2, h3, ↓reduceIte, or_true, zero_add]
    · by_cases h2 : x ∈ Set.Ico (1 / 8 : ℝ) (1 / 2)
      · simp only [h1, h2, h3, ↓reduceIte, or_self, zero_add, add_zero]
      · simp only [h1, h2, h3, ↓reduceIte, or_self, add_zero]

private lemma nonUnifDensityHalf_nonneg (x : ℝ) : 0 ≤ nonUnifDensityHalf x := by
  rw [nonUnifDensityHalf_def]
  split_ifs <;> norm_num

private lemma nonUnifDensityHalf_measurable : Measurable nonUnifDensityHalf := by
  unfold nonUnifDensityHalf
  exact Measurable.ite (measurableSet_Ico.union measurableSet_Ico) measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

private lemma nonUnifDensityHalf_abs_le (x : ℝ) : |nonUnifDensityHalf x| ≤ 2 := by
  rw [abs_of_nonneg (nonUnifDensityHalf_nonneg x), nonUnifDensityHalf_def]
  split_ifs <;> norm_num

private lemma integral_nonUnifDensityHalf :
    ∫ x in (0 : ℝ)..1, nonUnifDensityHalf x = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc.symm,
    nonUnifDensityHalf_eq_sum_indicator]
  have hfin : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hi1 : IntegrableOn (Set.indicator (Set.Ico (0 : ℝ) (1 / 8)) (fun _ ↦ (2 : ℝ)))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  have hi2 : IntegrableOn (Set.indicator (Set.Ico (1 / 8 : ℝ) (1 / 2)) (fun _ ↦ (4 / 3 : ℝ)))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  have hi3 : IntegrableOn (Set.indicator (Set.Ico (1 / 2 : ℝ) (5 / 8)) (fun _ ↦ (2 : ℝ)))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  rw [integral_Ico_add3 hi1 hi2 hi3]
  have hm0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm1 : (1 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm2 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm3 : (5 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [integral_Ico_const_mul (by norm_num) hm0 hm1,
    integral_Ico_const_mul (by norm_num) hm1 hm2,
    integral_Ico_const_mul (by norm_num) hm2 hm3]
  norm_num

private lemma corr_nonUnifDensityHalf :
    ∫ x in (0 : ℝ)..1,
      nonUnifDensityHalf x * Real.periodicModOne nonUnifDensityHalf (x + 1 / 2) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc.symm]
  have hcongr : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      nonUnifDensityHalf x * Real.periodicModOne nonUnifDensityHalf (x + 1 / 2) =
        Set.indicator (Set.Ico (0 : ℝ) (1 / 8)) (fun _ ↦ (4 : ℝ)) x +
        Set.indicator (Set.Ico (1 / 2 : ℝ) (5 / 8)) (fun _ ↦ (4 : ℝ)) x := by
    intro x hx
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hx1 : x < 1 / 8
    · have hmem : x ∈ Set.Ico (0 : ℝ) (1 / 8) := ⟨hx.1, hx1⟩
      have hnot3 : x ∉ Set.Ico (1 / 2 : ℝ) (5 / 8) := fun h ↦ by linarith [h.1]
      have hshift_mem : x + 1 / 2 ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) := ⟨by linarith [hx.1], by linarith⟩
      have hshift_ico : x + 1 / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have ha : x ∈ Set.Ico (0 : ℝ) (1 / 8) ∨ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) := Or.inl hmem
      have hb : x + 1 / 2 ∈ Set.Ico (0 : ℝ) (1 / 8) ∨ x + 1 / 2 ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) :=
        Or.inr hshift_mem
      rw [Real.periodicModOne_eq_of_mem_Ico _ hshift_ico,
        nonUnifDensityHalf_def, nonUnifDensityHalf_def]
      simp only [ha, hb, ↓reduceIte]
      simp only [hmem, hnot3, ↓reduceIte]
      norm_num
    · push Not at hx1
      have hnot1 : x ∉ Set.Ico (0 : ℝ) (1 / 8) := fun h ↦ by linarith [h.2]
      by_cases hx2 : x < 1 / 2
      · have hnot3 : x ∉ Set.Ico (1 / 2 : ℝ) (5 / 8) := fun h ↦ by linarith [h.1]
        have hshift_ico : x + 1 / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hshift_not1 :
            ¬ (x + 1 / 2 ∈ Set.Ico (0 : ℝ) (1 / 8) ∨
               x + 1 / 2 ∈ Set.Ico (1 / 2 : ℝ) (5 / 8)) := by
          rintro (h | h) <;> linarith [h.1, h.2]
        have hshift_not2 : x + 1 / 2 ∉ Set.Ico (1 / 8 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
        have h0 : nonUnifDensityHalf (x + 1 / 2) = 0 := by
          rw [nonUnifDensityHalf_def]
          simp only [hshift_not1, hshift_not2, ↓reduceIte]
        rw [Real.periodicModOne_eq_of_mem_Ico _ hshift_ico, h0, mul_zero]
        simp only [hnot1, hnot3, ↓reduceIte, add_zero]
      · push Not at hx2
        by_cases hx3 : x < 5 / 8
        · have hmem3 : x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) := ⟨hx2, hx3⟩
          have hsub_mem : x - 1 / 2 ∈ Set.Ico (0 : ℝ) (1 / 8) := ⟨by linarith, by linarith⟩
          have hsub_ico : x - 1 / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hper_eq : Real.periodicModOne nonUnifDensityHalf (x + 1 / 2) =
              Real.periodicModOne nonUnifDensityHalf (x - 1 / 2) := by
            rw [show x + 1 / 2 = (x - 1 / 2) + 1 by ring, Real.periodicModOne_add_one]
          have ha : x ∈ Set.Ico (0 : ℝ) (1 / 8) ∨ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) := Or.inr hmem3
          have hb : x - 1 / 2 ∈ Set.Ico (0 : ℝ) (1 / 8) ∨
              x - 1 / 2 ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) := Or.inl hsub_mem
          rw [hper_eq, Real.periodicModOne_eq_of_mem_Ico _ hsub_ico,
            nonUnifDensityHalf_def, nonUnifDensityHalf_def]
          simp only [ha, hb, ↓reduceIte]
          simp only [hnot1, hmem3, ↓reduceIte]
          norm_num
        · push Not at hx3
          have hnot3 : x ∉ Set.Ico (1 / 2 : ℝ) (5 / 8) := fun h ↦ by linarith [h.2]
          have hnot13 :
              ¬ (x ∈ Set.Ico (0 : ℝ) (1 / 8) ∨ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8)) :=
            not_or.mpr ⟨hnot1, hnot3⟩
          have hnot2 : x ∉ Set.Ico (1 / 8 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
          have h0 : nonUnifDensityHalf x = 0 := by
            rw [nonUnifDensityHalf_def]
            simp only [hnot13, hnot2, ↓reduceIte]
          rw [h0, zero_mul]
          simp only [hnot1, hnot3, ↓reduceIte, add_zero]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr]
  have hfin : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hi1 : IntegrableOn (Set.indicator (Set.Ico (0 : ℝ) (1 / 8)) (fun _ ↦ (4 : ℝ)))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  have hi3 : IntegrableOn (Set.indicator (Set.Ico (1 / 2 : ℝ) (5 / 8)) (fun _ ↦ (4 : ℝ)))
      (Set.Ico 0 1) :=
    (integrableOn_const (hs := hfin.ne)).indicator measurableSet_Ico
  rw [integral_add hi1 hi3]
  have hm0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm1 : (1 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm2 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm3 : (5 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [integral_Ico_const_mul (by norm_num) hm0 hm1,
    integral_Ico_const_mul (by norm_num) hm2 hm3]
  norm_num

private lemma primitive_nonUnifDensityHalf_at_one_eighth :
    ∫ x in (0 : ℝ)..(1 / 8 : ℝ), nonUnifDensityHalf x ≠ 1 / 8 := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ (1 / 8 : ℝ) := by
    rw [ae_iff]
    simp [MeasureTheory.measure_singleton]
  have hcongr : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 (1 / 8 : ℝ) →
      nonUnifDensityHalf x = 2 := by
    filter_upwards [hne] with x hne_x hx
    rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at hx
    have hmem : x ∈ Set.Ico (0 : ℝ) (1 / 8) ∨ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8) :=
      Or.inl ⟨hx.1.le, lt_of_le_of_ne hx.2 hne_x⟩
    rw [nonUnifDensityHalf_def]
    simp only [hmem, ↓reduceIte]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
  norm_num

/-! ### 2. Extraction of a deterministic sequence via SLLN and main theorem -/

private lemma empCount_mono_right (ω : ℕ → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ ω n ∧ ω n ≤ t₁).card : ℝ) / (N : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ ω n ∧ ω n ≤ t₂).card : ℝ) / (N : ℝ) := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
    (Nat.cast_nonneg N)
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.trans ht⟩

private lemma empCount_eq_range_sum {ω : ℕ → ℝ} (hω : ∀ n : ℕ, ω n ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ ω n ∧ ω n ≤ t).card : ℝ) =
      ∑ i ∈ Finset.range N, (if ω (i + 1) ≤ t then (1 : ℝ) else 0) := by
  have hfilt : ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ ω n ∧ ω n ≤ t) =
      ((Finset.range N).filter fun i ↦ ω (i + 1) ≤ t).image (fun i ↦ i + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, _, hnt⟩
      exact ⟨n - 1, ⟨by omega, by rwa [Nat.sub_add_cancel hn1]⟩, Nat.sub_add_cancel hn1⟩
    · rintro ⟨i, ⟨hiN, hit⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, (hω (i + 1)).1, hit⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> norm_num

private lemma integral_Iic_indicator_densityMeasure {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ y : ℝ, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) y ∂(densityMeasure g) =
      ∫ x in (0 : ℝ)..t, g x := by
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    densityMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gClamp hgL2 hgnn).integrableOn
      (ae_of_all _ (gClamp_nonneg g)),
    ENNReal.toReal_ofReal (integral_nonneg (gClamp_nonneg g))]
  have hind_eq : Set.indicator (Set.Iic t) (gClamp g) =
      Set.indicator (Set.Icc (0 : ℝ) t) (gClamp g) := by
    ext x
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hx0 : 0 ≤ x
    · simp [hx0]
    · have hnot : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hx0 h.1
      rw [gClamp_eq_zero_of_not_mem hnot]
      simp [hx0]
  rw [← integral_indicator measurableSet_Iic, hind_eq, integral_indicator measurableSet_Icc]
  have hae_t : gClamp g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) t)] g :=
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht1) (gClamp_ae_eq_on_Icc hgnn)
  rw [integral_congr_ae hae_t, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    intervalIntegral.integral_of_le ht0]

private lemma abs_integral_sub_le_of_bdd {g : ℝ → ℝ} {C : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x : ℝ, |g x| ≤ C)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    |(∫ x in (0 : ℝ)..v, g x) - (∫ x in (0 : ℝ)..u, g x)| ≤ C * (v - u) := by
  have hint : IntegrableOn g (Set.Ioc u v) :=
    integrable_of_abs_le (μ := volume.restrict (Set.Ioc u v)) hg_meas C hg_bdd
  have hint0u : IntervalIntegrable g volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).mpr
      (integrable_of_abs_le (μ := volume.restrict (Set.Ioc 0 u)) hg_meas C hg_bdd)
  have hintuv : IntervalIntegrable g volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hint
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0u hintuv, add_sub_cancel_left,
    intervalIntegral.integral_of_le huv]
  have hnorm := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc u v))
    (f := g) (C := C) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
  rw [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)] at hnorm
  exact hnorm

/-- Given any bounded measurable probability density $g$ on $[0, 1]$ satisfying
$\int_0^1 g(x)\,g(\{x + \gamma\})\,\mathrm{d}x = 1$ and $\int_0^{t_0} g(x)\,\mathrm{d}x \neq t_0$
for some $t_0 \in [0, 1]$, there exists a sequence $x : \mathbb{N} \to [0, 1]$ with $\gamma$-PPC
that is not equidistributed modulo $1$. -/
theorem exists_inhomPPC_not_equidistributed_of_density
    (γ : ℝ) (g : ℝ → ℝ) (C : ℝ) (hgnn : ∀ x : ℝ, 0 ≤ g x)
    (hg_meas : Measurable g) (hg_bdd : ∀ x : ℝ, |g x| ≤ C)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (hg_corr : ∫ x in (0 : ℝ)..1, g x * Real.periodicModOne g (x + γ) = 1)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hne : (∫ x in (0 : ℝ)..t₀, g x) ≠ t₀) :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1) ∧
      Real.HasInhomPoissonianPairCorrelations x γ ∧ ¬ Real.IsEquidistributedModOne x := by
  have hC_nn : 0 ≤ C := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hfin_Icc : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) :=
    ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MemLp.of_bound hg_meas.aestronglyMeasurable C (ae_of_all _ hg_bdd)
  have hgnn_ae : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g := ae_of_all _ hgnn
  let P : Measure (ℕ → ℝ) := iidMeasure g
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_iidMeasure g hgL2 hgnn_ae hg1
  have hprob_ν : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure g hgL2 hgnn_ae hg1
  have hEv1 : ∀ᵐ ω ∂P, Real.HasInhomPoissonianPairCorrelations ω γ := by
    filter_upwards [inhomPairCorrelation_ae_tendsto_iidMeasure γ g hgL2 hgnn_ae hg1] with ω hω
    rw [Real.hasInhomPoissonianPairCorrelations_iff]
    intro s hs
    simpa only [hg_corr, mul_one] using hω s hs
  have hEv2 : ∀ᵐ ω ∂P, ∀ n : ℕ, ω n ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro n
    have hlt0 : P {ω : ℕ → ℝ | ω n < 0} = 0 := by
      have hr : P.real {ω : ℕ → ℝ | ω n < 0} = 0 := by
        rw [iidMeasure_eval_lt g hgL2 hgnn_ae hg1 n ⟨le_rfl, zero_le_one⟩,
          intervalIntegral.integral_same]
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hr, ENNReal.ofReal_zero]
    have hge0 : ∀ᵐ ω ∂P, 0 ≤ ω n := by
      rw [ae_iff]
      simpa only [not_le] using hlt0
    have hlt1 : P {ω : ℕ → ℝ | ω n < 1} = 1 := by
      have hr : P.real {ω : ℕ → ℝ | ω n < 1} = 1 := by
        rw [iidMeasure_eval_lt g hgL2 hgnn_ae hg1 n ⟨zero_le_one, le_rfl⟩, hg1]
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hr, ENNReal.ofReal_one]
    have hle1_eq : P {ω : ℕ → ℝ | ω n ≤ 1} = 1 := by
      refine le_antisymm prob_le_one ?_
      exact hlt1.symm.trans_le (measure_mono fun ω (hω : ω n < 1) ↦ le_of_lt hω)
    have hgt1 : P {ω : ℕ → ℝ | ¬ (ω n ≤ 1)} = 0 := by
      have hmeas : MeasurableSet {ω : ℕ → ℝ | ω n ≤ 1} :=
        measurableSet_le (measurable_pi_apply n) measurable_const
      change P ({ω : ℕ → ℝ | ω n ≤ 1}ᶜ) = 0
      rw [measure_compl hmeas (measure_ne_top P _), hle1_eq, measure_univ, tsub_self 1]
    have hle1 : ∀ᵐ ω ∂P, ω n ≤ 1 := ae_iff.mpr hgt1
    filter_upwards [hge0, hle1] with ω h1 h2
    exact ⟨h1, h2⟩
  let G : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, g x
  let Q01 : Type := {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1}
  have hEv_rat : ∀ q : Q01, ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N,
          Set.indicator (Set.Iic (q.1 : ℝ)) (fun _ ↦ (1 : ℝ)) (ω i))
        Filter.atTop (nhds (G (q.1 : ℝ))) := by
    rintro ⟨q, hq0, hq1⟩
    let φ : ℝ → ℝ := Set.indicator (Set.Iic (q : ℝ)) (fun _ ↦ (1 : ℝ))
    have hφ_meas : Measurable φ := measurable_const.indicator measurableSet_Iic
    have hφ_int : Integrable φ (densityMeasure g) :=
      integrable_of_abs_le hφ_meas 1 (fun u ↦ by
        simp only [φ, Set.indicator_apply]
        split_ifs <;> norm_num)
    have hint_eq : ∫ y : ℝ, φ y ∂(densityMeasure g) = G (q : ℝ) :=
      integral_Iic_indicator_densityMeasure hgL2 hgnn_ae (Rat.cast_nonneg.mpr hq0)
        (by exact_mod_cast hq1)
    rw [← hint_eq]
    exact TauCeti.Probability.strong_law_ae_infinitePi (densityMeasure g) hφ_int
  have hEv3 : ∀ᵐ ω ∂P, Real.HasAsymptoticDistribution ω G := by
    filter_upwards [hEv2, ae_all_iff.mpr hEv_rat] with ω hω_mem hω_rat
    have hrat_tend : ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n : ℕ ↦ 0 ≤ ω n ∧ ω n ≤ (q : ℝ)).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (G (q : ℝ))) := by
      intro q hq0 hq1
      let φ : ℝ → ℝ := Set.indicator (Set.Iic (q : ℝ)) (fun _ ↦ (1 : ℝ))
      have hslln := (hω_rat ⟨q, hq0, hq1⟩).comp (Filter.tendsto_add_atTop_nat 1)
      have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ))
          Filter.atTop (nhds 1) := by
        have h1 : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) =ᶠ[Filter.atTop]
            fun N : ℕ ↦ 1 + ((N : ℝ))⁻¹ := by
          rw [Filter.eventuallyEq_iff_exists_mem]
          refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun N hN ↦ ?_⟩
          have hN1 : 1 ≤ N := Set.mem_Ici.mp hN
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hN_ne]
        rw [Filter.tendsto_congr' h1]
        simpa only [add_zero] using tendsto_const_nhds.add hinv
      have hzero : Filter.Tendsto (fun N : ℕ ↦ φ (ω 0) / (N : ℝ)) Filter.atTop (nhds 0) := by
        rw [show (fun N : ℕ ↦ φ (ω 0) / (N : ℝ)) = fun N : ℕ ↦ φ (ω 0) * ((N : ℝ))⁻¹ by
          ext N; ring, show (0 : ℝ) = φ (ω 0) * 0 by ring]
        exact tendsto_const_nhds.mul hinv
      have hcomb := (hratio.mul hslln).sub hzero
      rw [one_mul, sub_zero] at hcomb
      refine hcomb.congr' ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun N hN ↦ ?_⟩
      have hN1 : 1 ≤ N := Set.mem_Ici.mp hN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsum_succ : ∑ i ∈ Finset.range (N + 1), φ (ω i) =
          (∑ i ∈ Finset.range N, φ (ω (i + 1))) + φ (ω 0) := by
        rw [Finset.sum_range_succ', add_comm]
      have hcard : (((Finset.Icc 1 N).filter fun n : ℕ ↦ 0 ≤ ω n ∧ ω n ≤ (q : ℝ)).card : ℝ) =
          ∑ i ∈ Finset.range N, φ (ω (i + 1)) := by
        rw [empCount_eq_range_sum hω_mem (q : ℝ) N]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [φ, Set.indicator_apply, Set.mem_Iic]
      change ((N + 1 : ℕ) : ℝ) / (N : ℝ) *
          (((N + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (N + 1), φ (ω i)) -
          φ (ω 0) / (N : ℝ) =
        (((Finset.Icc 1 N).filter fun n : ℕ ↦ 0 ≤ ω n ∧ ω n ≤ (q : ℝ)).card : ℝ) / (N : ℝ)
      rw [hcard, smul_eq_mul, hsum_succ]
      field_simp [hN_ne, hN1_ne]
      ring
    rw [Real.hasAsymptoticDistribution_iff]
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hrat_tend 0 le_rfl zero_le_one
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa using hrat_tend 1 zero_le_one le_rfl
      · rw [Metric.tendsto_atTop]
        intro ε hε
        let δ : ℝ := ε / (2 * (C + 1))
        have hδ_pos : 0 < δ := by positivity
        obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (max_lt ht0 (sub_lt_self t hδ_pos))
        obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right t hδ_pos))
        have hq₁_nonneg : 0 ≤ q₁ := Rat.cast_nonneg.mp (lt_of_le_of_lt (le_max_left _ _) hq₁_lo).le
        have hq₁_le1 : q₁ ≤ 1 := by exact_mod_cast (hq₁_hi.le.trans ht.2)
        have hq₂_nonneg : 0 ≤ q₂ := Rat.cast_nonneg.mp (ht.1.trans hq₂_lo.le)
        have hq₂_le1 : q₂ ≤ 1 := by exact_mod_cast (hq₂_hi.le.trans (min_le_left _ _))
        have hG1_dist : |G (q₁ : ℝ) - G t| < ε / 2 := by
          have hsub : 0 ≤ t - (q₁ : ℝ) := sub_nonneg.mpr hq₁_hi.le
          have hlt : t - (q₁ : ℝ) < δ :=
            sub_lt_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp ((le_max_right _ _).trans_lt hq₁_lo))
          have habs :=
            abs_integral_sub_le_of_bdd hg_meas hg_bdd (Rat.cast_nonneg.mpr hq₁_nonneg) hq₁_hi.le
          rw [abs_sub_comm] at habs
          calc |G (q₁ : ℝ) - G t|
              ≤ C * (t - (q₁ : ℝ)) := habs
            _ ≤ (C + 1) * (t - (q₁ : ℝ)) := by nlinarith
            _ < (C + 1) * δ := mul_lt_mul_of_pos_left hlt (by positivity)
            _ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : C + 1 ≠ 0)]
        have hG2_dist : |G (q₂ : ℝ) - G t| < ε / 2 := by
          have hlt : (q₂ : ℝ) - t < δ :=
            sub_lt_iff_lt_add'.mpr (hq₂_hi.trans_le (min_le_right _ _))
          have habs := abs_integral_sub_le_of_bdd hg_meas hg_bdd ht.1 hq₂_lo.le
          calc |G (q₂ : ℝ) - G t|
              ≤ C * ((q₂ : ℝ) - t) := habs
            _ ≤ (C + 1) * ((q₂ : ℝ) - t) := by nlinarith
            _ < (C + 1) * δ := mul_lt_mul_of_pos_left hlt (by positivity)
            _ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : C + 1 ≠ 0)]
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hrat_tend q₁ hq₁_nonneg hq₁_le1)
          (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hrat_tend q₂ hq₂_nonneg hq₂_le1)
          (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
        have h1 := hN₁ N ((le_max_left N₁ N₂).trans hN)
        have h2 := hN₂ N ((le_max_right N₁ N₂).trans hN)
        rw [Real.dist_eq, abs_lt] at h1 h2
        rw [abs_lt] at hG1_dist hG2_dist
        have hm1 := empCount_mono_right ω hq₁_hi.le N
        have hm2 := empCount_mono_right ω hq₂_lo.le N
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
  obtain ⟨ω, hω_ppc, hω_mem, hω_dist⟩ := (hEv1.and (hEv2.and hEv3)).exists
  exact ⟨ω, fun n _ ↦ hω_mem n, hω_ppc,
    Real.not_isEquidistributedModOne_of_hasAsymptoticDistribution_ne
      (fun n _ ↦ hω_mem n) hω_dist ⟨t₀, ht₀, hne⟩⟩

/-- **Theorem 1 (`\label{the_theorem}`)**: For every $\gamma \in (0, 1)$, there exists a sequence
$x : \mathbb{N} \to [0, 1]$ that has inhomogeneous Poissonian pair correlations with offset $\gamma$
(`Real.HasInhomPoissonianPairCorrelations x γ`) but is not equidistributed modulo $1$
(`¬ Real.IsEquidistributedModOne x`). -/
theorem exists_inhomPPC_not_equidistributed {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1) ∧
      Real.HasInhomPoissonianPairCorrelations x γ ∧ ¬ Real.IsEquidistributedModOne x := by
  suffices h : ∀ {α : ℝ}, 0 < α → α ≤ 1 / 2 →
      ∃ x : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1) ∧
        Real.HasInhomPoissonianPairCorrelations x α ∧ ¬ Real.IsEquidistributedModOne x by
    rcases le_total γ (1 / 2) with hle | hge
    · exact h hγ0 hle
    · obtain ⟨x, hx_mem, hx_ppc, hx_not_ud⟩ := h (sub_pos.mpr hγ1) (by linarith)
      exact ⟨x, hx_mem, (Real.hasInhomPoissonianPairCorrelations_one_sub_iff x γ).mp hx_ppc,
        hx_not_ud⟩
  intro α hα0 hα1
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · exact exists_inhomPPC_not_equidistributed_of_density (1 / 2) nonUnifDensityHalf 2
      nonUnifDensityHalf_nonneg nonUnifDensityHalf_measurable nonUnifDensityHalf_abs_le
      integral_nonUnifDensityHalf corr_nonUnifDensityHalf (1 / 8) (by norm_num)
      primitive_nonUnifDensityHalf_at_one_eighth
  · let δ : ℝ := min α (min (1 - 2 * α) (1 / 4)) / 4
    have hδ0 : 0 < δ := by
      have h1 : 0 < 1 - 2 * α := by linarith
      positivity
    have hδα : δ < α := by
      have h1 : δ ≤ α / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    have h2αδ : 2 * α + δ < 1 := by
      have h1 : δ ≤ (1 - 2 * α) / 4 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
      linarith
    have hδ4 : δ ≤ 1 / 4 := by
      have h1 : δ ≤ (1 / 4 : ℝ) / 4 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
      linarith
    obtain ⟨C, hC_bdd⟩ := nonUnifDensityLtHalf_abs_le hδ0 hδα hδ4
    obtain ⟨hint_δ, hne_δ⟩ := primitive_nonUnifDensityLtHalf_at_delta hδ0 hδ4
    exact exists_inhomPPC_not_equidistributed_of_density α (nonUnifDensityLtHalf α δ) C
      (nonUnifDensityLtHalf_nonneg hδ0 hδα hδ4) (nonUnifDensityLtHalf_measurable α δ) hC_bdd
      (integral_nonUnifDensityLtHalf hδ0 hδα h2αδ) (corr_nonUnifDensityLtHalf hδ0 hδα h2αδ)
      δ ⟨hδ0.le, by linarith⟩ (hint_δ ▸ hne_δ)

end Papers.arxiv_2404_16542
