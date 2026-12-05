module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djemel Ziou, Issam Fakir, "Deriving Lehmer
   and H\"older means as maximum weighted likelihood estimates for the multivariate exponential
   family", arXiv:2405.00964, https://arxiv.org/abs/2405.00964. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeanInequalities.GeneralizedMeans.Asymptotics
public import PaperLib.Analysis.MeanInequalities.GeneralizedMeans.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Tactic.FinCases

/-!
# Lehmer and Hölder Central Tendencies

This module formalizes Section 2 ("Lehmer's and Hölder's Central tendencies") of Djemel Ziou and
Issam Fakir, *"Deriving Lehmer and Hölder means as maximum weighted likelihood estimates for the
multivariate exponential family"* (`arXiv:2405.00964`). It bridges finite-sample central tendencies
and value-selection weights on `Fin n` to the reusable real-analytic API in
`PaperLib.Analysis.GeneralizedMeans.Basic` and
`PaperLib.Analysis.GeneralizedMeans.Asymptotics`.

## Main declarations

* `Papers.arxiv_2405_00964.kolmogorovCentrality`: Kolmogorov generalized `f`-mean on `Fin n`,
  with `kolmogorovCentrality_def`, `kolmogorovCentrality_apply`, `kolmogorovCentrality_eq_of_eq`,
  and `kolmogorovCentrality_bounds`.
* `Papers.arxiv_2405_00964.holderCentrality`: weighted Hölder power mean of order `α : ℝ` on
  `Fin n`, with `holderCentrality_def`, `holderCentrality_apply`, `holderCentrality_eq_kolmogorov`,
  `holderCentrality_bounds`, `holderCentrality_mono`, `continuous_holderCentrality`,
  `strictMono_holderCentrality`, `tendsto_holderCentrality_atTop`, and
  `tendsto_holderCentrality_atBot`.
* `Papers.arxiv_2405_00964.lehmerCentrality`: weighted Lehmer mean of order `α : ℝ` on `Fin n`,
  with `lehmerCentrality_def`, `lehmerCentrality_apply`, `lehmerCentrality_bounds`,
  `lehmerCentrality_mono`, `continuous_lehmerCentrality`, `strictMono_lehmerCentrality`,
  `tendsto_lehmerCentrality_atTop`, and `tendsto_lehmerCentrality_atBot`.
* Order comparisons across `α = 1` and with the weighted arithmetic mean:
  `lehmerCentrality_le_holderCentrality_of_le_one`,
  `holderCentrality_le_lehmerCentrality_of_one_le`, `lehmerCentrality_eq_holderCentrality_one`,
  `lehmerCentrality_lt_holderCentrality_of_lt_one`,
  `holderCentrality_lt_lehmerCentrality_of_one_lt`,
  `lehmerCentrality_le_arithmeticMean_of_le_one`, `arithmeticMean_le_lehmerCentrality_of_one_le`,
  `holderCentrality_le_arithmeticMean_of_le_one`, `arithmeticMean_le_holderCentrality_of_one_le`,
  and their strict counterparts under nondegeneracy.
* Pythagorean specializations: `geometricMean_eq_lehmerCentrality_half`,
  `arithmeticMean_eq_holder_and_lehmer`, and `harmonicMean_eq_holder_and_lehmer`.
* Value-selection `v`-weights `Papers.arxiv_2405_00964.lehmerVWeight` and
  `Papers.arxiv_2405_00964.holderVWeight`: summation and barycentric representations
  (`sum_lehmerVWeight_eq_one`, `lehmerCentrality_eq_sum_lehmerVWeight`,
  `sum_holderVWeight_eq_holder_rpow`, `holderCentrality_eq_rpow_sum_holderVWeight`), the bridge
  identity `lehmerCentrality_eq_holderCentrality_ratio`, and the two-point relevance monotonicity
  benchmark on `x = ![6 / 10, 2]` with equal unit weights (`holderVWeight_benchmark_small`,
  `holderVWeight_benchmark_large`, `lehmerVWeight_benchmark_small`,
  `lehmerVWeight_benchmark_large`, `strictAnti_holderVWeight_small`,
  `strictMono_holderVWeight_large`, `strictAnti_lehmerVWeight_small`,
  `strictMono_lehmerVWeight_large`).

## Source correspondence

All references are to `MLE_HL_nd.tex` (`arXiv:2405.00964`),
Section 2 ("Lehmer's and Hölder's Central tendencies", lines 94–144):

* Eq. `(1)` (`\label{Kolmogorov}`, lines 99–102): `kolmogorovCentrality`,
  `kolmogorovCentrality_def`, `kolmogorovCentrality_apply`, `kolmogorovCentrality_eq_of_eq`,
  `kolmogorovCentrality_bounds`.
* Eq. `(2)` (`\label{Holder}`, lines 104–107): `holderCentrality`, `holderCentrality_def`,
  `holderCentrality_apply`, `holderCentrality_eq_kolmogorov`.
* Eq. `(3)` (`\label{Lehmer}`, lines 109–112): `lehmerCentrality`, `lehmerCentrality_def`,
  `lehmerCentrality_apply`.
* Sample bounds, continuity, monotonicity, and `±∞` limits (lines 114–116):
  `holderCentrality_bounds`, `lehmerCentrality_bounds`, `holderCentrality_mono`,
  `lehmerCentrality_mono`, `continuous_holderCentrality`, `continuous_lehmerCentrality`,
  `strictMono_holderCentrality`, `strictMono_lehmerCentrality`,
  `tendsto_holderCentrality_atTop`, `tendsto_holderCentrality_atBot`,
  `tendsto_lehmerCentrality_atTop`, `tendsto_lehmerCentrality_atBot`.
* Lehmer–Hölder and arithmetic mean comparisons (lines 115–117):
  `lehmerCentrality_le_holderCentrality_of_le_one`,
  `holderCentrality_le_lehmerCentrality_of_one_le`, `lehmerCentrality_eq_holderCentrality_one`,
  `lehmerCentrality_lt_holderCentrality_of_lt_one`,
  `holderCentrality_lt_lehmerCentrality_of_one_lt`,
  `lehmerCentrality_le_arithmeticMean_of_le_one`, `arithmeticMean_le_lehmerCentrality_of_one_le`,
  `holderCentrality_le_arithmeticMean_of_le_one`, `arithmeticMean_le_holderCentrality_of_one_le`,
  `lehmerCentrality_lt_arithmeticMean_of_lt_one`, `arithmeticMean_lt_lehmerCentrality_of_one_lt`,
  `holderCentrality_lt_arithmeticMean_of_lt_one`, `arithmeticMean_lt_holderCentrality_of_one_lt`.
* Pythagorean central tendencies (lines 115–116): `geometricMean_eq_lehmerCentrality_half`,
  `arithmeticMean_eq_holder_and_lehmer`, `harmonicMean_eq_holder_and_lehmer`.
* Eq. `(4)` (`\label{Arithmean}`, lines 120–124): `lehmerVWeight`, `holderVWeight`,
  `sum_lehmerVWeight_eq_one`, `lehmerCentrality_eq_sum_lehmerVWeight`,
  `sum_holderVWeight_eq_holder_rpow`, `holderCentrality_eq_rpow_sum_holderVWeight`,
  `lehmerCentrality_eq_holderCentrality_ratio`.
* Two-point relevance benchmark on `x = ![6 / 10, 2]` (lines 124–125, Fig. 1):
  `holderVWeight_benchmark_small`, `holderVWeight_benchmark_large`,
  `lehmerVWeight_benchmark_small`, `lehmerVWeight_benchmark_large`,
  `strictAnti_holderVWeight_small`, `strictMono_holderVWeight_large`,
  `strictAnti_lehmerVWeight_small`, `strictMono_lehmerVWeight_large`.
-/

@[expose] public section

open Filter Topology PaperLib

namespace Papers.arxiv_2405_00964

/-! ### 1. Kolmogorov Generalized `f`-Centrality -/

section KolmogorovCentrality

/-- The Kolmogorov generalized `f`-central tendency of observations `x : Fin n → ℝ` with
respect to `f : ℝ → ℝ` on `[0, ∞)`. -/
noncomputable def kolmogorovCentrality (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.kolmogorovMean Finset.univ f x

/-- Definitional bridge from `kolmogorovCentrality` to `Real.kolmogorovMean`. -/
theorem kolmogorovCentrality_def (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    kolmogorovCentrality n f x = Real.kolmogorovMean Finset.univ f x := rfl

/-- Pointwise evaluation formula for `kolmogorovCentrality`. -/
@[simp, grind =]
theorem kolmogorovCentrality_apply (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    kolmogorovCentrality n f x =
      Function.invFunOn f (Set.Ici 0) ((n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)) := by
  rw [kolmogorovCentrality_def, Real.kolmogorovMean_apply, Finset.card_fin]

/-- Characterization of `kolmogorovCentrality`: if `f` is strictly increasing on `[0, ∞)` and
`y ≥ 0` satisfies `f y = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)`, then
`kolmogorovCentrality n f x = y`. -/
theorem kolmogorovCentrality_eq_of_eq {n : ℕ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0)) {y : ℝ} (hy₀ : 0 ≤ y)
    (hy : f y = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)) :
    kolmogorovCentrality n f x = y := by
  rw [kolmogorovCentrality_def]
  apply Real.kolmogorovMean_eq_of_eq hf_mono hy₀
  simpa using hy

/-- Sample internality bounds for `kolmogorovCentrality`: on a nonempty sample of nonnegative
observations, `kolmogorovCentrality n f x` lies between the minimum and maximum sample values
whenever `f` is continuous and strictly increasing on `[0, ∞)`. -/
theorem kolmogorovCentrality_bounds {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤
        kolmogorovCentrality n f x ∧
      kolmogorovCentrality n f x ≤
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  rw [kolmogorovCentrality_def]
  exact ⟨Real.inf'_le_kolmogorovMean _ hf_mono hf_cont (fun i _ ↦ hx i),
    Real.kolmogorovMean_le_sup' _ hf_mono hf_cont (fun i _ ↦ hx i)⟩

end KolmogorovCentrality

/-! ### 2. Weighted Hölder Centrality -/

section HolderCentrality

/-- The weighted Hölder central tendency of observations `x : Fin n → ℝ` with weights
`w : Fin n → ℝ` and order `α : ℝ`. -/
noncomputable def holderCentrality (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) : ℝ :=
  Real.holderMean Finset.univ w x α

/-- Definitional bridge from `holderCentrality` to `Real.holderMean`. -/
theorem holderCentrality_def (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) :
    holderCentrality n w x α = Real.holderMean Finset.univ w x α := rfl

/-- Pointwise evaluation formula for `holderCentrality`. -/
@[grind =]
theorem holderCentrality_apply (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) :
    holderCentrality n w x α =
      if α = 0 then
        Real.exp ((∑ i : Fin n, w i * Real.log (x i)) / ∑ i : Fin n, w i)
      else
        ((∑ i : Fin n, w i * x i ^ α) / ∑ i : Fin n, w i) ^ (1 / α) :=
  Real.holderMean_def Finset.univ w x α

/-- At order `α = 0`, `holderCentrality` reduces to the weighted geometric mean. -/
@[simp, grind =]
theorem holderCentrality_zero (n : ℕ) (w x : Fin n → ℝ) :
    holderCentrality n w x 0 =
      Real.exp ((∑ i : Fin n, w i * Real.log (x i)) / ∑ i : Fin n, w i) :=
  Real.holderMean_zero Finset.univ w x

/-- For nonzero order `α ≠ 0`, `holderCentrality` evaluates to the `1 / α`-th power of the
weighted `α`-th moment. -/
@[grind =]
theorem holderCentrality_apply_of_ne_zero (n : ℕ) (w x : Fin n → ℝ) {α : ℝ} (hα : α ≠ 0) :
    holderCentrality n w x α =
      ((∑ i : Fin n, w i * x i ^ α) / ∑ i : Fin n, w i) ^ (1 / α) :=
  Real.holderMean_apply_of_ne_zero Finset.univ w x hα

/-- At order `α = 1`, `holderCentrality` reduces to the weighted arithmetic mean. -/
@[simp, grind =]
theorem holderCentrality_one (n : ℕ) (w x : Fin n → ℝ) :
    holderCentrality n w x 1 = (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i :=
  Real.holderMean_one Finset.univ w x

/-- For uniform unit weights and positive order `α > 0` on nonnegative observations,
`holderCentrality` coincides with `kolmogorovCentrality` for `t ↦ t ^ α`. -/
theorem holderCentrality_eq_kolmogorov (n : ℕ) (x : Fin n → ℝ) {α : ℝ}
    (hα : 0 < α) (hx : ∀ i, 0 ≤ x i) :
    holderCentrality n (fun _ ↦ 1) x α = kolmogorovCentrality n (fun t ↦ t ^ α) x := by
  rw [holderCentrality_def, kolmogorovCentrality_def]
  exact Real.holderMean_eq_kolmogorovMean Finset.univ x hα (fun i _ ↦ hx i)

/-- Sample internality bounds for `holderCentrality`: on a nonempty positive sample with
nonnegative weights summing to a positive total, `holderCentrality n w x α` lies between the
minimum and maximum sample values. -/
theorem holderCentrality_bounds {n : ℕ} (hn : 0 < n) {w x : Fin n → ℝ} (α : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i) :
    (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤
        holderCentrality n w x α ∧
      holderCentrality n w x α ≤
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  rw [holderCentrality_def]
  exact ⟨Real.inf'_le_holderMean _ α (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_sum,
    Real.holderMean_le_sup' _ α (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_sum⟩

/-- Monotonicity of `holderCentrality` with respect to the order parameter `α`. -/
theorem holderCentrality_mono {n : ℕ} {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i)
    {α β : ℝ} (hαβ : α ≤ β) :
    holderCentrality n w x α ≤ holderCentrality n w x β := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hw_sum
  rw [holderCentrality_def, holderCentrality_def]
  exact Real.holderMean_mono hs (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_sum hαβ

end HolderCentrality

/-! ### 3. Weighted Lehmer Centrality -/

section LehmerCentrality

/-- The weighted Lehmer central tendency of observations `x : Fin n → ℝ` with weights
`w : Fin n → ℝ` and order `α : ℝ`. -/
noncomputable def lehmerCentrality (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) : ℝ :=
  Real.lehmerMean Finset.univ w x α

/-- Definitional bridge from `lehmerCentrality` to `Real.lehmerMean`. -/
theorem lehmerCentrality_def (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) :
    lehmerCentrality n w x α = Real.lehmerMean Finset.univ w x α := rfl

/-- Pointwise evaluation formula for `lehmerCentrality`. -/
@[grind =]
theorem lehmerCentrality_apply (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) :
    lehmerCentrality n w x α =
      (∑ i : Fin n, w i * x i ^ α) / (∑ i : Fin n, w i * x i ^ (α - 1)) :=
  Real.lehmerMean_apply Finset.univ w x α

/-- Sample internality bounds for `lehmerCentrality`: on a nonempty positive sample with
nonnegative weights summing to a positive total, `lehmerCentrality n w x α` lies between the
minimum and maximum sample values. -/
theorem lehmerCentrality_bounds {n : ℕ} (hn : 0 < n) {w x : Fin n → ℝ} (α : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i) :
    (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤
        lehmerCentrality n w x α ∧
      lehmerCentrality n w x α ≤
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  rw [lehmerCentrality_def]
  exact ⟨Real.inf'_le_lehmerMean _ α (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_sum,
    Real.lehmerMean_le_sup' _ α (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_sum⟩

/-- Monotonicity of `lehmerCentrality` with respect to the order parameter `α`. -/
theorem lehmerCentrality_mono {n : ℕ} {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) {α β : ℝ} (hαβ : α ≤ β) :
    lehmerCentrality n w x α ≤ lehmerCentrality n w x β := by
  rw [lehmerCentrality_def, lehmerCentrality_def]
  exact Real.lehmerMean_mono (fun i _ ↦ hx i) (fun i _ ↦ hw i) hαβ

end LehmerCentrality

/-! ### 4. Lehmer–Hölder Comparisons and Pythagorean Central Tendencies -/

section ComparisonsAndPythagorean

/-- For `α ≤ 1`, the weighted Lehmer central tendency is bounded above by the weighted Hölder
central tendency of the same order. -/
theorem lehmerCentrality_le_holderCentrality_of_le_one {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hα : α ≤ 1) :
    lehmerCentrality n w x α ≤ holderCentrality n w x α := by
  rw [lehmerCentrality_def, holderCentrality_def]
  exact Real.lehmerMean_le_holderMean_of_le_one (fun i _ ↦ hx i) (fun i _ ↦ hw i) hα

/-- For `1 ≤ α`, the weighted Hölder central tendency is bounded above by the weighted Lehmer
central tendency of the same order. -/
theorem holderCentrality_le_lehmerCentrality_of_one_le {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hα : 1 ≤ α) :
    holderCentrality n w x α ≤ lehmerCentrality n w x α := by
  rw [lehmerCentrality_def, holderCentrality_def]
  exact Real.holderMean_le_lehmerMean_of_one_le (fun i _ ↦ hx i) (fun i _ ↦ hw i) hα

/-- At order `α = 1`, the weighted Lehmer and Hölder central tendencies coincide. -/
@[simp, grind =]
theorem lehmerCentrality_eq_holderCentrality_one (n : ℕ) (w x : Fin n → ℝ) :
    lehmerCentrality n w x 1 = holderCentrality n w x 1 := by
  rw [lehmerCentrality_def, holderCentrality_def]
  exact Real.lehmerMean_one Finset.univ w x

/-- For `α ≤ 1`, the weighted Lehmer central tendency is bounded above by the weighted arithmetic
mean. -/
theorem lehmerCentrality_le_arithmeticMean_of_le_one {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hα : α ≤ 1) :
    lehmerCentrality n w x α ≤ (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i := by
  rw [lehmerCentrality_def, ← Real.holderMean_one Finset.univ w x]
  exact Real.lehmerMean_le_holderMean_one (fun i _ ↦ hx i) (fun i _ ↦ hw i) hα

/-- For `1 ≤ α`, the weighted arithmetic mean is bounded above by the weighted Lehmer central
tendency. -/
theorem arithmeticMean_le_lehmerCentrality_of_one_le {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hα : 1 ≤ α) :
    (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i ≤ lehmerCentrality n w x α := by
  rw [lehmerCentrality_def, ← Real.holderMean_one Finset.univ w x]
  exact Real.holderMean_one_le_lehmerMean (fun i _ ↦ hx i) (fun i _ ↦ hw i) hα

/-- For `α ≤ 1`, the weighted Hölder central tendency is bounded above by the weighted arithmetic
mean. -/
theorem holderCentrality_le_arithmeticMean_of_le_one {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i)
    (hα : α ≤ 1) :
    holderCentrality n w x α ≤ (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i := by
  rw [← holderCentrality_one n w x]
  exact holderCentrality_mono hx hw hw_sum hα

/-- For `1 ≤ α`, the weighted arithmetic mean is bounded above by the weighted Hölder central
tendency. -/
theorem arithmeticMean_le_holderCentrality_of_one_le {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i)
    (hα : 1 ≤ α) :
    (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i ≤ holderCentrality n w x α := by
  rw [← holderCentrality_one n w x]
  exact holderCentrality_mono hx hw hw_sum hα

/-- For two positive observations with equal positive weights, both the order-`0` Hölder central
tendency and the order-`1 / 2` Lehmer central tendency equal the geometric mean `√(x 0 * x 1)`. -/
theorem geometricMean_eq_lehmerCentrality_half (w x : Fin 2 → ℝ)
    (hw₀ : 0 < w 0) (hw₁ : w 0 = w 1) (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    holderCentrality 2 w x 0 = √(x 0 * x 1) ∧
      lehmerCentrality 2 w x (1 / 2) = √(x 0 * x 1) := by
  have h := Real.lehmerMean_half_pair w x hw₀ hw₁ hx₀ hx₁
  rw [holderCentrality_def, lehmerCentrality_def]
  exact ⟨h.2.symm, h.1⟩

/-- Both the order-`1` Hölder central tendency and the order-`1` Lehmer central tendency equal
the weighted arithmetic mean. -/
theorem arithmeticMean_eq_holder_and_lehmer (n : ℕ) (w x : Fin n → ℝ) :
    holderCentrality n w x 1 = (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i ∧
      lehmerCentrality n w x 1 = (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i := by
  rw [holderCentrality_def, lehmerCentrality_def, Real.lehmerMean_one, Real.holderMean_one]
  exact ⟨rfl, rfl⟩

/-- On positive observations, both the order-`(-1)` Hölder central tendency and the order-`0`
Lehmer central tendency equal the weighted harmonic mean. -/
theorem harmonicMean_eq_holder_and_lehmer (n : ℕ) (w x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    holderCentrality n w x (-1) = (∑ i : Fin n, w i) / ∑ i : Fin n, w i / x i ∧
      lehmerCentrality n w x 0 = (∑ i : Fin n, w i) / ∑ i : Fin n, w i / x i := by
  rw [holderCentrality_def, lehmerCentrality_def,
    Real.lehmerMean_zero Finset.univ w x (fun i _ ↦ hx i),
    Real.holderMean_neg_one Finset.univ w x (fun i _ ↦ hx i)]
  exact ⟨rfl, rfl⟩

end ComparisonsAndPythagorean

/-! ### 5. Value-Selection `v`-Weights and Two-Point Relevance Benchmark -/

section VWeights

/-- The normalized Lehmer value-selection weight `v_l` of observation `i : Fin n`. -/
noncomputable def lehmerVWeight (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) (i : Fin n) : ℝ :=
  Real.lehmerWeight Finset.univ w x α i

/-- Definitional bridge from `lehmerVWeight` to `Real.lehmerWeight`. -/
theorem lehmerVWeight_def (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    lehmerVWeight n w x α i = Real.lehmerWeight Finset.univ w x α i := rfl

/-- Pointwise evaluation formula for `lehmerVWeight`. -/
@[simp, grind =]
theorem lehmerVWeight_apply (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    lehmerVWeight n w x α i =
      (w i * x i ^ (α - 1)) / ∑ m : Fin n, w m * x m ^ (α - 1) :=
  Real.lehmerWeight_apply Finset.univ w x α i

/-- The Hölder value-selection weight `v_h` of observation `i : Fin n`. -/
noncomputable def holderVWeight (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) (i : Fin n) : ℝ :=
  Real.holderWeight Finset.univ w x α i

/-- Definitional bridge from `holderVWeight` to `Real.holderWeight`. -/
theorem holderVWeight_def (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    holderVWeight n w x α i = Real.holderWeight Finset.univ w x α i := rfl

/-- Pointwise evaluation formula for `holderVWeight`. -/
@[simp, grind =]
theorem holderVWeight_apply (n : ℕ) (w x : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    holderVWeight n w x α i =
      (w i * x i ^ (α - 1)) / ∑ m : Fin n, w m :=
  Real.holderWeight_apply Finset.univ w x α i

/-- The Lehmer value-selection weights sum to `1` over all `i : Fin n`. -/
theorem sum_lehmerVWeight_eq_one {n : ℕ} {w x : Fin n → ℝ} (α : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i) :
    ∑ i : Fin n, lehmerVWeight n w x α i = 1 := by
  simp_rw [lehmerVWeight_def]
  exact Real.sum_lehmerWeight_eq_one α (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_sum

/-- Barycentric representation of `lehmerCentrality` in terms of `lehmerVWeight`. -/
theorem lehmerCentrality_eq_sum_lehmerVWeight {n : ℕ} {w x : Fin n → ℝ} (α : ℝ)
    (hx : ∀ i, 0 < x i) :
    lehmerCentrality n w x α = ∑ i : Fin n, lehmerVWeight n w x α i * x i := by
  simp_rw [lehmerCentrality_def, lehmerVWeight_def]
  exact (Real.sum_lehmerWeight_mul_eq_lehmerMean α (fun i _ ↦ hx i)).symm

/-- For `α ≠ 1`, the sum of Hölder value-selection weights equals
`holderCentrality n w x (α - 1) ^ (α - 1)`. -/
theorem sum_holderVWeight_eq_holder_rpow {n : ℕ} {w x : Fin n → ℝ} {α : ℝ} (hα : α ≠ 1)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) :
    ∑ i : Fin n, holderVWeight n w x α i =
      holderCentrality n w x (α - 1) ^ (α - 1) := by
  simp_rw [holderVWeight_def, holderCentrality_def]
  exact Real.sum_holderWeight_eq_holderMean_rpow hα (fun i _ ↦ hx i) (fun i _ ↦ hw i)

/-- For `α ≠ 0`, `holderCentrality` equals the `1 / α`-th power of the `holderVWeight`-weighted
sum of observations. -/
theorem holderCentrality_eq_rpow_sum_holderVWeight {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hα : α ≠ 0) (hx : ∀ i, 0 < x i) :
    holderCentrality n w x α =
      (∑ i : Fin n, holderVWeight n w x α i * x i) ^ (1 / α) := by
  simp_rw [holderCentrality_def, holderVWeight_def]
  exact (Real.sum_holderWeight_mul_rpow_eq_holderMean hα (fun i _ ↦ hx i)).symm

/-- Bridge identity expressing `lehmerCentrality` as a ratio of powers of `holderCentrality`
for `α ∉ {0, 1}`. -/
theorem lehmerCentrality_eq_holderCentrality_ratio {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hw_sum : 0 < ∑ i : Fin n, w i)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) :
    lehmerCentrality n w x α =
      holderCentrality n w x α ^ α / holderCentrality n w x (α - 1) ^ (α - 1) := by
  rw [lehmerCentrality_def, holderCentrality_def, holderCentrality_def]
  exact Real.lehmerMean_eq_holderMean_div hα₀ hα₁ hw_sum (fun i _ ↦ hx i) (fun i _ ↦ hw i)

/-- On the two-point equiprobable benchmark `x = ![6 / 10, 2]` with unit weights, the Hölder
value-selection weight on `6 / 10` is strictly decreasing in `α`. -/
theorem strictAnti_holderVWeight_small :
    StrictAnti (fun α ↦ holderVWeight 2 ![1, 1] ![6 / 10, 2] α 0) := by
  simp_rw [holderVWeight_def]
  refine Real.strictAnti_holderWeight_of_lt_one (Finset.mem_univ 0)
    (by norm_num) (fun m _ ↦ by fin_cases m <;> norm_num) (by norm_num) (by norm_num)

/-- On the two-point equiprobable benchmark `x = ![6 / 10, 2]` with unit weights, the Hölder
value-selection weight on `2` is strictly increasing in `α`. -/
theorem strictMono_holderVWeight_large :
    StrictMono (fun α ↦ holderVWeight 2 ![1, 1] ![6 / 10, 2] α 1) := by
  simp_rw [holderVWeight_def]
  refine Real.strictMono_holderWeight_of_one_lt (Finset.mem_univ 1)
    (by norm_num) (fun m _ ↦ by fin_cases m <;> norm_num) (by norm_num)

/-- On the two-point equiprobable benchmark `x = ![6 / 10, 2]` with unit weights, the Lehmer
value-selection weight on `6 / 10` is strictly decreasing in `α`. -/
theorem strictAnti_lehmerVWeight_small :
    StrictAnti (fun α ↦ lehmerVWeight 2 ![1, 1] ![6 / 10, 2] α 0) := by
  simp_rw [lehmerVWeight_def]
  exact Real.strictAnti_lehmerWeight_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- On the two-point equiprobable benchmark `x = ![6 / 10, 2]` with unit weights, the Lehmer
value-selection weight on `2` is strictly increasing in `α`. -/
theorem strictMono_lehmerVWeight_large :
    StrictMono (fun α ↦ lehmerVWeight 2 ![1, 1] ![6 / 10, 2] α 1) := by
  simp_rw [lehmerVWeight_def]
  exact Real.strictMono_lehmerWeight_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact formula for `holderVWeight` on `x = ![6 / 10, 2]` with equal unit weights at `6 / 10`. -/
theorem holderVWeight_benchmark_small (α : ℝ) :
    holderVWeight 2 ![1, 1] ![6 / 10, 2] α 0 = (6 / 10 : ℝ) ^ (α - 1) / 2 := by
  simp [holderVWeight_apply, Fin.sum_univ_two]
  norm_num

/-- Exact formula for `holderVWeight` on `x = ![6 / 10, 2]` with equal unit weights at `2`. -/
theorem holderVWeight_benchmark_large (α : ℝ) :
    holderVWeight 2 ![1, 1] ![6 / 10, 2] α 1 = (2 : ℝ) ^ (α - 1) / 2 := by
  simp [holderVWeight_apply, Fin.sum_univ_two]
  norm_num

/-- Exact formula for `lehmerVWeight` on `x = ![6 / 10, 2]` with equal unit weights at `6 / 10`. -/
theorem lehmerVWeight_benchmark_small (α : ℝ) :
    lehmerVWeight 2 ![1, 1] ![6 / 10, 2] α 0 =
      (6 / 10 : ℝ) ^ (α - 1) / ((6 / 10 : ℝ) ^ (α - 1) + (2 : ℝ) ^ (α - 1)) := by
  simp [lehmerVWeight_apply, Fin.sum_univ_two]

/-- Exact formula for `lehmerVWeight` on `x = ![6 / 10, 2]` with equal unit weights at `2`. -/
theorem lehmerVWeight_benchmark_large (α : ℝ) :
    lehmerVWeight 2 ![1, 1] ![6 / 10, 2] α 1 =
      (2 : ℝ) ^ (α - 1) / ((6 / 10 : ℝ) ^ (α - 1) + (2 : ℝ) ^ (α - 1)) := by
  simp [lehmerVWeight_apply, Fin.sum_univ_two]

end VWeights

/-! ### 6. Continuity, Strict Monotonicity, Strict Separation, and `±∞` Limits -/

section ContinuityAndLimits

private lemma finset_univ_nonempty_of_sum_pos {n : ℕ} {w : Fin n → ℝ}
    (hw_sum : 0 < ∑ i : Fin n, w i) :
    (Finset.univ : Finset (Fin n)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  simp [hempty] at hw_sum

/-- Continuity of `holderCentrality n w x` with respect to the order parameter `α : ℝ`. -/
theorem continuous_holderCentrality {n : ℕ} {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i) :
    Continuous (fun α : ℝ ↦ holderCentrality n w x α) := by
  simp_rw [holderCentrality_def]
  exact Real.continuous_holderMean (finset_univ_nonempty_of_sum_pos hw_sum)
    (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_sum

/-- Continuity of `lehmerCentrality n w x` with respect to the order parameter `α : ℝ`. -/
theorem continuous_lehmerCentrality {n : ℕ} {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i : Fin n, w i) :
    Continuous (fun α : ℝ ↦ lehmerCentrality n w x α) := by
  have hw_pos : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < w i := by
    by_contra! hle
    have hsum : ∑ i : Fin n, w i ≤ 0 := Finset.sum_nonpos fun i hi ↦ hle i hi
    linarith
  simp_rw [lehmerCentrality_def]
  exact Real.continuous_lehmerMean (fun i _ ↦ hx i) (fun i _ ↦ hw i) hw_pos

/-- As `α → +∞`, `holderCentrality n w x α` converges to the sample maximum. -/
theorem tendsto_holderCentrality_atTop {n : ℕ} (hn : 0 < n) {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) :
    Tendsto (fun α : ℝ ↦ holderCentrality n w x α) atTop
      (𝓝 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x)) := by
  simp_rw [holderCentrality_def]
  exact Real.tendsto_holderMean_atTop ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i _ ↦ hx i) (fun i _ ↦ hw i)

/-- As `α → -∞`, `holderCentrality n w x α` converges to the sample minimum. -/
theorem tendsto_holderCentrality_atBot {n : ℕ} (hn : 0 < n) {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) :
    Tendsto (fun α : ℝ ↦ holderCentrality n w x α) atBot
      (𝓝 ((Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x)) := by
  simp_rw [holderCentrality_def]
  exact Real.tendsto_holderMean_atBot ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i _ ↦ hx i) (fun i _ ↦ hw i)

/-- As `α → +∞`, `lehmerCentrality n w x α` converges to the sample maximum. -/
theorem tendsto_lehmerCentrality_atTop {n : ℕ} (hn : 0 < n) {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) :
    Tendsto (fun α : ℝ ↦ lehmerCentrality n w x α) atTop
      (𝓝 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x)) := by
  simp_rw [lehmerCentrality_def]
  exact Real.tendsto_lehmerMean_atTop ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i _ ↦ hx i) (fun i _ ↦ hw i)

/-- As `α → -∞`, `lehmerCentrality n w x α` converges to the sample minimum. -/
theorem tendsto_lehmerCentrality_atBot {n : ℕ} (hn : 0 < n) {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) :
    Tendsto (fun α : ℝ ↦ lehmerCentrality n w x α) atBot
      (𝓝 ((Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x)) := by
  simp_rw [lehmerCentrality_def]
  exact Real.tendsto_lehmerMean_atBot ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i _ ↦ hx i) (fun i _ ↦ hw i)

/-- Strict monotonicity of `holderCentrality n w x` in `α` under nondegeneracy. -/
theorem strictMono_holderCentrality {n : ℕ} {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) :
    StrictMono (fun α : ℝ ↦ holderCentrality n w x α) := by
  obtain ⟨i, j, hi, hj, hxij⟩ := h_nondeg
  simp_rw [holderCentrality_def]
  exact Real.strictMono_holderMean (fun m _ ↦ hx m) (fun m _ ↦ hw m)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hi, hj, hxij⟩

/-- Strict monotonicity of `lehmerCentrality n w x` in `α` under nondegeneracy. -/
theorem strictMono_lehmerCentrality {n : ℕ} {w x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) :
    StrictMono (fun α : ℝ ↦ lehmerCentrality n w x α) := by
  obtain ⟨i, j, hi, hj, hxij⟩ := h_nondeg
  simp_rw [lehmerCentrality_def]
  exact Real.strictMono_lehmerMean (fun m _ ↦ hx m) (fun m _ ↦ hw m)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hi, hj, hxij⟩

/-- Strict Lehmer–Hölder upper bound `lehmerCentrality < holderCentrality` for `α < 1`. -/
theorem lehmerCentrality_lt_holderCentrality_of_lt_one {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : α < 1) :
    lehmerCentrality n w x α < holderCentrality n w x α := by
  obtain ⟨i, j, hi, hj, hxij⟩ := h_nondeg
  rw [lehmerCentrality_def, holderCentrality_def]
  exact Real.lehmerMean_lt_holderMean_of_lt_one (fun m _ ↦ hx m) (fun m _ ↦ hw m)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hi, hj, hxij⟩ hα

/-- Strict Lehmer–Hölder lower bound `holderCentrality < lehmerCentrality` for `1 < α`. -/
theorem holderCentrality_lt_lehmerCentrality_of_one_lt {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : 1 < α) :
    holderCentrality n w x α < lehmerCentrality n w x α := by
  obtain ⟨i, j, hi, hj, hxij⟩ := h_nondeg
  rw [lehmerCentrality_def, holderCentrality_def]
  exact Real.holderMean_lt_lehmerMean_of_one_lt (fun m _ ↦ hx m) (fun m _ ↦ hw m)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hi, hj, hxij⟩ hα

/-- For `α < 1` under nondegeneracy, `lehmerCentrality` is strictly below the arithmetic mean. -/
theorem lehmerCentrality_lt_arithmeticMean_of_lt_one {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : α < 1) :
    lehmerCentrality n w x α < (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i := by
  rw [← holderCentrality_one n w x, ← lehmerCentrality_eq_holderCentrality_one n w x]
  exact strictMono_lehmerCentrality hx hw h_nondeg hα

/-- For `1 < α` under nondegeneracy, `lehmerCentrality` is strictly above the arithmetic mean. -/
theorem arithmeticMean_lt_lehmerCentrality_of_one_lt {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : 1 < α) :
    (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i < lehmerCentrality n w x α := by
  rw [← holderCentrality_one n w x, ← lehmerCentrality_eq_holderCentrality_one n w x]
  exact strictMono_lehmerCentrality hx hw h_nondeg hα

/-- For `α < 1` under nondegeneracy, `holderCentrality` is strictly below the arithmetic mean. -/
theorem holderCentrality_lt_arithmeticMean_of_lt_one {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : α < 1) :
    holderCentrality n w x α < (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i := by
  rw [← holderCentrality_one n w x]
  exact strictMono_holderCentrality hx hw h_nondeg hα

/-- For `1 < α` under nondegeneracy, `holderCentrality` is strictly above the arithmetic mean. -/
theorem arithmeticMean_lt_holderCentrality_of_one_lt {n : ℕ} {w x : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i j : Fin n, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : 1 < α) :
    (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i < holderCentrality n w x α := by
  rw [← holderCentrality_one n w x]
  exact strictMono_holderCentrality hx hw h_nondeg hα

end ContinuityAndLimits

end Papers.arxiv_2405_00964
