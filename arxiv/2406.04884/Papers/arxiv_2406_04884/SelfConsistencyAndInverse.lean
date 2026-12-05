module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v1),
   https://arxiv.org/abs/2406.04884v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04884.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2406_04884.KuramotoPhaseTransition
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Finite-Dimensional Self-Consistency Reduction and Inverse Confining Potential Problem

Finite-dimensional reduction of the Kirkwood–Monroe equation for stationary states under
multichromatic cosine-polynomial potentials (both the general cosine–sine expansion and the pure
cosine reduction for even densities), non-stationarity of the uniform density under non-constant
confining potentials, translation invariance when the confining potential vanishes, specialization
to the bichromatic interaction potential, and the inverse problem of constructing a confining
potential realizing a prescribed target density.

## Main declarations

- `not_isKirkwoodMonroe_uniformDensity_of_nonconst_confining`,
  `not_isStationaryPDE_uniformDensity_of_nonconst_confining`
- `selfConsistencyExponent`, `selfConsistencyZ`, `selfConsistencyDensity`,
  `SatisfiesSelfConsistency`
- `isKirkwoodMonroe_cosPoly_general`, `selfConsistency_of_isKirkwoodMonroe_even`,
  `isKirkwoodMonroe_of_satisfiesSelfConsistency`, `isStationaryPDE_of_satisfiesSelfConsistency`,
  `isKirkwoodMonroe_even_iff_selfConsistency`, `non_even_stationary_counterexample`
- `selfConsistencyDensity_zero_of_no_confining`, `satisfiesSelfConsistency_zero_of_no_confining`
- `isKirkwoodMonroe_translate`
- `bichromaticCoeff`, `bichromaticZ`, `bichromaticDensity`,
  `SatisfiesBichromaticSelfConsistency`, `isKirkwoodMonroe_bichromatic_even_iff`
- `integral_exp_bichromatic_gt_neg`, `integral_exp_cos_add_cos_two_ne_neg`,
  `erratum_selfConsistencyZ_sign_counterexample`
- `vanishingCosDensity`, `lemma_inverse_potential_counterexample`,
  `lemma_inverse_potential_line258_sign_counterexample`,
  `inverse_mode_bound_line261_counterexample`
- `inverseConfiningPotential`, `inverseConfiningPotential_spec`,
  `exists_confiningPotential_of_pos`, `inverseConfiningPotential_cosPoly_modes`,
  `exists_cosPoly_confiningPotential_of_log_cosPoly`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v1`):
  Section 2.1 (`e:stationary_state`, lines 220–261) and Section 2.2 (`stationaryrho`,
  lines 291–306).

## Formalization Notes

- In Eq. `(e:stationary_state)` (`arXiv:2406.04884v1`, lines 234–238) and Eq. `(stationaryrho)`
  (lines 291–303), omitting sine moments requires `Function.Even ρ`
  (`non_even_stationary_counterexample`), and the normalization constant `Z` on line 238 omits the
  minus sign before `β` in the exponent (`erratum_selfConsistencyZ_sign_counterexample`).
- In the inverse confining potential lemma (`arXiv:2406.04884v1`, lines 249–259), non-negativity
  of `ρ̂` is insufficient (`lemma_inverse_potential_counterexample`), and line 258 writes `+`
  instead of `-` before `W ⋆ ρ̂` (`lemma_inverse_potential_line258_sign_counterexample`). Requiring
  strict positivity `∀ x, 0 < ρ̂ x` and taking `V = -β⁻¹ log ρ̂ - κ (W ⋆ ρ̂) + c` yields
  `exists_confiningPotential_of_pos`.
- On line 261, bounding the confining potential modes by `max n M` holds when `log ρ` (rather than
  `ρ` itself) has at most `M` cosine modes (`inverse_mode_bound_line261_counterexample`,
  `exists_cosPoly_confiningPotential_of_log_cosPoly`).
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Set Filter

/-! ### Finite-dimensional self-consistency reduction -/

/-- Exponent `-β ∑_{k=1}^{max n' n} (v_k + r_k a_k) cos(k x)` in the self-consistency density,
with `v_k = 0` for `k > n'` and `a_k = 0` for `k > n`. -/
noncomputable def selfConsistencyExponent (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) (x : ℝ) : ℝ :=
  -β * ∑ k ∈ Finset.Icc 1 (max n' n),
    ((if k ≤ n' then v k else 0) + r k * (if k ≤ n then a k else 0)) *
      Real.cos ((k : ℝ) * x)

/-- Normalization constant `Z = ∫_0^{2π} exp(selfConsistencyExponent β v a r n' n y) dy`. -/
noncomputable def selfConsistencyZ (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..(2 * π), Real.exp (selfConsistencyExponent β v a r n' n y)

/-- Normalized stationary density ansatz `exp(selfConsistencyExponent β v a r n' n x) / Z`. -/
noncomputable def selfConsistencyDensity (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (selfConsistencyExponent β v a r n' n x) / selfConsistencyZ β v a r n' n

/-- Finite-dimensional self-consistency system: for every `1 ≤ l ≤ max n' n`, `r_l` equals the
`l`-th cosine Fourier moment of `selfConsistencyDensity β v a r n' n`. -/
def SatisfiesSelfConsistency (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) : Prop :=
  ∀ l ∈ Finset.Icc 1 (max n' n),
    r l = ∫ x in (0 : ℝ)..(2 * π),
      Real.cos ((l : ℝ) * x) * selfConsistencyDensity β v a r n' n x

lemma selfConsistencyExponent_def (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    selfConsistencyExponent β v a r n' n = fun x ↦
      -β * ∑ k ∈ Finset.Icc 1 (max n' n),
        ((if k ≤ n' then v k else 0) + r k * (if k ≤ n then a k else 0)) *
          Real.cos ((k : ℝ) * x) := rfl

lemma selfConsistencyDensity_def (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    selfConsistencyDensity β v a r n' n = fun x ↦
      Real.exp (selfConsistencyExponent β v a r n' n x) / selfConsistencyZ β v a r n' n := rfl

/-- `selfConsistencyExponent` is an even function of `x`. -/
theorem selfConsistencyExponent_even (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    Function.Even (selfConsistencyExponent β v a r n' n) := by
  intro x
  simp only [selfConsistencyExponent]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_neg, Real.cos_neg]

/-- `selfConsistencyExponent` is `2π`-periodic. -/
theorem selfConsistencyExponent_periodic (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    Function.Periodic (selfConsistencyExponent β v a r n' n) (2 * π) := by
  intro x
  simp only [selfConsistencyExponent]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℝ) * (2 * π) by ring,
    Real.cos_add_nat_mul_two_pi]

/-- `selfConsistencyExponent` is smooth (`C^∞`). -/
theorem contDiff_selfConsistencyExponent (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (selfConsistencyExponent β v a r n' n) := by
  rw [selfConsistencyExponent_def]
  refine ContDiff.mul contDiff_const (ContDiff.sum fun k _ ↦ ContDiff.mul contDiff_const ?_)
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- The self-consistency normalization constant `selfConsistencyZ` is strictly positive. -/
theorem selfConsistencyZ_pos (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    0 < selfConsistencyZ β v a r n' n := by
  have hcont : Continuous (fun y ↦ Real.exp (selfConsistencyExponent β v a r n' n y)) :=
    Real.continuous_exp.comp (contDiff_selfConsistencyExponent β v a r n' n).continuous
  exact intervalIntegral.integral_pos (by positivity) hcont.continuousOn
    (fun y _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩

/-- `selfConsistencyDensity` is strictly positive everywhere. -/
theorem selfConsistencyDensity_pos (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) (x : ℝ) :
    0 < selfConsistencyDensity β v a r n' n x :=
  div_pos (Real.exp_pos _) (selfConsistencyZ_pos β v a r n' n)

/-- `selfConsistencyDensity` is an even function of `x`. -/
theorem selfConsistencyDensity_even (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    Function.Even (selfConsistencyDensity β v a r n' n) := fun x ↦ by
  simp only [selfConsistencyDensity, selfConsistencyExponent_even β v a r n' n x]

/-- `selfConsistencyDensity` is `2π`-periodic. -/
theorem selfConsistencyDensity_periodic (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    Function.Periodic (selfConsistencyDensity β v a r n' n) (2 * π) := fun x ↦ by
  simp only [selfConsistencyDensity, selfConsistencyExponent_periodic β v a r n' n x]

/-- `selfConsistencyDensity` is smooth (`C^∞`). -/
theorem contDiff_selfConsistencyDensity (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (selfConsistencyDensity β v a r n' n) := by
  rw [selfConsistencyDensity_def]
  exact (Real.contDiff_exp.comp (contDiff_selfConsistencyExponent β v a r n' n)).div_const _

/-- `selfConsistencyDensity` integrates to `1` over `[0, 2π]`. -/
theorem integral_selfConsistencyDensity (β : ℝ) (v a r : ℕ → ℝ) (n' n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), selfConsistencyDensity β v a r n' n x = 1 := by
  simp only [selfConsistencyDensity, intervalIntegral.integral_div]
  exact div_self (selfConsistencyZ_pos β v a r n' n).ne'

private lemma sum_Icc_pad_right (f : ℕ → ℝ) {m N : ℕ} (hmN : m ≤ N) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ k ∈ Finset.Icc 1 N, if k ≤ m then f k else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_Icc, Finset.mem_filter]
  omega

/-- For any even, `2π`-periodic, interval-integrable function `ρ`, the Kirkwood–Monroe exponent
`-β (V + W ⋆ ρ)` with `V = cosPoly v n'` and `W = cosPoly a n` equals
`selfConsistencyExponent β v a (cosineMoment ρ) n' n`. -/
theorem selfConsistencyExponent_eq_neg_mul_potential_add_conv (β : ℝ) (v a : ℕ → ℝ)
    (n' n : ℕ) {ρ : ℝ → ℝ} (hρ_int : IntervalIntegrable ρ volume 0 (2 * π))
    (hρ_per : Function.Periodic ρ (2 * π)) (hρ_even : Function.Even ρ) (x : ℝ) :
    -β * (cosPoly v n' x + 1 * periodicConv (cosPoly a n) ρ x) =
      selfConsistencyExponent β v a (cosineMoment ρ) n' n x := by
  rw [one_mul, periodicConv_cosPoly hρ_int x]
  have hV : cosPoly v n' x =
      ∑ k ∈ Finset.Icc 1 (max n' n), (if k ≤ n' then v k else 0) * Real.cos ((k : ℝ) * x) := by
    rw [cosPoly_def]
    dsimp only
    rw [sum_Icc_pad_right _ (le_max_left n' n)]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hW :
      ∑ k ∈ Finset.Icc 1 n,
        a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
          sineMoment ρ k * Real.sin ((k : ℝ) * x)) =
      ∑ k ∈ Finset.Icc 1 (max n' n),
        (cosineMoment ρ k * (if k ≤ n then a k else 0)) * Real.cos ((k : ℝ) * x) := by
    have h0 :
        ∑ k ∈ Finset.Icc 1 n,
          a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
            sineMoment ρ k * Real.sin ((k : ℝ) * x)) =
        ∑ k ∈ Finset.Icc 1 n, (cosineMoment ρ k * a k) * Real.cos ((k : ℝ) * x) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [sineMoment_eq_zero_of_even hρ_per hρ_even k]; ring
    rw [h0, sum_Icc_pad_right _ (le_max_right n' n)]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hV, hW, ← Finset.sum_add_distrib, selfConsistencyExponent]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Every continuous, even, `2π`-periodic solution of the Kirkwood–Monroe equation for
cosine-polynomial potentials `V = cosPoly v n'`, `W = cosPoly a n` (with `κ = 1`) has the
self-consistency form and its cosine Fourier moments solve `SatisfiesSelfConsistency`. -/
theorem selfConsistency_of_isKirkwoodMonroe_even {β : ℝ} {v a : ℕ → ℝ} {n' n : ℕ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ (2 * π)) (hρ_even : Function.Even ρ)
    (hKM : IsKirkwoodMonroe β 1 (cosPoly v n') (cosPoly a n) ρ) :
    ρ = selfConsistencyDensity β v a (cosineMoment ρ) n' n ∧
      SatisfiesSelfConsistency β v a (cosineMoment ρ) n' n := by
  have hexp : ∀ x, -β * (cosPoly v n' x + 1 * periodicConv (cosPoly a n) ρ x) =
      selfConsistencyExponent β v a (cosineMoment ρ) n' n x :=
    selfConsistencyExponent_eq_neg_mul_potential_add_conv β v a n' n
      (hρ_cont.intervalIntegrable _ _) hρ_per hρ_even
  have hZ : kirkwoodMonroeZ β 1 (cosPoly v n') (cosPoly a n) ρ =
      selfConsistencyZ β v a (cosineMoment ρ) n' n := by
    change ∫ y in (0 : ℝ)..(2 * π),
        Real.exp (-β * (cosPoly v n' y + 1 * periodicConv (cosPoly a n) ρ y)) =
      ∫ y in (0 : ℝ)..(2 * π),
        Real.exp (selfConsistencyExponent β v a (cosineMoment ρ) n' n y)
    exact intervalIntegral.integral_congr fun y _ ↦ congrArg Real.exp (hexp y)
  have hρ_eq : ρ = selfConsistencyDensity β v a (cosineMoment ρ) n' n := by
    ext x
    have hx := hKM x
    change ρ x = Real.exp (-β * (cosPoly v n' x + 1 * periodicConv (cosPoly a n) ρ x)) /
      kirkwoodMonroeZ β 1 (cosPoly v n') (cosPoly a n) ρ at hx
    rw [hx, hexp x, hZ]
    rfl
  refine ⟨hρ_eq, fun l _ ↦ ?_⟩
  change ∫ x in (0 : ℝ)..(2 * π), Real.cos ((l : ℝ) * x) * ρ x = _
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [congrFun hρ_eq x]

/-- Conversely, any solution `r` of `SatisfiesSelfConsistency` generates an even, `2π`-periodic,
smooth Kirkwood–Monroe stationary density `selfConsistencyDensity β v a r n' n`. -/
theorem isKirkwoodMonroe_of_satisfiesSelfConsistency {β : ℝ} {v a r : ℕ → ℝ} {n' n : ℕ}
    (hSC : SatisfiesSelfConsistency β v a r n' n) :
    IsKirkwoodMonroe β 1 (cosPoly v n') (cosPoly a n) (selfConsistencyDensity β v a r n' n) := by
  set ρ := selfConsistencyDensity β v a r n' n
  have hexp : ∀ x, -β * (cosPoly v n' x + 1 * periodicConv (cosPoly a n) ρ x) =
      selfConsistencyExponent β v a r n' n x := by
    intro x
    rw [selfConsistencyExponent_eq_neg_mul_potential_add_conv β v a n' n
      ((contDiff_selfConsistencyDensity β v a r n' n).continuous.intervalIntegrable _ _)
      (selfConsistencyDensity_periodic β v a r n' n)
      (selfConsistencyDensity_even β v a r n' n) x]
    simp only [selfConsistencyExponent]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show cosineMoment ρ k = r k from (hSC k hk).symm]
  have hZ : kirkwoodMonroeZ β 1 (cosPoly v n') (cosPoly a n) ρ =
      selfConsistencyZ β v a r n' n := by
    change ∫ y in (0 : ℝ)..(2 * π),
        Real.exp (-β * (cosPoly v n' y + 1 * periodicConv (cosPoly a n) ρ y)) =
      ∫ y in (0 : ℝ)..(2 * π), Real.exp (selfConsistencyExponent β v a r n' n y)
    exact intervalIntegral.integral_congr fun y _ ↦ congrArg Real.exp (hexp y)
  intro x
  change ρ x = Real.exp (-β * (cosPoly v n' x + 1 * periodicConv (cosPoly a n) ρ x)) /
    kirkwoodMonroeZ β 1 (cosPoly v n') (cosPoly a n) ρ
  rw [hexp x, hZ]
  rfl

/-- For `β ≠ 0`, any solution `r` of `SatisfiesSelfConsistency` generates a stationary solution of
the McKean–Vlasov PDE. -/
theorem isStationaryPDE_of_satisfiesSelfConsistency {β : ℝ} (hβ : β ≠ 0) {v a r : ℕ → ℝ}
    {n' n : ℕ} (hSC : SatisfiesSelfConsistency β v a r n' n) :
    IsStationaryPDE β 1 (cosPoly v n') (cosPoly a n) (selfConsistencyDensity β v a r n' n) :=
  isStationaryPDE_of_isKirkwoodMonroe hβ
    ((contDiff_cosPoly v n').of_le (by simp))
    ((contDiff_cosPoly a n).of_le (by simp))
    (contDiff_selfConsistencyDensity β v a r n' n).continuous
    (isKirkwoodMonroe_of_satisfiesSelfConsistency hSC)

/-- Equivalence between continuous even `2π`-periodic Kirkwood–Monroe stationary states for
cosine-polynomial potentials (`κ = 1`) and solutions of the finite-dimensional self-consistency
equations. -/
theorem isKirkwoodMonroe_even_iff_selfConsistency (β : ℝ) (v a : ℕ → ℝ) (n' n : ℕ) (ρ : ℝ → ℝ) :
    (Continuous ρ ∧ Function.Periodic ρ (2 * π) ∧ Function.Even ρ ∧
        IsKirkwoodMonroe β 1 (cosPoly v n') (cosPoly a n) ρ) ↔
      ∃ r : ℕ → ℝ, SatisfiesSelfConsistency β v a r n' n ∧
        ρ = selfConsistencyDensity β v a r n' n := by
  constructor
  · rintro ⟨hcont, hper, heven, hKM⟩
    obtain ⟨hρ_eq, hSC⟩ := selfConsistency_of_isKirkwoodMonroe_even hcont hper heven hKM
    exact ⟨cosineMoment ρ, hSC, hρ_eq⟩
  · rintro ⟨r, hSC, rfl⟩
    exact ⟨(contDiff_selfConsistencyDensity β v a r n' n).continuous,
      selfConsistencyDensity_periodic β v a r n' n,
      selfConsistencyDensity_even β v a r n' n,
      isKirkwoodMonroe_of_satisfiesSelfConsistency hSC⟩

/-- Without a confining potential (`v = 0`), the zero moment vector `r = 0` gives the uniform
stationary density `1 / (2π)`. -/
theorem selfConsistencyDensity_zero_of_no_confining (β : ℝ) (a : ℕ → ℝ) (n' n : ℕ) :
    selfConsistencyDensity β 0 a 0 n' n = uniformDensity := by
  have hexp : ∀ x, selfConsistencyExponent β 0 a 0 n' n x = 0 := fun x ↦ by
    simp [selfConsistencyExponent]
  ext x
  simp only [selfConsistencyDensity, selfConsistencyZ, hexp, Real.exp_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    uniformDensity_apply, one_div]

/-- Without a confining potential (`v = 0`), the zero moment vector `r = 0` always solves the
self-consistency equations. -/
theorem satisfiesSelfConsistency_zero_of_no_confining (β : ℝ) (a : ℕ → ℝ) (n' n : ℕ) :
    SatisfiesSelfConsistency β 0 a 0 n' n := by
  intro l hl
  rw [selfConsistencyDensity_zero_of_no_confining]
  have hl0 : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
  simp only [Pi.zero_apply, uniformDensity_apply, intervalIntegral.integral_mul_const,
    integral_cos_nat_mul hl0, zero_mul]

/-! ### Translation invariance without a confining potential -/

private lemma integral_shift_periodic_two_pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (c : ℝ) :
    ∫ y in (0 : ℝ)..(2 * π), f (y + c) = ∫ y in (0 : ℝ)..(2 * π), f y := by
  have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 2 * π) f c
  rw [zero_add] at hcomp
  rw [hcomp]
  have hshift := hf.intervalIntegral_add_eq c 0
  rw [add_comm c (2 * π), zero_add] at hshift
  exact hshift

/-- Any Kirkwood–Monroe stationary state for `2π`-periodic potentials `V, W` is `2π`-periodic. -/
theorem periodic_of_isKirkwoodMonroe {β κ : ℝ} {V W ρ : ℝ → ℝ}
    (hV : Function.Periodic V (2 * π)) (hW : Function.Periodic W (2 * π))
    (hKM : IsKirkwoodMonroe β κ V W ρ) :
    Function.Periodic ρ (2 * π) := by
  intro x
  rw [hKM (x + 2 * π), hKM x]
  change Real.exp (-β * (V (x + 2 * π) + κ * periodicConv W ρ (x + 2 * π))) /
      kirkwoodMonroeZ β κ V W ρ =
    Real.exp (-β * (V x + κ * periodicConv W ρ x)) / kirkwoodMonroeZ β κ V W ρ
  rw [hV x, periodicConv_periodic hW x]

/-- Periodic convolution commutes with translations when both factors are `2π`-periodic. -/
theorem periodicConv_translate {W ρ : ℝ → ℝ} (hW : Function.Periodic W (2 * π))
    (hρ : Function.Periodic ρ (2 * π)) (x₀ x : ℝ) :
    periodicConv W (fun t ↦ ρ (t + x₀)) x = periodicConv W ρ (x + x₀) := by
  rw [periodicConv_def]
  dsimp only
  have hper : Function.Periodic (fun u ↦ W (x + x₀ - u) * ρ u) (2 * π) := fun u ↦ by
    dsimp only
    rw [show x + x₀ - (u + 2 * π) = (x + x₀ - u) - 2 * π by ring, hW.sub_eq, hρ u]
  have hfun : (fun y : ℝ ↦ W (x - y) * ρ (y + x₀)) =
      fun y ↦ W (x + x₀ - (y + x₀)) * ρ (y + x₀) := by
    ext y; rw [show x + x₀ - (y + x₀) = x - y by ring]
  rw [hfun]
  exact integral_shift_periodic_two_pi hper x₀

/-- Translation invariance of the Kirkwood–Monroe equation in the absence of a confining potential
(`V = 0`). -/
theorem isKirkwoodMonroe_translate {β κ : ℝ} {W ρ : ℝ → ℝ}
    (hW : Function.Periodic W (2 * π)) (hKM : IsKirkwoodMonroe β κ 0 W ρ) (x₀ : ℝ) :
    IsKirkwoodMonroe β κ 0 W (fun x ↦ ρ (x + x₀)) := by
  have hρ_per : Function.Periodic ρ (2 * π) :=
    periodic_of_isKirkwoodMonroe (fun _ ↦ rfl) hW hKM
  have hconv : ∀ x, periodicConv W (fun t ↦ ρ (t + x₀)) x = periodicConv W ρ (x + x₀) :=
    periodicConv_translate hW hρ_per x₀
  have hZ : kirkwoodMonroeZ β κ 0 W (fun t ↦ ρ (t + x₀)) = kirkwoodMonroeZ β κ 0 W ρ := by
    change ∫ y in (0 : ℝ)..(2 * π),
        Real.exp (-β * ((0 : ℝ → ℝ) y + κ * periodicConv W (fun t ↦ ρ (t + x₀)) y)) =
      ∫ y in (0 : ℝ)..(2 * π),
        Real.exp (-β * ((0 : ℝ → ℝ) y + κ * periodicConv W ρ y))
    simp_rw [Pi.zero_apply, hconv]
    exact integral_shift_periodic_two_pi
      (f := fun u ↦ Real.exp (-β * (0 + κ * periodicConv W ρ u)))
      (fun u ↦ by dsimp only; rw [periodicConv_periodic hW u]) x₀
  intro x
  have hx := hKM (x + x₀)
  change ρ (x + x₀) =
      Real.exp (-β * ((0 : ℝ → ℝ) (x + x₀) + κ * periodicConv W ρ (x + x₀))) /
        kirkwoodMonroeZ β κ 0 W ρ at hx
  change ρ (x + x₀) =
    Real.exp (-β * ((0 : ℝ → ℝ) x + κ * periodicConv W (fun t ↦ ρ (t + x₀)) x)) /
      kirkwoodMonroeZ β κ 0 W (fun t ↦ ρ (t + x₀))
  rw [hZ, hconv x]
  simpa only [Pi.zero_apply] using hx

/-! ### Bichromatic interaction specialization -/

/-- Coefficient sequence placing `c₁` at mode `1`, `c₂` at mode `2`, and `0` elsewhere. -/
def bichromaticCoeff (c₁ c₂ : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then c₁ else if k = 2 then c₂ else 0

/-- Normalization constant `∫_0^{2π} exp(-β (a₁ r₁ cos y + a₂ r₂ cos(2y))) dy` for the
bichromatic interaction potential `W(x) = a₁ cos x + a₂ cos(2x)`. -/
noncomputable def bichromaticZ (β a₁ a₂ r₁ r₂ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(2 * π),
    Real.exp (-β * (a₁ * r₁ * Real.cos y + a₂ * r₂ * Real.cos (2 * y)))

/-- Even stationary density ansatz for the bichromatic interaction potential
`W(x) = a₁ cos x + a₂ cos(2x)`. -/
noncomputable def bichromaticDensity (β a₁ a₂ r₁ r₂ : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-β * (a₁ * r₁ * Real.cos x + a₂ * r₂ * Real.cos (2 * x))) /
    bichromaticZ β a₁ a₂ r₁ r₂

/-- Explicit two-mode self-consistency equations for `(r₁, r₂)` under the bichromatic potential
`W(x) = a₁ cos x + a₂ cos(2x)`. -/
def SatisfiesBichromaticSelfConsistency (β a₁ a₂ r₁ r₂ : ℝ) : Prop :=
  r₁ = (∫ x in (0 : ℝ)..(2 * π),
      Real.cos x * Real.exp (-β * (a₁ * r₁ * Real.cos x + a₂ * r₂ * Real.cos (2 * x)))) /
      bichromaticZ β a₁ a₂ r₁ r₂ ∧
    r₂ = (∫ x in (0 : ℝ)..(2 * π),
      Real.cos (2 * x) * Real.exp (-β * (a₁ * r₁ * Real.cos x + a₂ * r₂ * Real.cos (2 * x)))) /
      bichromaticZ β a₁ a₂ r₁ r₂

/-- Expanding `cosPoly (bichromaticCoeff a₁ a₂) 2` gives `a₁ cos x + a₂ cos(2x)`. -/
theorem cosPoly_bichromaticCoeff (a₁ a₂ x : ℝ) :
    cosPoly (bichromaticCoeff a₁ a₂) 2 x = a₁ * Real.cos x + a₂ * Real.cos (2 * x) := by
  rw [cosPoly_def]
  dsimp only
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp [bichromaticCoeff]

private lemma selfConsistencyExponent_bichromatic (β a₁ a₂ r₁ r₂ x : ℝ) :
    selfConsistencyExponent β 0 (bichromaticCoeff a₁ a₂) (bichromaticCoeff r₁ r₂) 0 2 x =
      -β * (a₁ * r₁ * Real.cos x + a₂ * r₂ * Real.cos (2 * x)) := by
  simp only [selfConsistencyExponent, max_eq_right (Nat.zero_le 2)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [bichromaticCoeff, Nat.not_le.mpr (by decide : 0 < 1),
    Nat.not_le.mpr (by decide : 0 < 2), ↓reduceIte, le_rfl, (by decide : 1 ≤ 2),
    (by decide : (2 : ℕ) ≠ 1), zero_add, Nat.cast_one, one_mul, Nat.cast_ofNat]
  ring

private lemma selfConsistencyDensity_bichromatic_truncate (β a₁ a₂ : ℝ) (r : ℕ → ℝ) :
    selfConsistencyDensity β 0 (bichromaticCoeff a₁ a₂) r 0 2 =
      selfConsistencyDensity β 0 (bichromaticCoeff a₁ a₂)
        (bichromaticCoeff (r 1) (r 2)) 0 2 := by
  have hexp : ∀ x,
      selfConsistencyExponent β 0 (bichromaticCoeff a₁ a₂) r 0 2 x =
      selfConsistencyExponent β 0 (bichromaticCoeff a₁ a₂)
        (bichromaticCoeff (r 1) (r 2)) 0 2 x := fun x ↦ by
    simp only [selfConsistencyExponent, max_eq_right (Nat.zero_le 2)]
    congr 1
  ext x
  simp only [selfConsistencyDensity, selfConsistencyZ, hexp]

/-- The general self-consistency density specializes to `bichromaticDensity` for `V = 0` and
`W(x) = a₁ cos x + a₂ cos(2x)`. -/
theorem selfConsistencyDensity_bichromatic (β a₁ a₂ r₁ r₂ : ℝ) :
    selfConsistencyDensity β 0 (bichromaticCoeff a₁ a₂) (bichromaticCoeff r₁ r₂) 0 2 =
      bichromaticDensity β a₁ a₂ r₁ r₂ := by
  ext x
  simp only [selfConsistencyDensity, selfConsistencyZ, bichromaticDensity, bichromaticZ,
    selfConsistencyExponent_bichromatic]

/-- The general self-consistency system specializes to `SatisfiesBichromaticSelfConsistency` for
`V = 0` and `W(x) = a₁ cos x + a₂ cos(2x)`. -/
theorem satisfiesSelfConsistency_bichromatic_iff (β a₁ a₂ r₁ r₂ : ℝ) :
    SatisfiesSelfConsistency β 0 (bichromaticCoeff a₁ a₂) (bichromaticCoeff r₁ r₂) 0 2 ↔
      SatisfiesBichromaticSelfConsistency β a₁ a₂ r₁ r₂ := by
  have hIcc : Finset.Icc 1 (max 0 2) = {1, 2} := by decide
  simp only [SatisfiesSelfConsistency, SatisfiesBichromaticSelfConsistency,
    selfConsistencyDensity_bichromatic, hIcc, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, bichromaticCoeff, ↓reduceIte, (by decide : (2 : ℕ) ≠ 1),
    Nat.cast_one, one_mul, Nat.cast_ofNat, bichromaticDensity]
  simp_rw [mul_div_assoc', intervalIntegral.integral_div]

/-- Classification of continuous even `2π`-periodic Kirkwood–Monroe stationary states for the
bichromatic interaction potential `W(x) = a₁ cos x + a₂ cos(2x)` with `V = 0`. -/
theorem isKirkwoodMonroe_bichromatic_even_iff (β a₁ a₂ : ℝ) (ρ : ℝ → ℝ) :
    (Continuous ρ ∧ Function.Periodic ρ (2 * π) ∧ Function.Even ρ ∧
        IsKirkwoodMonroe β 1 0 (fun x ↦ a₁ * Real.cos x + a₂ * Real.cos (2 * x)) ρ) ↔
      ∃ r₁ r₂ : ℝ, SatisfiesBichromaticSelfConsistency β a₁ a₂ r₁ r₂ ∧
        ρ = bichromaticDensity β a₁ a₂ r₁ r₂ := by
  have hW : (fun x ↦ a₁ * Real.cos x + a₂ * Real.cos (2 * x)) =
      cosPoly (bichromaticCoeff a₁ a₂) 2 :=
    funext fun x ↦ (cosPoly_bichromaticCoeff a₁ a₂ x).symm
  have hV : (0 : ℝ → ℝ) = cosPoly 0 0 := funext fun x ↦ by rw [cosPoly_def]; simp
  rw [hW, hV, isKirkwoodMonroe_even_iff_selfConsistency]
  constructor
  · rintro ⟨r, hSC, rfl⟩
    have htrunc := selfConsistencyDensity_bichromatic_truncate β a₁ a₂ r
    refine ⟨r 1, r 2, ?_, htrunc.trans (selfConsistencyDensity_bichromatic ..)⟩
    rw [← satisfiesSelfConsistency_bichromatic_iff]
    intro l hl
    rw [← htrunc]
    have hl12 : l = 1 ∨ l = 2 := by have := Finset.mem_Icc.mp hl; omega
    rcases hl12 with rfl | rfl <;> simpa [bichromaticCoeff] using hSC _ hl
  · rintro ⟨r₁, r₂, hSC, rfl⟩
    exact ⟨bichromaticCoeff r₁ r₂, (satisfiesSelfConsistency_bichromatic_iff ..).mpr hSC,
      (selfConsistencyDensity_bichromatic ..).symm⟩

/-- For the bichromatic interaction potential with `V = 0`, `r₁ = r₂ = 0` yields
`uniformDensity`. -/
theorem bichromaticDensity_zero (β a₁ a₂ : ℝ) :
    bichromaticDensity β a₁ a₂ 0 0 = uniformDensity := by
  have h0 : bichromaticCoeff (0 : ℝ) 0 = 0 := funext fun k ↦ by simp [bichromaticCoeff]
  rw [← selfConsistencyDensity_bichromatic, h0]
  exact selfConsistencyDensity_zero_of_no_confining β (bichromaticCoeff a₁ a₂) 0 2

/-- For the bichromatic interaction potential with `V = 0`, `(r₁, r₂) = (0, 0)` always solves the
self-consistency equations. -/
theorem satisfiesBichromaticSelfConsistency_zero (β a₁ a₂ : ℝ) :
    SatisfiesBichromaticSelfConsistency β a₁ a₂ 0 0 := by
  have h0 : bichromaticCoeff (0 : ℝ) 0 = 0 := funext fun k ↦ by simp [bichromaticCoeff]
  rw [← satisfiesSelfConsistency_bichromatic_iff, h0]
  exact satisfiesSelfConsistency_zero_of_no_confining β (bichromaticCoeff a₁ a₂) 0 2

/-! ### Erratum counterexample: missing minus sign in `Z` -/

private lemma exp_add_exp_neg_sub_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ (Real.exp t + Real.exp (-t)) - (Real.exp s + Real.exp (-s)) := by
  have hfac : (Real.exp t + Real.exp (-t)) - (Real.exp s + Real.exp (-s)) =
      (Real.exp t - Real.exp s) * (1 - Real.exp (-(t + s))) := by
    have h1 : Real.exp t * Real.exp (-(t + s)) = Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp s * Real.exp (-(t + s)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [mul_sub (Real.exp t) 1 (Real.exp (-(t + s))),
      mul_sub (Real.exp s) 1 (Real.exp (-(t + s))),
      sub_mul (Real.exp t) (Real.exp s) (1 - Real.exp (-(t + s)))]
  rw [hfac]
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hst))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

private lemma exp_add_exp_neg_abs (x : ℝ) :
    Real.exp |x| + Real.exp (-|x|) = Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, neg_neg, add_comm]

private lemma exp_pair_symm_factor (a b : ℝ) :
    (Real.exp (b + a) - Real.exp (-(b + a))) + (Real.exp (-b + a) - Real.exp (-(-b + a))) =
      (Real.exp a - Real.exp (-a)) * (Real.exp b + Real.exp (-b)) := by
  have h1 : Real.exp (b + a) = Real.exp a * Real.exp b := by rw [add_comm, Real.exp_add]
  have h2 : Real.exp (-(b + a)) = Real.exp (-a) * Real.exp (-b) := by
    rw [neg_add, add_comm, Real.exp_add]
  have h3 : Real.exp (-b + a) = Real.exp a * Real.exp (-b) := by rw [add_comm, Real.exp_add]
  have h4 : Real.exp (-(-b + a)) = Real.exp (-a) * Real.exp b := by
    rw [show -(-b + a) = -a + b by ring, Real.exp_add]
  rw [h1, h2, h3, h4]
  ring

/-- For any `u ≠ 0` and `w > 0`, the integral of `exp(u cos y + w cos(2y))` over `[0, 2π]`
strictly exceeds the integral of `exp(-(u cos y + w cos(2y)))`. -/
theorem integral_exp_bichromatic_gt_neg {u w : ℝ} (hu : u ≠ 0) (hw : 0 < w) :
    ∫ y in (0 : ℝ)..(2 * π), Real.exp (-(u * Real.cos y + w * Real.cos (2 * y))) <
      ∫ y in (0 : ℝ)..(2 * π), Real.exp (u * Real.cos y + w * Real.cos (2 * y)) := by
  let g : ℝ → ℝ := fun y ↦ u * Real.cos y + w * Real.cos (2 * y)
  let h : ℝ → ℝ := fun y ↦ Real.exp (g y) - Real.exp (-g y)
  have hg_per : Function.Periodic g (2 * π) := fun y ↦ by
    simp only [g, Real.cos_add_two_pi]
    rw [show 2 * (y + 2 * π) = 2 * y + (2 : ℕ) * (2 * π) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  have hh_per : Function.Periodic h (2 * π) := fun y ↦ by simp only [h, hg_per y]
  have hg_cont : Continuous g := by fun_prop
  have hh_cont : Continuous h :=
    (Real.continuous_exp.comp hg_cont).sub (Real.continuous_exp.comp hg_cont.neg)
  let H : ℝ → ℝ := fun y ↦ h y + h (y + π) + h (y + π / 2) + h (y + 3 * π / 2)
  have hH_formula : ∀ y, H y =
      (Real.exp (w * Real.cos (2 * y)) - Real.exp (-(w * Real.cos (2 * y)))) *
        ((Real.exp (u * Real.cos y) + Real.exp (-(u * Real.cos y))) -
          (Real.exp (u * Real.sin y) + Real.exp (-(u * Real.sin y)))) := by
    intro y
    have hc1 : g (y + π) = -(u * Real.cos y) + w * Real.cos (2 * y) := by
      simp only [g, Real.cos_add_pi,
        show 2 * (y + π) = 2 * y + 2 * π by ring, Real.cos_add_two_pi]
      ring
    have hc2 : g (y + π / 2) = -(u * Real.sin y) + -(w * Real.cos (2 * y)) := by
      simp only [g, Real.cos_add_pi_div_two,
        show 2 * (y + π / 2) = 2 * y + π by ring, Real.cos_add_pi]
      ring
    have hc3 : g (y + 3 * π / 2) = u * Real.sin y + -(w * Real.cos (2 * y)) := by
      simp only [g, show y + 3 * π / 2 = (y + π / 2) + π by ring,
        show 2 * ((y + π / 2) + π) = (2 * y + π) + 2 * π by ring,
        Real.cos_add_pi, Real.cos_add_pi_div_two, Real.cos_add_two_pi, neg_neg]
      ring
    have hp1 := exp_pair_symm_factor (w * Real.cos (2 * y)) (u * Real.cos y)
    have hp2 := exp_pair_symm_factor (-(w * Real.cos (2 * y))) (u * Real.sin y)
    rw [neg_neg] at hp2
    simp only [H, h, hc1, hc2, hc3]
    change (Real.exp (u * Real.cos y + w * Real.cos (2 * y)) -
        Real.exp (-(u * Real.cos y + w * Real.cos (2 * y)))) +
        (Real.exp (-(u * Real.cos y) + w * Real.cos (2 * y)) -
          Real.exp (-(-(u * Real.cos y) + w * Real.cos (2 * y)))) +
        (Real.exp (-(u * Real.sin y) + -(w * Real.cos (2 * y))) -
          Real.exp (-(-(u * Real.sin y) + -(w * Real.cos (2 * y))))) +
        (Real.exp (u * Real.sin y + -(w * Real.cos (2 * y))) -
          Real.exp (-(u * Real.sin y + -(w * Real.cos (2 * y))))) = _
    linear_combination hp1 + hp2
  have hH_nonneg : ∀ y, 0 ≤ H y := by
    intro y
    rw [hH_formula y, ← exp_add_exp_neg_abs (u * Real.cos y),
      ← exp_add_exp_neg_abs (u * Real.sin y)]
    have hcos2 : Real.cos (2 * y) = Real.cos y ^ 2 - Real.sin y ^ 2 := Real.cos_two_mul' y
    rcases le_total (Real.sin y ^ 2) (Real.cos y ^ 2) with hle | hle
    · have h1 : 0 ≤ Real.exp (w * Real.cos (2 * y)) - Real.exp (-(w * Real.cos (2 * y))) := by
        rw [sub_nonneg, Real.exp_le_exp, hcos2]; nlinarith
      have habs : |u * Real.sin y| ≤ |u * Real.cos y| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mp hle) (abs_nonneg u)
      exact mul_nonneg h1 (exp_add_exp_neg_sub_nonneg (abs_nonneg _) habs)
    · have h1 : Real.exp (w * Real.cos (2 * y)) - Real.exp (-(w * Real.cos (2 * y))) ≤ 0 := by
        rw [sub_nonpos, Real.exp_le_exp, hcos2]; nlinarith
      have habs : |u * Real.cos y| ≤ |u * Real.sin y| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mp hle) (abs_nonneg u)
      have h2 : (Real.exp |u * Real.cos y| + Real.exp (-|u * Real.cos y|)) -
          (Real.exp |u * Real.sin y| + Real.exp (-|u * Real.sin y|)) ≤ 0 := by
        linarith [exp_add_exp_neg_sub_nonneg (abs_nonneg (u * Real.cos y)) habs]
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hH_pos0 : 0 < H 0 := by
    rw [hH_formula 0]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, neg_zero, Real.exp_zero]
    rw [← exp_add_exp_neg_abs u]
    have h1 : 0 < Real.exp w - Real.exp (-w) := by rw [sub_pos, Real.exp_lt_exp]; linarith
    have habs : 0 < |u| := abs_pos.mpr hu
    have h2 : 0 < (Real.exp |u| + Real.exp (-|u|)) - (1 + 1) := by
      have hfac : (Real.exp |u| + Real.exp (-|u|)) - (1 + 1) =
          (Real.exp |u| - 1) * (1 - Real.exp (-|u|)) := by
        have hmul : Real.exp |u| * Real.exp (-|u|) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith [mul_sub (Real.exp |u|) 1 (Real.exp (-|u|)),
          sub_mul (Real.exp |u|) 1 (1 - Real.exp (-|u|))]
      rw [hfac]
      exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr habs))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    exact mul_pos h1 h2
  have hH_cont : Continuous H :=
    ((hh_cont.add (hh_cont.comp (continuous_id.add continuous_const))).add
      (hh_cont.comp (continuous_id.add continuous_const))).add
      (hh_cont.comp (continuous_id.add continuous_const))
  have hH_int_pos : 0 < ∫ y in (0 : ℝ)..(2 * π), H y :=
    intervalIntegral.integral_pos (by positivity) hH_cont.continuousOn
      (fun y _ ↦ hH_nonneg y) ⟨0, ⟨le_rfl, by positivity⟩, hH_pos0⟩
  have hI : ∀ c : ℝ, IntervalIntegrable (fun y ↦ h (y + c)) volume 0 (2 * π) := fun c ↦
    (hh_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hH_eq : ∫ y in (0 : ℝ)..(2 * π), H y = 4 * ∫ y in (0 : ℝ)..(2 * π), h y := by
    simp only [H]
    rw [intervalIntegral.integral_add
        ((hh_cont.intervalIntegrable _ _ |>.add (hI π)).add (hI (π / 2))) (hI (3 * π / 2)),
      intervalIntegral.integral_add
        (hh_cont.intervalIntegrable _ _ |>.add (hI π)) (hI (π / 2)),
      intervalIntegral.integral_add (hh_cont.intervalIntegrable _ _) (hI π),
      integral_shift_periodic_two_pi hh_per π,
      integral_shift_periodic_two_pi hh_per (π / 2),
      integral_shift_periodic_two_pi hh_per (3 * π / 2)]
    ring
  have hsub : ∫ y in (0 : ℝ)..(2 * π), h y =
      (∫ y in (0 : ℝ)..(2 * π), Real.exp (g y)) -
        ∫ y in (0 : ℝ)..(2 * π), Real.exp (-g y) :=
    intervalIntegral.integral_sub
      ((Real.continuous_exp.comp hg_cont).intervalIntegrable _ _)
      ((Real.continuous_exp.comp hg_cont.neg).intervalIntegrable _ _)
  linarith

/-- Specialization to `u = w = 1`:
`∫_0^{2π} exp(cos y + cos(2y)) dy ≠ ∫_0^{2π} exp(-(cos y + cos(2y))) dy`. -/
theorem integral_exp_cos_add_cos_two_ne_neg :
    ∫ y in (0 : ℝ)..(2 * π), Real.exp (Real.cos y + Real.cos (2 * y)) ≠
      ∫ y in (0 : ℝ)..(2 * π), Real.exp (-(Real.cos y + Real.cos (2 * y))) := by
  have h := integral_exp_bichromatic_gt_neg (u := 1) (w := 1) one_ne_zero zero_lt_one
  simp only [one_mul] at h
  exact h.ne'

/-- Erratum counterexample for the missing minus sign in the normalization constant `Z`:
1. With `β = 1`, `v = 0`, `a₁ = a₂ = -1`, `r₁ = r₂ = 1` (`n' = 0, n = 2`), replacing
   `selfConsistencyZ` by `Z' = ∫ exp(+β ∑ (v_k + r_k a_k) cos(k y)) dy` changes the constant
   and yields a function whose integral over `[0, 2π]` is not `1`.
2. Even on a genuine stationary state of the McKean–Vlasov PDE (`β = 1`,
   `V(x) = -cos x - cos(2x)`, `W = 0`, `n' = 2, n = 0`), `IsKirkwoodMonroe`, `IsStationaryPDE`,
   and `SatisfiesSelfConsistency` all hold, yet the unsigned normalization constant `Z'` differs
   from `selfConsistencyZ` and fails to normalize the density to integral `1`. -/
theorem erratum_selfConsistencyZ_sign_counterexample :
    let v0 : ℕ → ℝ := 0
    let a1 : ℕ → ℝ := bichromaticCoeff (-1) (-1)
    let r1 : ℕ → ℝ := bichromaticCoeff 1 1
    let Zwrong1 : ℝ :=
      ∫ y in (0 : ℝ)..(2 * π), Real.exp (-selfConsistencyExponent 1 v0 a1 r1 0 2 y)
    let ρ2 : ℝ → ℝ := selfConsistencyDensity 1 a1 0 0 2 0
    let Zwrong2 : ℝ :=
      ∫ y in (0 : ℝ)..(2 * π), Real.exp (-selfConsistencyExponent 1 a1 0 (cosineMoment ρ2) 2 0 y)
    (Zwrong1 ≠ selfConsistencyZ 1 v0 a1 r1 0 2 ∧
      ∫ x in (0 : ℝ)..(2 * π),
        Real.exp (selfConsistencyExponent 1 v0 a1 r1 0 2 x) / Zwrong1 ≠ 1) ∧
    (IsKirkwoodMonroe 1 1 (cosPoly a1 2) (cosPoly 0 0) ρ2 ∧
      IsStationaryPDE 1 1 (cosPoly a1 2) (cosPoly 0 0) ρ2 ∧
      SatisfiesSelfConsistency 1 a1 0 (cosineMoment ρ2) 2 0 ∧
      Zwrong2 ≠ selfConsistencyZ 1 a1 0 (cosineMoment ρ2) 2 0 ∧
      ∫ x in (0 : ℝ)..(2 * π),
        Real.exp (selfConsistencyExponent 1 a1 0 (cosineMoment ρ2) 2 0 x) / Zwrong2 ≠ 1) := by
  dsimp only
  set a1 : ℕ → ℝ := bichromaticCoeff (-1) (-1)
  set r1 : ℕ → ℝ := bichromaticCoeff 1 1
  set ρ2 : ℝ → ℝ := selfConsistencyDensity 1 a1 0 0 2 0
  have hZneg_pos : 0 < ∫ y in (0 : ℝ)..(2 * π), Real.exp (-(Real.cos y + Real.cos (2 * y))) :=
    intervalIntegral.integral_pos (by positivity)
      (Real.continuous_exp.comp (by fun_prop)).continuousOn
      (fun y _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩
  have hexp1 : ∀ y, selfConsistencyExponent 1 0 a1 r1 0 2 y = Real.cos y + Real.cos (2 * y) :=
    fun y ↦ by rw [selfConsistencyExponent_bichromatic]; ring
  have hexp2 : ∀ (r : ℕ → ℝ) (y : ℝ),
      selfConsistencyExponent 1 a1 0 r 2 0 y = Real.cos y + Real.cos (2 * y) := by
    intro r y
    simp only [selfConsistencyExponent, max_eq_left (Nat.zero_le 2)]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [a1, bichromaticCoeff, ↓reduceIte, le_rfl, (by decide : 1 ≤ 2),
      (by decide : (2 : ℕ) ≠ 1), Nat.not_le.mpr (by decide : 0 < 1),
      Nat.not_le.mpr (by decide : 0 < 2), mul_zero, add_zero, Nat.cast_one, one_mul,
      Nat.cast_ofNat]
    ring
  have hρ2_eq : selfConsistencyDensity 1 a1 0 (cosineMoment ρ2) 2 0 = ρ2 := by
    ext x; simp only [ρ2, selfConsistencyDensity, selfConsistencyZ, hexp2]
  have hSC2 : SatisfiesSelfConsistency 1 a1 0 (cosineMoment ρ2) 2 0 := fun l _ ↦ by
    rw [hρ2_eq]; rfl
  have hKM2 : IsKirkwoodMonroe 1 1 (cosPoly a1 2) (cosPoly 0 0) ρ2 := by
    rw [← hρ2_eq]; exact isKirkwoodMonroe_of_satisfiesSelfConsistency hSC2
  have hPDE2 : IsStationaryPDE 1 1 (cosPoly a1 2) (cosPoly 0 0) ρ2 :=
    isStationaryPDE_of_isKirkwoodMonroe one_ne_zero
      ((contDiff_cosPoly a1 2).of_le (by simp))
      ((contDiff_cosPoly 0 0).of_le (by simp))
      (contDiff_selfConsistencyDensity 1 a1 0 0 2 0).continuous hKM2
  have hdiv_ne :
      (∫ x in (0 : ℝ)..(2 * π), Real.exp (Real.cos x + Real.cos (2 * x))) /
        (∫ y in (0 : ℝ)..(2 * π), Real.exp (-(Real.cos y + Real.cos (2 * y)))) ≠ 1 := fun hdiv ↦
    integral_exp_cos_add_cos_two_ne_neg ((div_eq_one_iff_eq hZneg_pos.ne').mp hdiv)
  refine ⟨⟨?_, ?_⟩, hKM2, hPDE2, hSC2, ?_, ?_⟩
  · simp_rw [selfConsistencyZ, hexp1]; exact integral_exp_cos_add_cos_two_ne_neg.symm
  · simp_rw [hexp1, intervalIntegral.integral_div]; exact hdiv_ne
  · simp_rw [selfConsistencyZ, hexp2]; exact integral_exp_cos_add_cos_two_ne_neg.symm
  · simp_rw [hexp2, intervalIntegral.integral_div]; exact hdiv_ne

/-! ### Inverse confining potential: counterexample and repaired existence theorem -/

/-- Smooth, non-negative, `2π`-periodic probability density `ρ̂(x) = (1 + cos x) / (2π)` that
vanishes quadratically at `x = π`. -/
noncomputable def vanishingCosDensity (x : ℝ) : ℝ :=
  (1 + Real.cos x) / (2 * π)

lemma vanishingCosDensity_def :
    vanishingCosDensity = fun x ↦ (1 + Real.cos x) / (2 * π) := rfl

/-- `vanishingCosDensity` is smooth (`C^∞`). -/
theorem contDiff_vanishingCosDensity : ContDiff ℝ (⊤ : ℕ∞) vanishingCosDensity := by
  rw [vanishingCosDensity_def]
  exact (contDiff_const.add Real.contDiff_cos).div_const _

/-- `vanishingCosDensity` is non-negative everywhere. -/
theorem vanishingCosDensity_nonneg (x : ℝ) : 0 ≤ vanishingCosDensity x :=
  div_nonneg (by linarith [Real.neg_one_le_cos x]) (by positivity)

/-- `vanishingCosDensity` is `2π`-periodic. -/
theorem vanishingCosDensity_periodic : Function.Periodic vanishingCosDensity (2 * π) := fun x ↦ by
  simp only [vanishingCosDensity, Real.cos_add_two_pi]

/-- `vanishingCosDensity` integrates to `1` over `[0, 2π]`. -/
theorem integral_vanishingCosDensity :
    ∫ x in (0 : ℝ)..(2 * π), vanishingCosDensity x = 1 := by
  simp only [vanishingCosDensity, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (Real.continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    show ∫ x in (0 : ℝ)..(2 * π), Real.cos x = 0 by simp,
    add_zero]
  exact div_self (by positivity)

private lemma deriv_vanishingCosDensity (x : ℝ) :
    deriv vanishingCosDensity x = -Real.sin x / (2 * π) := by
  have h : HasDerivAt vanishingCosDensity ((0 + -Real.sin x) / (2 * π)) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_cos x)).div_const (2 * π)
  simpa only [zero_add] using h.deriv

private lemma iteratedDeriv_two_vanishingCosDensity_pi :
    iteratedDeriv 2 vanishingCosDensity π = (2 * π)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_vanishingCosDensity]
  have h : HasDerivAt (fun t ↦ -Real.sin t / (2 * π)) (-Real.cos π / (2 * π)) π :=
    (Real.hasDerivAt_sin π).neg.div_const (2 * π)
  rw [h.deriv, Real.cos_pi, neg_neg, one_div]

private lemma deriv_mul_vanishingCosDensity_pi {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f π) :
    deriv (fun t ↦ f t * vanishingCosDensity t) π = 0 := by
  have hρ : HasDerivAt vanishingCosDensity 0 π := by
    have h := (contDiff_vanishingCosDensity.differentiable (by simp) π).hasDerivAt
    rwa [deriv_vanishingCosDensity π, Real.sin_pi, neg_zero, zero_div] at h
  have hmul := hf.hasDerivAt.fun_mul hρ
  have hval : vanishingCosDensity π = 0 := by simp [vanishingCosDensity, Real.cos_pi]
  rw [hmul.deriv, hval, mul_zero, mul_zero, add_zero]

private lemma contDiff_one_deriv_of_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h2 : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) f := by convert hf using 1; norm_num
  exact (contDiff_succ_iff_deriv.mp h2).2.2

/-- For any `β ≠ 0`, `κ : ℝ`, `C²` interaction kernel `W`, and any `V` whose derivative is
differentiable at `π`, `vanishingCosDensity` is not a stationary solution of the McKean–Vlasov
PDE. -/
theorem not_isStationaryPDE_vanishingCosDensity {β κ : ℝ} (hβ : β ≠ 0) {V W : ℝ → ℝ}
    (hV : DifferentiableAt ℝ (deriv V) π) (hW : ContDiff ℝ 2 W) :
    ¬ IsStationaryPDE β κ V W vanishingCosDensity := by
  intro hPDE
  have hπ := hPDE π
  change β⁻¹ * iteratedDeriv 2 vanishingCosDensity π +
      deriv (fun t ↦ deriv V t * vanishingCosDensity t) π +
      κ * deriv (fun t ↦ periodicConv (deriv W) vanishingCosDensity t *
        vanishingCosDensity t) π = 0 at hπ
  have hconv_diff : DifferentiableAt ℝ (periodicConv (deriv W) vanishingCosDensity) π :=
    (contDiff_one_periodicConv (contDiff_one_deriv_of_two' hW)
      contDiff_vanishingCosDensity.continuous).differentiable one_ne_zero π
  rw [iteratedDeriv_two_vanishingCosDensity_pi, deriv_mul_vanishingCosDensity_pi hV,
    deriv_mul_vanishingCosDensity_pi hconv_diff, add_zero, mul_zero, add_zero] at hπ
  exact mul_ne_zero (inv_ne_zero hβ) (inv_ne_zero (by positivity)) hπ

/-- For any `β, κ : ℝ` and any continuous `V, W`, `vanishingCosDensity` is not a Kirkwood–Monroe
fixed point. -/
theorem not_isKirkwoodMonroe_vanishingCosDensity (β κ : ℝ) {V W : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) :
    ¬ IsKirkwoodMonroe β κ V W vanishingCosDensity := by
  intro hKM
  have hπ := hKM π
  rw [show vanishingCosDensity π = 0 by simp [vanishingCosDensity, Real.cos_pi]] at hπ
  have hpos : 0 < kirkwoodMonroeMap β κ V W vanishingCosDensity π :=
    div_pos (Real.exp_pos _)
      (kirkwoodMonroeZ_pos β κ hV hW contDiff_vanishingCosDensity.continuous)
  linarith

/-- Erratum counterexample to the inverse confining potential lemma under non-negativity alone:
`vanishingCosDensity` is smooth, non-negative, `2π`-periodic, and integrates to `1`, yet for any
`β > 0`, `κ : ℝ`, and `C²` interaction kernel `W`, no `C²` confining potential `V` makes it a
stationary PDE solution and no continuous `V` makes it a Kirkwood–Monroe fixed point. -/
theorem lemma_inverse_potential_counterexample {β κ : ℝ} (hβ : 0 < β) {W : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) :
    ContDiff ℝ (⊤ : ℕ∞) vanishingCosDensity ∧
      (∀ x, 0 ≤ vanishingCosDensity x) ∧
      Function.Periodic vanishingCosDensity (2 * π) ∧
      (∫ x in (0 : ℝ)..(2 * π), vanishingCosDensity x = 1) ∧
      (∀ V : ℝ → ℝ, ContDiff ℝ 2 V → ¬ IsStationaryPDE β κ V W vanishingCosDensity) ∧
      (∀ V : ℝ → ℝ, Continuous V → ¬ IsKirkwoodMonroe β κ V W vanishingCosDensity) :=
  ⟨contDiff_vanishingCosDensity, vanishingCosDensity_nonneg,
    vanishingCosDensity_periodic, integral_vanishingCosDensity,
    fun _ hV ↦ not_isStationaryPDE_vanishingCosDensity hβ.ne'
      ((contDiff_one_deriv_of_two' hV).differentiable one_ne_zero π) hW,
    fun _ hV ↦ not_isKirkwoodMonroe_vanishingCosDensity β κ hV hW.continuous⟩

/-- Explicit confining potential `V(x) = -β⁻¹ log(ρ(x)) - κ (W ⋆ ρ)(x) + c` realizing a strictly
positive smooth target density `ρ` as an equilibrium of the McKean–Vlasov equation. -/
noncomputable def inverseConfiningPotential (β κ : ℝ) (W ρ : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  -β⁻¹ * Real.log (ρ x) - κ * periodicConv W ρ x + c

lemma inverseConfiningPotential_def (β κ : ℝ) (W ρ : ℝ → ℝ) (c : ℝ) :
    inverseConfiningPotential β κ W ρ c =
      fun x ↦ -β⁻¹ * Real.log (ρ x) - κ * periodicConv W ρ x + c := rfl

/-- `inverseConfiningPotential β κ W ρ c` is `C²` whenever `W` and `ρ` are `C²` and `ρ > 0`. -/
theorem contDiff_two_inverseConfiningPotential (β κ c : ℝ) {W ρ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hρ : ContDiff ℝ 2 ρ) (hρ_pos : ∀ x, 0 < ρ x) :
    ContDiff ℝ 2 (inverseConfiningPotential β κ W ρ c) := by
  rw [inverseConfiningPotential_def]
  exact ((contDiff_const.mul (hρ.log fun x ↦ (hρ_pos x).ne')).sub
    (contDiff_const.mul (contDiff_two_periodicConv hW hρ.continuous))).add contDiff_const

/-- `inverseConfiningPotential β κ W ρ c` is `2π`-periodic when `W` and `ρ` are `2π`-periodic. -/
theorem inverseConfiningPotential_periodic (β κ c : ℝ) {W ρ : ℝ → ℝ}
    (hW_per : Function.Periodic W (2 * π)) (hρ_per : Function.Periodic ρ (2 * π)) :
    Function.Periodic (inverseConfiningPotential β κ W ρ c) (2 * π) := fun x ↦ by
  simp only [inverseConfiningPotential, hρ_per x, periodicConv_periodic hW_per x]

/-- For `β ≠ 0`, `C²` interaction kernel `W`, and strictly positive `C²` target `ρ`,
`V = inverseConfiningPotential β κ W ρ c` makes `ρ` satisfy the stationary McKean–Vlasov PDE
for every additive constant `c`. -/
theorem isStationaryPDE_inverseConfiningPotential {β κ : ℝ} (hβ : β ≠ 0) (c : ℝ) {W ρ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hρ : ContDiff ℝ 2 ρ) (hρ_pos : ∀ x, 0 < ρ x) :
    IsStationaryPDE β κ (inverseConfiningPotential β κ W ρ c) W ρ := by
  set V := inverseConfiningPotential β κ W ρ c
  have hV : ContDiff ℝ 2 V := contDiff_two_inverseConfiningPotential β κ c hW hρ hρ_pos
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hdV : ∀ t, deriv V t = -β⁻¹ * (deriv ρ t / ρ t) - κ * periodicConv (deriv W) ρ t := by
    intro t
    have hlog : HasDerivAt (fun s ↦ Real.log (ρ s)) (deriv ρ t / ρ t) t :=
      (hρ.differentiable (by norm_num) t).hasDerivAt.log (hρ_pos t).ne'
    have hconv : HasDerivAt (periodicConv W ρ) (periodicConv (deriv W) ρ t) t :=
      hasDerivAt_periodicConv hW1 hρ.continuous t
    have htot := ((hlog.const_mul (-β⁻¹)).fun_sub (hconv.const_mul κ)).fun_add
      (hasDerivAt_const t c)
    change deriv (fun s ↦ -β⁻¹ * Real.log (ρ s) - κ * periodicConv W ρ s + c) t = _
    simpa only [add_zero] using htot.deriv
  have hflux_zero : (fun t ↦ β⁻¹ * deriv ρ t + deriv V t * ρ t +
      κ * (periodicConv (deriv W) ρ t * ρ t)) = fun _ ↦ 0 := by
    ext t
    rw [hdV t]
    have hρt : ρ t ≠ 0 := (hρ_pos t).ne'
    field_simp [hβ, hρt]
    ring
  have hdρ_diff : Differentiable ℝ (deriv ρ) :=
    (contDiff_one_deriv_of_two' hρ).differentiable one_ne_zero
  have hV'_diff : Differentiable ℝ (fun t ↦ deriv V t * ρ t) :=
    ((contDiff_one_deriv_of_two' hV).differentiable one_ne_zero).mul
      (hρ.differentiable (by norm_num))
  have hW'_diff : Differentiable ℝ (fun t ↦ periodicConv (deriv W) ρ t * ρ t) :=
    ((contDiff_one_periodicConv (contDiff_one_deriv_of_two' hW) hρ.continuous).differentiable
      one_ne_zero).mul (hρ.differentiable (by norm_num))
  intro x
  have hsum : HasDerivAt
      (fun t ↦ β⁻¹ * deriv ρ t + deriv V t * ρ t + κ * (periodicConv (deriv W) ρ t * ρ t))
      (mckeanVlasovOp β κ V W ρ x) x := by
    change HasDerivAt _ (β⁻¹ * iteratedDeriv 2 ρ x +
      deriv (fun t ↦ deriv V t * ρ t) x +
      κ * deriv (fun t ↦ periodicConv (deriv W) ρ t * ρ t) x) x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hdρ_diff x).hasDerivAt.const_mul β⁻¹).add (hV'_diff x).hasDerivAt).add
      ((hW'_diff x).hasDerivAt.const_mul κ)
  rw [hflux_zero] at hsum
  exact (hasDerivAt_const x (0 : ℝ)).unique hsum |>.symm

/-- If moreover `∫_0^{2π} ρ(x) dx = 1`, then `V = inverseConfiningPotential β κ W ρ c` makes `ρ`
a Kirkwood–Monroe fixed point for every additive constant `c`. -/
theorem isKirkwoodMonroe_inverseConfiningPotential {β κ : ℝ} (hβ : β ≠ 0) (c : ℝ) {W ρ : ℝ → ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1) :
    IsKirkwoodMonroe β κ (inverseConfiningPotential β κ W ρ c) W ρ := by
  have hexp : ∀ y,
      Real.exp (-β * (inverseConfiningPotential β κ W ρ c y + κ * periodicConv W ρ y)) =
        ρ y * Real.exp (-β * c) := fun y ↦ by
    have harg : -β * (inverseConfiningPotential β κ W ρ c y + κ * periodicConv W ρ y) =
        Real.log (ρ y) + (-β * c) := by
      simp only [inverseConfiningPotential]; field_simp [hβ]; ring
    rw [harg, Real.exp_add, Real.exp_log (hρ_pos y)]
  have hZ : kirkwoodMonroeZ β κ (inverseConfiningPotential β κ W ρ c) W ρ =
      Real.exp (-β * c) := by
    change ∫ y in (0 : ℝ)..(2 * π),
        Real.exp (-β * (inverseConfiningPotential β κ W ρ c y + κ * periodicConv W ρ y)) = _
    simp_rw [hexp, intervalIntegral.integral_mul_const, hρ_int, one_mul]
  intro x
  change ρ x =
    Real.exp (-β * (inverseConfiningPotential β κ W ρ c x + κ * periodicConv W ρ x)) /
      kirkwoodMonroeZ β κ (inverseConfiningPotential β κ W ρ c) W ρ
  rw [hexp x, hZ, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- Explicit repaired inverse confining potential theorem: for `β ≠ 0`, `C²` `2π`-periodic `W`,
strictly positive `C²` `2π`-periodic `ρ`, and any `c : ℝ`,
`V = inverseConfiningPotential β κ W ρ c` is `C²` and `2π`-periodic, solves
`IsStationaryPDE β κ V W ρ`, and solves `IsKirkwoodMonroe β κ V W ρ` when `∫_0^{2π} ρ = 1`. -/
theorem inverseConfiningPotential_spec {β κ : ℝ} (hβ : β ≠ 0) (c : ℝ) {W ρ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hW_per : Function.Periodic W (2 * π))
    (hρ : ContDiff ℝ 2 ρ) (hρ_per : Function.Periodic ρ (2 * π)) (hρ_pos : ∀ x, 0 < ρ x) :
    ContDiff ℝ 2 (inverseConfiningPotential β κ W ρ c) ∧
      Function.Periodic (inverseConfiningPotential β κ W ρ c) (2 * π) ∧
      IsStationaryPDE β κ (inverseConfiningPotential β κ W ρ c) W ρ ∧
      ((∫ x in (0 : ℝ)..(2 * π), ρ x = 1) →
        IsKirkwoodMonroe β κ (inverseConfiningPotential β κ W ρ c) W ρ) :=
  ⟨contDiff_two_inverseConfiningPotential β κ c hW hρ hρ_pos,
    inverseConfiningPotential_periodic β κ c hW_per hρ_per,
    isStationaryPDE_inverseConfiningPotential hβ c hW hρ hρ_pos,
    isKirkwoodMonroe_inverseConfiningPotential hβ c hρ_pos⟩

/-- Repaired inverse confining potential lemma: for `β ≠ 0`, any `C²` `2π`-periodic interaction
kernel `W`, and any strictly positive `C²` `2π`-periodic target density `ρ`, there exists a `C²`
`2π`-periodic confining potential `V` realizing `ρ` as an equilibrium of the McKean–Vlasov PDE
(and a Kirkwood–Monroe fixed point when `∫_0^{2π} ρ = 1`). -/
theorem exists_confiningPotential_of_pos {β κ : ℝ} (hβ : β ≠ 0) {W ρ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hW_per : Function.Periodic W (2 * π))
    (hρ : ContDiff ℝ 2 ρ) (hρ_per : Function.Periodic ρ (2 * π)) (hρ_pos : ∀ x, 0 < ρ x) :
    ∃ V : ℝ → ℝ, ContDiff ℝ 2 V ∧ Function.Periodic V (2 * π) ∧
      IsStationaryPDE β κ V W ρ ∧
      ((∫ x in (0 : ℝ)..(2 * π), ρ x = 1) → IsKirkwoodMonroe β κ V W ρ) :=
  ⟨inverseConfiningPotential β κ W ρ 0,
    inverseConfiningPotential_spec hβ 0 hW hW_per hρ hρ_per hρ_pos⟩

/-- Fourier-mode count bound for the inverse confining potential: if `W = cosPoly a n` and
`log ρ(x) = c₀ + cosPoly b M x` for a strictly positive density `ρ`, then with `c = β⁻¹ c₀` the
confining potential `inverseConfiningPotential β κ W ρ c` is an even cosine polynomial of degree
at most `max n M` with explicit coefficients. -/
theorem inverseConfiningPotential_cosPoly_modes {β κ c₀ : ℝ} {a b : ℕ → ℝ} {n M : ℕ}
    {ρ : ℝ → ℝ} (hρ_pos : ∀ x, 0 < ρ x)
    (hlog : ∀ x, Real.log (ρ x) = c₀ + cosPoly b M x) :
    inverseConfiningPotential β κ (cosPoly a n) ρ (β⁻¹ * c₀) =
      cosPoly
        (fun k ↦ -β⁻¹ * (if k ≤ M then b k else 0) -
          κ * (if k ≤ n then a k * cosineMoment ρ k else 0))
        (max n M) := by
  have hρ_eq : ρ = fun x ↦ Real.exp (c₀ + cosPoly b M x) :=
    funext fun x ↦ by rw [← hlog x, Real.exp_log (hρ_pos x)]
  have hρ_cont : Continuous ρ := by
    rw [hρ_eq]
    exact Real.continuous_exp.comp (continuous_const.add (contDiff_cosPoly b M).continuous)
  have hρ_per : Function.Periodic ρ (2 * π) := fun x ↦ by
    rw [hρ_eq]; dsimp only; rw [cosPoly_periodic b M x]
  have hρ_even : Function.Even ρ := fun x ↦ by
    rw [hρ_eq]; dsimp only
    have hcos_even : cosPoly b M (-x) = cosPoly b M x := by
      simp only [cosPoly_def]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.cos_neg]
    rw [hcos_even]
  ext x
  simp only [inverseConfiningPotential, hlog x]
  rw [periodicConv_cosPoly (hρ_cont.intervalIntegrable _ _) x]
  have hB : cosPoly b M x =
      ∑ k ∈ Finset.Icc 1 (max n M), (if k ≤ M then b k else 0) * Real.cos ((k : ℝ) * x) := by
    rw [cosPoly_def]; dsimp only
    rw [sum_Icc_pad_right _ (le_max_right n M)]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hA :
      ∑ k ∈ Finset.Icc 1 n,
        a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
          sineMoment ρ k * Real.sin ((k : ℝ) * x)) =
      ∑ k ∈ Finset.Icc 1 (max n M),
        (if k ≤ n then a k * cosineMoment ρ k else 0) * Real.cos ((k : ℝ) * x) := by
    have h0 :
        ∑ k ∈ Finset.Icc 1 n,
          a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
            sineMoment ρ k * Real.sin ((k : ℝ) * x)) =
        ∑ k ∈ Finset.Icc 1 n, (a k * cosineMoment ρ k) * Real.cos ((k : ℝ) * x) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [sineMoment_eq_zero_of_even hρ_per hρ_even k]; ring
    rw [h0, sum_Icc_pad_right _ (le_max_left n M)]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hB, hA, cosPoly_def]
  dsimp only
  have hcancel :
      -β⁻¹ * (c₀ + ∑ k ∈ Finset.Icc 1 (max n M),
          (if k ≤ M then b k else 0) * Real.cos ((k : ℝ) * x)) -
        κ * ∑ k ∈ Finset.Icc 1 (max n M),
          (if k ≤ n then a k * cosineMoment ρ k else 0) * Real.cos ((k : ℝ) * x) +
        β⁻¹ * c₀ =
      (-β⁻¹) * (∑ k ∈ Finset.Icc 1 (max n M),
          (if k ≤ M then b k else 0) * Real.cos ((k : ℝ) * x)) -
        κ * (∑ k ∈ Finset.Icc 1 (max n M),
          (if k ≤ n then a k * cosineMoment ρ k else 0) * Real.cos ((k : ℝ) * x)) := by ring
  rw [hcancel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Realizing a strictly positive density with `M`-mode cosine-polynomial log-density under an
`n`-mode interaction potential `cosPoly a n` requires a confining potential with at most
`max n M` cosine modes. -/
theorem exists_cosPoly_confiningPotential_of_log_cosPoly {β κ c₀ : ℝ} (hβ : β ≠ 0)
    {a b : ℕ → ℝ} {n M : ℕ} {ρ : ℝ → ℝ} (hρ_pos : ∀ x, 0 < ρ x)
    (hlog : ∀ x, Real.log (ρ x) = c₀ + cosPoly b M x) :
    ∃ d : ℕ → ℝ,
      IsStationaryPDE β κ (cosPoly d (max n M)) (cosPoly a n) ρ ∧
      ((∫ x in (0 : ℝ)..(2 * π), ρ x = 1) →
        IsKirkwoodMonroe β κ (cosPoly d (max n M)) (cosPoly a n) ρ) := by
  have hρ_eq : ρ = fun x ↦ Real.exp (c₀ + cosPoly b M x) :=
    funext fun x ↦ by rw [← hlog x, Real.exp_log (hρ_pos x)]
  have hρ_smooth : ContDiff ℝ 2 ρ := by
    rw [hρ_eq]
    exact (Real.contDiff_exp.comp (contDiff_const.add (contDiff_cosPoly b M))).of_le (by simp)
  have hρ_per : Function.Periodic ρ (2 * π) := fun x ↦ by
    rw [hρ_eq]; dsimp only; rw [cosPoly_periodic b M x]
  have hspec := inverseConfiningPotential_spec (κ := κ) hβ (β⁻¹ * c₀)
    ((contDiff_cosPoly a n).of_le (by simp)) (cosPoly_periodic a n) hρ_smooth hρ_per hρ_pos
  have hmodes := inverseConfiningPotential_cosPoly_modes (β := β) (κ := κ) (a := a) (n := n)
    hρ_pos hlog
  refine ⟨fun k ↦ -β⁻¹ * (if k ≤ M then b k else 0) -
      κ * (if k ≤ n then a k * cosineMoment ρ k else 0), ?_, ?_⟩
  · rw [← hmodes]; exact hspec.2.2.1
  · rw [← hmodes]; exact hspec.2.2.2

private lemma posCosDensity_props :
    let W : ℝ → ℝ := fun x ↦ -Real.cos x
    let ρ : ℝ → ℝ := fun x ↦ (2 + Real.cos x) / (4 * π)
    (∀ x, 0 < ρ x) ∧
      (∫ x in (0 : ℝ)..(2 * π), ρ x = 1) ∧
      (∀ x, periodicConv W ρ x = -(1 / 4 : ℝ) * Real.cos x) := by
  intro W ρ
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦
    div_pos (by linarith [Real.neg_one_le_cos x]) (by positivity)
  have hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1 := by
    have hEq : ρ = fun x ↦ (2 * π)⁻¹ + (4 * π)⁻¹ * Real.cos (((1 : ℕ) : ℝ) * x) := by
      ext x; simp only [ρ, Nat.cast_one, one_mul]; ring
    rw [hEq, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul Nat.one_ne_zero]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    field_simp [hpi]
  have hconv : ∀ x, periodicConv W ρ x = -(1 / 4 : ℝ) * Real.cos x := by
    intro x
    have hW_eq : W = cosPoly (fun k ↦ if k = 1 then -1 else 0) 1 := by
      ext t; simp [W, cosPoly_apply]
    rw [hW_eq, periodicConv_cosPoly (Continuous.intervalIntegrable (by fun_prop) _ _) x]
    simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, Nat.cast_one, one_mul]
    have hcos : cosineMoment ρ 1 = 1 / 4 := by
      rw [cosineMoment_def]
      have hEq : (fun t ↦ Real.cos ((1 : ℕ) * t) * ρ t) =
          fun t ↦ (2 * π)⁻¹ * Real.cos (((1 : ℕ) : ℝ) * t) +
            (4 * π)⁻¹ * Real.cos (((1 : ℕ) : ℝ) * t) ^ 2 := by
        ext t; simp only [ρ, Nat.cast_one, one_mul]; ring
      rw [hEq, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_nat_mul Nat.one_ne_zero, integral_cos_sq_nat_mul Nat.one_ne_zero]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]; ring
    have hsin : sineMoment ρ 1 = 0 := by
      rw [sineMoment_def]
      have hEq : (fun t ↦ Real.sin ((1 : ℕ) * t) * ρ t) =
          fun t ↦ (2 * π)⁻¹ * Real.sin (((1 : ℕ) : ℝ) * t) +
            (4 * π)⁻¹ * (Real.cos (((1 : ℕ) : ℝ) * t) * Real.sin (((1 : ℕ) : ℝ) * t)) := by
        ext t; simp only [ρ, Nat.cast_one, one_mul]; ring
      rw [hEq, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_nat_mul 1, integral_cos_mul_sin]
      ring
    rw [hcos, hsin]; ring
  exact ⟨hρ_pos, hρ_int, hconv⟩

/-- Counterexample to the sign `+ (W ⋆ ρ̂)` written in the inverse confining potential proof
(`arXiv:2406.04884v1`, line 258): for `β = 1`, `κ = 1`, `W(x) = -cos x`, and the smooth strictly
positive `2π`-periodic probability density `ρ(x) = (2 + cos x) / (4π)`, taking
`V(x) = -log(ρ x) + (W ⋆ ρ)(x) - c` fails to satisfy `IsKirkwoodMonroe 1 1 V W ρ` for every
constant `c : ℝ`. -/
theorem lemma_inverse_potential_line258_sign_counterexample :
    let W : ℝ → ℝ := fun x ↦ -Real.cos x
    let ρ : ℝ → ℝ := fun x ↦ (2 + Real.cos x) / (4 * π)
    (∀ x, 0 < ρ x) ∧
      (∫ x in (0 : ℝ)..(2 * π), ρ x = 1) ∧
      ∀ c : ℝ, ¬ IsKirkwoodMonroe 1 1
        (fun x ↦ -Real.log (ρ x) + periodicConv W ρ x - c) W ρ := by
  intro W ρ
  obtain ⟨hρ_pos, hρ_int, hconv⟩ := posCosDensity_props
  refine ⟨hρ_pos, hρ_int, fun c hKM ↦ ?_⟩
  have h0 := hKM 0
  have hπ := hKM π
  rw [kirkwoodMonroeMap_apply] at h0 hπ
  set Z := kirkwoodMonroeZ 1 1 (fun x ↦ -Real.log (ρ x) + periodicConv W ρ x - c) W ρ
  have hZpos : 0 < Z := by
    have hVcont : Continuous (fun x ↦ -Real.log (ρ x) + periodicConv W ρ x - c) := by
      have hρcont : Continuous ρ := by fun_prop
      have hc : Continuous (periodicConv W ρ) := by
        have : periodicConv W ρ = fun x ↦ -(1 / 4 : ℝ) * Real.cos x := funext hconv
        rw [this]; fun_prop
      exact (hρcont.log fun x ↦ (hρ_pos x).ne').neg.add hc |>.sub continuous_const
    exact kirkwoodMonroeZ_pos 1 1 hVcont (by fun_prop) (by fun_prop)
  have heval : ∀ x,
      Real.exp (-1 * (-Real.log (ρ x) + periodicConv W ρ x - c + 1 * periodicConv W ρ x)) =
        ρ x * Real.exp (c + (1 / 2 : ℝ) * Real.cos x) := fun x ↦ by
    rw [hconv x]
    have harg :
        -1 * (-Real.log (ρ x) + -(1 / 4 : ℝ) * Real.cos x - c + 1 * (-(1 / 4 : ℝ) * Real.cos x)) =
          Real.log (ρ x) + (c + (1 / 2 : ℝ) * Real.cos x) := by ring
    rw [harg, Real.exp_add, Real.exp_log (hρ_pos x)]
  rw [heval 0, Real.cos_zero] at h0
  rw [heval π, Real.cos_pi] at hπ
  have hZ0 : Z = Real.exp (c + (1 / 2 : ℝ) * 1) := by
    have hmul := (eq_div_iff hZpos.ne').mp h0
    have hne : ρ 0 ≠ 0 := (hρ_pos 0).ne'
    have hEq : ρ 0 * Z = ρ 0 * Real.exp (c + (1 / 2 : ℝ) * 1) := hmul
    exact mul_left_cancel₀ hne hEq
  have hZπ : Z = Real.exp (c + (1 / 2 : ℝ) * (-1)) := by
    have hmul := (eq_div_iff hZpos.ne').mp hπ
    have hne : ρ π ≠ 0 := (hρ_pos π).ne'
    have hEq : ρ π * Z = ρ π * Real.exp (c + (1 / 2 : ℝ) * (-1)) := hmul
    exact mul_left_cancel₀ hne hEq
  have hexp_eq : c + (1 / 2 : ℝ) * 1 = c + (1 / 2 : ℝ) * (-1) :=
    Real.exp_injective (hZ0.symm.trans hZπ)
  linarith

/-- Counterexample to the literal Fourier-mode count remark (`arXiv:2406.04884v1`, line 261):
the smooth strictly positive `2π`-periodic probability density `ρ(x) = (2 + cos x) / (4π)` has
`M = 1` non-zero Fourier mode and `W(x) = -cos x` has `n = 1` non-zero Fourier mode, yet no
1-mode trigonometric confining potential `V(x) = c + d₁ cos x + e₁ sin x` (in particular no
`cosPoly d 1`) realizes `ρ` as either a Kirkwood–Monroe or stationary PDE equilibrium at
`β = 1`, `κ = 1`. -/
theorem inverse_mode_bound_line261_counterexample :
    let W : ℝ → ℝ := cosPoly (fun k ↦ if k = 1 then -1 else 0) 1
    let ρ : ℝ → ℝ := fun x ↦ (2 + Real.cos x) / (4 * π)
    ContDiff ℝ (⊤ : ℕ∞) ρ ∧
      (∀ x, 0 < ρ x) ∧
      Function.Periodic ρ (2 * π) ∧
      (∫ x in (0 : ℝ)..(2 * π), ρ x = 1) ∧
      (∀ x, ρ x = (2 * π)⁻¹ + cosPoly (fun k ↦ if k = 1 then (4 * π)⁻¹ else 0) 1 x) ∧
      ∀ c d₁ e₁ : ℝ,
        let V : ℝ → ℝ := fun x ↦ c + d₁ * Real.cos x + e₁ * Real.sin x
        ¬ IsKirkwoodMonroe 1 1 V W ρ ∧ ¬ IsStationaryPDE 1 1 V W ρ := by
  intro W ρ
  obtain ⟨hρ_pos, hρ_int, hconv_raw⟩ := posCosDensity_props
  have hW_eq : W = fun x ↦ -Real.cos x := by
    ext x; simp only [W, cosPoly_apply, Finset.Icc_self, Finset.sum_singleton, ↓reduceIte,
      Nat.cast_one, one_mul]; ring
  have hconv : ∀ x, periodicConv W ρ x = -(1 / 4 : ℝ) * Real.cos x := fun x ↦ by
    rw [hW_eq]; exact hconv_raw x
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ := by
    unfold ρ
    exact (contDiff_const.add Real.contDiff_cos).div_const _
  have hρ_per : Function.Periodic ρ (2 * π) := fun x ↦ by
    simp only [ρ, Real.cos_add_two_pi]
  have hρ_mode : ∀ x, ρ x = (2 * π)⁻¹ + cosPoly (fun k ↦ if k = 1 then (4 * π)⁻¹ else 0) 1 x :=
    fun x ↦ by
      simp only [ρ, cosPoly_apply, Finset.Icc_self, Finset.sum_singleton, ↓reduceIte,
        Nat.cast_one, one_mul]
      ring
  refine ⟨hρ_smooth, hρ_pos, hρ_per, hρ_int, hρ_mode, fun c d₁ e₁ ↦ ?_⟩
  intro V
  have hnotKM : ¬ IsKirkwoodMonroe 1 1 V W ρ := by
    intro hKM
    set Z := kirkwoodMonroeZ 1 1 V W ρ
    have hV_cont : Continuous V := by unfold V; fun_prop
    have hZpos : 0 < Z := kirkwoodMonroeZ_pos 1 1 hV_cont (contDiff_cosPoly _ _).continuous
      hρ_smooth.continuous
    set g : ℝ → ℝ := fun x ↦ -1 * (V x + 1 * periodicConv W ρ x)
    have hρ_eq : ∀ x, ρ x = Real.exp (g x) / Z := fun x ↦ by
      simpa [kirkwoodMonroeMap_apply, g] using hKM x
    have hg_eval : ∀ x, g x = -c + (1 / 4 - d₁) * Real.cos x - e₁ * Real.sin x := fun x ↦ by
      simp only [g, V, hconv x]; ring
    have hsum1 : g 0 + g π = -2 * c := by
      rw [hg_eval 0, hg_eval π, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]; ring
    have hsum2 : g (π / 2) + g (3 * π / 2) = -2 * c := by
      rw [hg_eval (π / 2), hg_eval (3 * π / 2), Real.cos_pi_div_two, Real.sin_pi_div_two,
        show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have hprod_eq : ρ 0 * ρ π = ρ (π / 2) * ρ (3 * π / 2) := by
      rw [hρ_eq 0, hρ_eq π, hρ_eq (π / 2), hρ_eq (3 * π / 2),
        div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, hsum1, hsum2]
    have hL : ρ 0 * ρ π = 3 / (16 * π ^ 2) := by
      simp only [ρ, Real.cos_zero, Real.cos_pi]; ring
    have hR : ρ (π / 2) * ρ (3 * π / 2) = 4 / (16 * π ^ 2) := by
      simp only [ρ, Real.cos_pi_div_two, show (3 * π / 2 : ℝ) = π / 2 + π by ring,
        Real.cos_add_pi, Real.cos_pi_div_two]
      ring
    rw [hL, hR] at hprod_eq
    have hpi2 : (16 * π ^ 2 : ℝ) ≠ 0 := by positivity
    have h34 : (3 : ℝ) = 4 := by
      have hmul := congr_arg (· * (16 * π ^ 2)) hprod_eq
      field_simp [hpi2] at hmul
      exact hmul
    norm_num at h34
  refine ⟨hnotKM, fun hPDE ↦ hnotKM ?_⟩
  have hV_c2 : ContDiff ℝ 2 V := by
    unfold V
    exact (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).add
      (contDiff_const.mul Real.contDiff_sin)
  have hV_per : Function.Periodic V (2 * π) := fun x ↦ by
    simp only [V, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact isKirkwoodMonroe_of_isStationaryPDE one_ne_zero hV_c2 hV_per
    ((contDiff_cosPoly _ _).of_le (by simp)) (cosPoly_periodic _ _)
    (hρ_smooth.of_le (by simp)) hρ_per hρ_int hPDE

/-! ### Non-stationarity of the uniform state under nontrivial confining potentials,
general cosine–sine self-consistency, and non-even stationary counterexample -/

/-- For any `β ≠ 0`, continuous `2π`-periodic interaction kernel `W`, and continuous non-constant
confining potential `V`, the uniform distribution is no longer a Kirkwood–Monroe stationary
state (`arXiv:2406.04884v1`, Section 2.1, line 233). -/
theorem not_isKirkwoodMonroe_uniformDensity_of_nonconst_confining {β κ : ℝ} (hβ : β ≠ 0)
    {V W : ℝ → ℝ} (hV : Continuous V) (hW : Continuous W) (hW_per : Function.Periodic W (2 * π))
    (hV_nc : ∃ x y : ℝ, V x ≠ V y) :
    ¬ IsKirkwoodMonroe β κ V W uniformDensity := by
  intro hKM
  obtain ⟨x, y, hxy⟩ := hV_nc
  have hu_cont : Continuous uniformDensity := by
    rw [show uniformDensity = fun _ ↦ (2 * π)⁻¹ from funext uniformDensity_apply]
    exact continuous_const
  have hZpos : 0 < kirkwoodMonroeZ β κ V W uniformDensity :=
    kirkwoodMonroeZ_pos β κ hV hW hu_cont
  have hconv_const : ∀ t : ℝ, periodicConv W uniformDensity t =
      (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), W s := fun t ↦ by
    rw [periodicConv_apply]
    have hEq : (fun s ↦ W (t - s) * uniformDensity s) = fun s ↦ (2 * π)⁻¹ * W (t - s) := by
      ext s; rw [uniformDensity_apply]; ring
    rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left W t]
    congr 1
    have hper := hW_per.intervalIntegral_add_eq (t - 2 * π) 0
    simpa [sub_add_cancel] using hper
  have hx := hKM x
  have hy := hKM y
  rw [kirkwoodMonroeMap_apply, uniformDensity_apply, hconv_const x] at hx
  rw [kirkwoodMonroeMap_apply, uniformDensity_apply, hconv_const y] at hy
  have hdiv_eq :
      Real.exp (-β * (V x + κ * ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), W s))) /
          kirkwoodMonroeZ β κ V W uniformDensity =
        Real.exp (-β * (V y + κ * ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), W s))) /
          kirkwoodMonroeZ β κ V W uniformDensity := hx.symm.trans hy
  have hexp_eq :
      Real.exp (-β * (V x + κ * ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), W s))) =
        Real.exp (-β * (V y + κ * ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), W s))) :=
    (div_left_inj₀ hZpos.ne').mp hdiv_eq
  have harg := Real.exp_injective hexp_eq
  have hsum : V x + κ * ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), W s) =
      V y + κ * ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), W s) :=
    mul_left_cancel₀ (neg_ne_zero.mpr hβ) harg
  exact hxy (add_right_cancel hsum)

/-- For any `β ≠ 0` and `C²` `2π`-periodic potentials `V, W` with `V` non-constant, the uniform
distribution is not a stationary solution of the McKean–Vlasov PDE
(`arXiv:2406.04884v1`, Section 2.1, line 233). -/
theorem not_isStationaryPDE_uniformDensity_of_nonconst_confining {β κ : ℝ} (hβ : β ≠ 0)
    {V W : ℝ → ℝ} (hV : ContDiff ℝ 2 V) (hV_per : Function.Periodic V (2 * π))
    (hW : ContDiff ℝ 2 W) (hW_per : Function.Periodic W (2 * π))
    (hV_nc : ∃ x y : ℝ, V x ≠ V y) :
    ¬ IsStationaryPDE β κ V W uniformDensity := by
  intro hPDE
  have hu_c2 : ContDiff ℝ 2 uniformDensity := by
    rw [show uniformDensity = fun _ ↦ (2 * π)⁻¹ from funext uniformDensity_apply]
    exact contDiff_const
  have hu_per : Function.Periodic uniformDensity (2 * π) := fun _ ↦ rfl
  have hu_int : ∫ x in (0 : ℝ)..(2 * π), uniformDensity x = 1 := by
    simp only [uniformDensity_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  exact not_isKirkwoodMonroe_uniformDensity_of_nonconst_confining hβ hV.continuous hW.continuous
    hW_per hV_nc (isKirkwoodMonroe_of_isStationaryPDE hβ hV hV_per hW hW_per hu_c2 hu_per
      hu_int hPDE)

/-- General cosine–sine representation for arbitrary interval-integrable Kirkwood–Monroe
stationary states under cosine-polynomial potentials `V = cosPoly v n'` and `W = cosPoly a n`:
without assuming evenness of `ρ`, the interaction convolution contributes both `cosineMoment ρ k`
and `sineMoment ρ k`. -/
theorem isKirkwoodMonroe_cosPoly_general {β : ℝ} {v a : ℕ → ℝ} {n' n : ℕ} {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 (2 * π))
    (hKM : IsKirkwoodMonroe β 1 (cosPoly v n') (cosPoly a n) ρ) (x : ℝ) :
    ρ x =
      Real.exp (-β * (cosPoly v n' x +
        ∑ k ∈ Finset.Icc 1 n,
          a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
            sineMoment ρ k * Real.sin ((k : ℝ) * x)))) /
        ∫ y in (0 : ℝ)..(2 * π),
          Real.exp (-β * (cosPoly v n' y +
            ∑ k ∈ Finset.Icc 1 n,
              a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * y) +
                sineMoment ρ k * Real.sin ((k : ℝ) * y)))) := by
  have hx := hKM x
  rw [kirkwoodMonroeMap_apply, kirkwoodMonroeZ_def] at hx
  simp only [one_mul, periodicConv_cosPoly hρ_int] at hx
  exact hx

/-- Counterexample showing that the pure-cosine stationary representations in Eqs.
`(e:stationary_state)` and `(stationaryrho)` (`arXiv:2406.04884v1`, lines 234–236 and 293) do not
hold for all stationary states without assuming `Function.Even ρ`: for `β = 3`, `V = 0`, and
`W(x) = -cos x = cosPoly (bichromaticCoeff (-1) 0) 2`, there exists a smooth `2π`-periodic
stationary density `ρ` solving both `IsKirkwoodMonroe` and `IsStationaryPDE` that is not even and
cannot equal `selfConsistencyDensity 3 0 (bichromaticCoeff (-1) 0) r 0 2` for any `r : ℕ → ℝ`
nor `bichromaticDensity 3 (-1) 0 r₁ r₂` for any `r₁, r₂ : ℝ`. -/
theorem non_even_stationary_counterexample :
    ∃ ρ : ℝ → ℝ,
      Continuous ρ ∧
      Function.Periodic ρ (2 * π) ∧
      (∀ x, 0 < ρ x) ∧
      (∫ x in (0 : ℝ)..(2 * π), ρ x = 1) ∧
      IsKirkwoodMonroe 3 1 0 (cosPoly (bichromaticCoeff (-1) 0) 2) ρ ∧
      IsStationaryPDE 3 1 0 (cosPoly (bichromaticCoeff (-1) 0) 2) ρ ∧
      ¬ Function.Even ρ ∧
      (∀ r : ℕ → ℝ, ρ ≠ selfConsistencyDensity 3 0 (bichromaticCoeff (-1) 0) r 0 2) ∧
      (∀ r₁ r₂ : ℝ, ρ ≠ bichromaticDensity 3 (-1) 0 r₁ r₂) := by
  have hW : cosPoly (bichromaticCoeff (-1) 0) 2 = kuramotoPotential 1 := by
    ext x; rw [cosPoly_bichromaticCoeff, kuramotoPotential_apply]; simp
  have hnot_even : ¬ Function.Even (kuramotoShiftedDensity 1 3 (π / 2)) := by
    intro heven
    have hval := heven (π / 2)
    rw [kuramotoShiftedDensity_apply, kuramotoShiftedDensity_apply,
      kuramotoNontrivialDensity_def, kuramotoNontrivialDensity_def] at hval
    have hden_pos : 0 < 2 * π * Real.besselI 0 (3 * kuramotoOrderParam 3) :=
      mul_pos (by positivity) (Real.besselI_zero_left_pos _)
    have harg := Real.exp_injective ((div_left_inj₀ hden_pos.ne').mp hval)
    simp only [Nat.cast_one, one_mul, sub_self, Real.cos_zero, mul_one,
      show -(π / 2) - π / 2 = -π by ring, Real.cos_neg, Real.cos_pi, mul_neg] at harg
    linarith [kuramotoOrderParam_pos (by norm_num : (2 : ℝ) < 3)]
  refine ⟨kuramotoShiftedDensity 1 3 (π / 2),
    continuous_kuramotoShiftedDensity 1 3 (π / 2),
    kuramotoShiftedDensity_periodic 1 3 (π / 2),
    kuramotoShiftedDensity_pos 1 3 (π / 2),
    integral_kuramotoShiftedDensity one_ne_zero 3 (π / 2),
    hW ▸ isKirkwoodMonroe_kuramotoShiftedDensity one_ne_zero 3 (π / 2),
    hW ▸ isStationaryPDE_kuramotoShiftedDensity one_ne_zero (by norm_num) (π / 2),
    hnot_even,
    fun r hEq ↦ hnot_even (hEq ▸ selfConsistencyDensity_even 3 0 (bichromaticCoeff (-1) 0) r 0 2),
    fun r₁ r₂ hEq ↦ hnot_even ?_⟩
  rw [hEq, ← selfConsistencyDensity_bichromatic]
  exact selfConsistencyDensity_even 3 0 (bichromaticCoeff (-1) 0) (bichromaticCoeff r₁ r₂) 0 2

end Papers.arxiv_2406_04884
