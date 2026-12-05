module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
"Probabilistic Central Bell Polynomials", arXiv:2403.00468 (v1),
https://arxiv.org/abs/2403.00468. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2403_00468.BellIdentities
public import Papers.arxiv_2403_00468.GeneratingSeries

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Poisson and Bernoulli Specializations, Sharp Repair, and Non-Vacuity Witnesses

This module establishes the distributional specializations at the end of Section 2 (`Equation (43)`,
`Theorem 2.15`, `Equation (46)`, and lines `446`--`450`) together with distribution-invariance
lemmas, number-level Fubini and central-Bell corollaries, polynomial degree bounds, and an infinite
i.i.d. Poisson witness for Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
*Probabilistic Central Bell Polynomials* (`arXiv:2403.00468v1`,
`main.tex`).

In printed `Theorem 2.15` (`main.tex:438`, derived from `main.tex:431-432`), the factor
$\genfrac{\{}{\}}{0pt}{}{i}{j}$ from `main.tex:431` was transcribed as $\binom{n - l}{j}$ at
$i = n - l$. We prove both:
1. An explicit machine-checked counterexample on the shared `ProbabilityTheory.poissonMeasure`
   carrier showing that at $n = 1$ the printed formula evaluates to $\frac{1}{2} + \alpha x \ne
   \alpha x = B_1^{(c, Y)}(x)$ for every $\alpha > 0$ and $x \in \mathbb{R}$
   (`probCentralBellPoly_poisson_one_ne_printed`,
   `counterexample_probCentralBellPoly_poisson_printed`,
   `not_probCentralBellPoly_poisson_printed`).
2. The sharp repaired identity `probCentralBellPoly_poisson`, which restores
   `Nat.stirlingSecond (n - l) j` in place of `(n - l).choose j` and holds for all $n \ge 0$,
   $\alpha > 0$, and $x \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2403_00468.mgfSeries_eq_of_hasLaw`,
  `Papers.arxiv_2403_00468.probCentralBellPoly_eq_of_hasLaw`,
  `Papers.arxiv_2403_00468.probCentralFactorialSecond_eq_of_hasLaw`: distribution invariance
  under `ProbabilityTheory.HasLaw`.
- `Papers.arxiv_2403_00468.mgf_poisson_half`, `Papers.arxiv_2403_00468.mgf_poisson_neg_half`,
  `Papers.arxiv_2403_00468.hasSum_poisson_mgf_half`,
  `Papers.arxiv_2403_00468.hasSum_poisson_mgf_neg_half`,
  `Papers.arxiv_2403_00468.moment_poisson`, `Papers.arxiv_2403_00468.probBellPoly_poisson`:
  central moment-generating series, moments, and probabilistic Bell polynomials for Poisson random
  variables.
- `Papers.arxiv_2403_00468.probCentralBellPoly_poisson`,
  `Papers.arxiv_2403_00468.probCentralBellPoly_poisson_one_ne_printed`,
  `Papers.arxiv_2403_00468.counterexample_probCentralBellPoly_poisson_printed`,
  `Papers.arxiv_2403_00468.not_probCentralBellPoly_poisson_printed`: sharp repaired Poisson
  central Bell expansion and machine-checked counterexample to the printed binomial transcription.
- `Papers.arxiv_2403_00468.moment_bernoulli_of_pos`,
  `Papers.arxiv_2403_00468.probCentralFactorialSecond_two_mul_bernoulli_incompleteBellPoly`,
  `Papers.arxiv_2403_00468.probCentralFactorialSecond_bernoulli`,
  `Papers.arxiv_2403_00468.probCentralFactorialSecond_two_mul_bernoulli`: Bernoulli moments and
  even-index probabilistic central factorial specializations.
- `Papers.arxiv_2403_00468.exists_iid_poisson_witness`: joint non-vacuity witness on an infinite
  i.i.d. Poisson product space satisfying all standing hypotheses simultaneously.

## Source correspondence

Source file: `main.tex` (`arXiv:2403.00468v1`):

- Equation `(43)` and line `422` (`main.tex:418-423`): `mgf_poisson_half`, `mgf_poisson_neg_half`,
  `hasSum_poisson_mgf_half`, `hasSum_poisson_mgf_neg_half`.
- Theorem `2.15` (`main.tex:435-440`): `probCentralBellPoly_poisson`,
  `probCentralBellPoly_poisson_one_ne_printed`,
  `counterexample_probCentralBellPoly_poisson_printed`, `not_probCentralBellPoly_poisson_printed`.
- Equation `(46)` and lines `446`--`450` (`main.tex:442-451`): `moment_bernoulli_of_pos`,
  `probCentralFactorialSecond_two_mul_bernoulli_incompleteBellPoly`,
  `probCentralFactorialSecond_bernoulli`, `probCentralFactorialSecond_two_mul_bernoulli`.
-/

public section

namespace Papers.arxiv_2403_00468

open Finset Filter MeasureTheory ProbabilityTheory unitInterval
open scoped NNReal Polynomial PowerSeries Topology

/-! ### Distribution invariance under `IdentDistrib` and `HasLaw` -/

section HasLawInvariance

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Raw moments are invariant under `ProbabilityTheory.IdentDistrib`. -/
theorem moment_eq_of_identDistrib {Y : Ω → ℝ} {Z : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (h : IdentDistrib Y Z μ ν) (n : ℕ) :
    moment Y n μ = moment Z n ν := by
  rw [moment_def, moment_def]
  have hcomp := (h.comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ n)).integral_eq
  simpa only [Pi.pow_apply, Function.comp_def] using hcomp

private lemma identDistrib_id_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) :
    IdentDistrib Y (fun x : ℝ ↦ x) μ ν where
  aemeasurable_fst := hY.aemeasurable
  aemeasurable_snd := aemeasurable_id
  map_eq := by rw [hY.map_eq, Measure.map_id']

/-- Moment-generating functions depend on `(Y, μ)` only through its law on `ℝ`. -/
theorem mgf_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ} (hY : HasLaw Y ν μ) :
    mgf Y μ = mgf (fun x : ℝ ↦ x) ν :=
  mgf_congr_identDistrib (identDistrib_id_of_hasLaw hY)

/-- Exponential integrability sets depend on `(Y, μ)` only through its law on `ℝ`. -/
theorem integrableExpSet_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) :
    integrableExpSet Y μ = integrableExpSet (fun x : ℝ ↦ x) ν := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  have hcomp := (identDistrib_id_of_hasLaw hY).comp
    (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (t * x))
  exact hcomp.integrable_iff

/-- Raw moments depend on `(Y, μ)` only through its law on `ℝ`. -/
theorem moment_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) (n : ℕ) :
    moment Y n μ = moment (fun x : ℝ ↦ x) n ν :=
  moment_eq_of_identDistrib (identDistrib_id_of_hasLaw hY) n

/-- Formal moment generating series depend on `(Y, μ)` only through its law on `ℝ`. -/
theorem mgfSeries_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ} (hY : HasLaw Y ν μ) :
    mgfSeries Y μ = mgfSeries (fun x : ℝ ↦ x) ν := by
  ext n
  rw [coeff_mgfSeries, coeff_mgfSeries, moment_eq_of_hasLaw hY n]

/-- `probStirlingSecond` depends on `(Y, μ)` only through its law on `ℝ`. -/
theorem probStirlingSecond_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) (n k : ℕ) :
    probStirlingSecond Y μ n k = probStirlingSecond (fun x : ℝ ↦ x) ν n k := by
  rw [probStirlingSecond_def, probStirlingSecond_def, mgfSeries_eq_of_hasLaw hY]

/-- `probBellPoly` depends on `(Y, μ)` only through its law on `ℝ`. -/
theorem probBellPoly_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) (n : ℕ) (x : ℝ) :
    probBellPoly Y μ n x = probBellPoly (fun x : ℝ ↦ x) ν n x := by
  simp only [probBellPoly_def, probStirlingSecond_eq_of_hasLaw hY]

/-- `probCentralFactorialSecond` depends on `(Y, μ)` only through its law on `ℝ`. -/
theorem probCentralFactorialSecond_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) (n k : ℕ) :
    probCentralFactorialSecond Y μ n k = probCentralFactorialSecond (fun x : ℝ ↦ x) ν n k := by
  rw [probCentralFactorialSecond_def, probCentralFactorialSecond_def, mgfSeries_eq_of_hasLaw hY]

/-- `probCentralBellPoly` depends on `(Y, μ)` only through its law on `ℝ`. -/
theorem probCentralBellPoly_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x = probCentralBellPoly (fun x : ℝ ↦ x) ν n x := by
  simp only [probCentralBellPoly_def, probCentralFactorialSecond_eq_of_hasLaw hY]

/-- `probCentralFubiniPoly` depends on `(Y, μ)` only through its law on `ℝ`. -/
theorem probCentralFubiniPoly_eq_of_hasLaw {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}
    (hY : HasLaw Y ν μ) (n : ℕ) (x : ℝ) :
    probCentralFubiniPoly Y μ n x = probCentralFubiniPoly (fun x : ℝ ↦ x) ν n x := by
  rw [probCentralFubiniPoly_def, probCentralFubiniPoly_def, mgfSeries_eq_of_hasLaw hY]

end HasLawInvariance

/-! ### Poisson specialization, sharp repair, and machine-checked counterexample -/

section PoissonSpecialization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Half-scaled moment-generating function of a Poisson($\alpha$) random variable:
$E[e^{t Y / 2}] = \exp(\alpha (e^{t / 2} - 1))$ for $\alpha > 0$. -/
theorem mgf_poisson_half {α : ℝ} (hα : 0 < α) {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (t : ℝ) :
    mgf Y μ (t / 2) = Real.exp (α * (Real.exp (t / 2) - 1)) := by
  rw [mgf_eq_of_hasLaw hY, TauCeti.Probability.mgf_id_map_cast_poissonMeasure,
    Real.coe_toNNReal α hα.le]

/-- Negatively half-scaled moment-generating function of a Poisson($\alpha$) random variable:
$E[e^{-t Y / 2}] = \exp(\alpha (e^{-t / 2} - 1))$ for $\alpha > 0$. -/
theorem mgf_poisson_neg_half {α : ℝ} (hα : 0 < α) {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (t : ℝ) :
    mgf Y μ (-t / 2) = Real.exp (α * (Real.exp (-t / 2) - 1)) := by
  rw [mgf_eq_of_hasLaw hY, TauCeti.Probability.mgf_id_map_cast_poissonMeasure,
    Real.coe_toNNReal α hα.le]

/-- Convergent Poisson series expansion of $E[e^{t Y / 2}]$:
$\sum_{n=0}^{\infty} \frac{\alpha^n}{n!} e^{-\alpha} e^{\frac{n}{2} t} = E[e^{t Y / 2}] =
\exp(\alpha (e^{t / 2} - 1))$. -/
theorem hasSum_poisson_mgf_half {α : ℝ} (hα : 0 < α) {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ α ^ n / (n.factorial : ℝ) * Real.exp (-α) * Real.exp ((n : ℝ) / 2 * t))
      (mgf Y μ (t / 2)) := by
  rw [mgf_poisson_half hα hY t]
  have hs := TauCeti.Probability.hasSum_pow_poissonMeasure α.toNNReal (Real.exp (t / 2))
  rw [Real.coe_toNNReal α hα.le, mul_comm (Real.exp (t / 2) - 1) α] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  have hexp : (n : ℝ) * (t / 2) = (n : ℝ) / 2 * t := by ring
  rw [hexp]
  ring

/-- Convergent Poisson series expansion of $E[e^{-t Y / 2}]$:
$\sum_{n=0}^{\infty} \frac{\alpha^n}{n!} e^{-\alpha} e^{-\frac{n}{2} t} = E[e^{-t Y / 2}] =
\exp(\alpha (e^{-t / 2} - 1))$. -/
theorem hasSum_poisson_mgf_neg_half {α : ℝ} (hα : 0 < α) {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ α ^ n / (n.factorial : ℝ) * Real.exp (-α) * Real.exp (-(n : ℝ) / 2 * t))
      (mgf Y μ (-t / 2)) := by
  rw [mgf_poisson_neg_half hα hY t]
  have hs := TauCeti.Probability.hasSum_pow_poissonMeasure α.toNNReal (Real.exp (-t / 2))
  rw [Real.coe_toNNReal α hα.le, mul_comm (Real.exp (-t / 2) - 1) α] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  have hexp : (n : ℝ) * (-t / 2) = -(n : ℝ) / 2 * t := by ring
  rw [hexp]
  ring

/-- The $n$-th raw moment of a Poisson($\alpha$) random variable ($\alpha \ge 0$) equals the
Touchard-Bell polynomial $\phi_n(\alpha)$. -/
theorem moment_poisson {α : ℝ} (hα : 0 ≤ α) {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (n : ℕ) :
    moment Y n μ = Combinatorics.touchardBellPoly n α := by
  rw [moment_eq_of_hasLaw hY, moment_def]
  simp only [Pi.pow_apply]
  rw [integral_map (by fun_prop) (by fun_prop), ProbabilityTheory.integral_poissonMeasure]
  simp only [smul_eq_mul, Real.coe_toNNReal α hα]
  have hs := (hasSum_pow_div_factorial_mul_pow n α).mul_left (Real.exp (-α))
  have hrhs : Real.exp (-α) * (Real.exp α * Combinatorics.touchardBellPoly n α) =
      Combinatorics.touchardBellPoly n α := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hrhs] at hs
  exact (hs.congr_fun fun k ↦ by ring).tsum_eq

/-- Formal moment generating series of a Poisson($\alpha$) random variable ($\alpha \ge 0$):
$\mathcal{M}_{Y, \mu}(X) = \exp(\alpha (e^X - 1))$. -/
theorem mgfSeries_poisson {α : ℝ} (hα : 0 ≤ α) {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) :
    mgfSeries Y μ =
      (PowerSeries.exp ℝ).subst (PowerSeries.C α * (PowerSeries.exp ℝ - 1)) := by
  let μ₁ : Measure Unit := Measure.dirac ()
  have hsub := subst_exp_probBellPoly (fun _ : Unit ↦ (1 : ℝ)) μ₁ α
  rw [mgfSeries_const_one] at hsub
  simp_rw [probBellPoly_const_one] at hsub
  rw [hsub]
  ext n
  rw [coeff_mgfSeries, PowerSeries.coeff_mk, moment_poisson hα hY n]

/-- Probabilistic Bell polynomial $\phi_m^Y(x)$ of a Poisson($\alpha$) random variable:
$\phi_m^Y(x) = \sum_{j=0}^{m} \genfrac{\{}{\}}{0pt}{}{m}{j} \alpha^j \phi_j(x)$. -/
theorem probBellPoly_poisson {α : ℝ} (hα : 0 ≤ α) {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (m : ℕ) (x : ℝ) :
    probBellPoly Y μ m x =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m j : ℝ) * α ^ j * Combinatorics.touchardBellPoly j x := by
  let μ₁ : Measure Unit := Measure.dirac ()
  let w : ℝ⟦X⟧ := PowerSeries.C α * (PowerSeries.exp ℝ - 1)
  let v : ℝ⟦X⟧ := PowerSeries.C x * (PowerSeries.exp ℝ - 1)
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hv0 : PowerSeries.constantCoeff v = 0 := by simp [v]
  have hw_sub : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw0
  have hv_sub : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' hv0
  have hmgf_sub : PowerSeries.C x * (mgfSeries Y μ - 1) = v.subst w := by
    have hexp1 : (PowerSeries.exp ℝ - 1).subst w = mgfSeries Y μ - 1 := by
      rw [PowerSeries.subst_sub hw_sub, PowerSeries.subst_one, mgfSeries_poisson hα hY]
    have hsmul : v = x • (PowerSeries.exp ℝ - 1) := by
      dsimp [v]
      rw [PowerSeries.smul_eq_C_mul]
    rw [hsmul, PowerSeries.subst_smul hw_sub, hexp1, PowerSeries.smul_eq_C_mul]
  have hv_exp : (PowerSeries.exp ℝ).subst v =
      PowerSeries.mk fun j ↦ (j.factorial : ℝ)⁻¹ * Combinatorics.touchardBellPoly j x := by
    have h1 := subst_exp_probBellPoly (fun _ : Unit ↦ (1 : ℝ)) μ₁ x
    rw [mgfSeries_const_one] at h1
    simp_rw [probBellPoly_const_one] at h1
    exact h1
  have hcomp := subst_exp_probBellPoly Y μ x
  rw [hmgf_sub, ← PowerSeries.subst_comp_subst_apply hv_sub hw_sub, hv_exp] at hcomp
  have hc := congrArg (fun f ↦ (m.factorial : ℝ) * PowerSeries.coeff m f) hcomp.symm
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hmf, one_mul,
    PowerSeries.coeff_subst_eq_sum_range _ hw0 m, mul_sum] at hc
  rw [hc]
  refine sum_congr rfl fun j _ ↦ ?_
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hst := congrArg (PowerSeries.coeff m)
    (PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow (R := ℝ) j)
  rw [PowerSeries.coeff_stirlingSecondPow, eq_ratCast, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, PowerSeries.coeff_smul, smul_eq_mul, eq_ratCast, one_div, Rat.cast_inv,
    Rat.cast_natCast] at hst
  have hexp_pow : PowerSeries.coeff m ((PowerSeries.exp ℝ - 1) ^ j) =
      (j.factorial : ℝ) * ((Nat.stirlingSecond m j : ℝ) / (m.factorial : ℝ)) := by
    calc
      PowerSeries.coeff m ((PowerSeries.exp ℝ - 1) ^ j)
        = (j.factorial : ℝ) * ((j.factorial : ℝ)⁻¹ *
            PowerSeries.coeff m ((PowerSeries.exp ℝ - 1) ^ j)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hjf, one_mul]
      _ = _ := by rw [← hst]
  rw [smul_eq_mul]
  dsimp [w]
  rw [PowerSeries.coeff_mk, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, hexp_pow]
  field_simp [hjf, hmf]

/-- Sharp repaired Poisson central Bell polynomial identity: for a Poisson($\alpha$) random
variable ($\alpha > 0$) and $n \ge 0$,
$$B_n^{(c, Y)}(x) = \frac{1}{2^n} \sum_{l=0}^{n} \sum_{k=0}^{l} \sum_{j=0}^{n - l}
(-1)^l \binom{n}{l} \genfrac{\{}{\}}{0pt}{}{n - l}{j} \genfrac{\{}{\}}{0pt}{}{l}{k}
\alpha^{j + k} \phi_j(x)\, \phi_k(-x).$$ -/
theorem probCentralBellPoly_poisson {α : ℝ} (hα : 0 < α) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1),
          ∑ j ∈ Finset.range (n - l + 1),
            (-1 : ℝ) ^ l * (n.choose l : ℝ) *
              (Nat.stirlingSecond (n - l) j : ℝ) * (Nat.stirlingSecond l k : ℝ) *
              α ^ (j + k) * Combinatorics.touchardBellPoly j x *
              Combinatorics.touchardBellPoly k (-x) := by
  rw [probCentralBellPoly_eq_sum_probBellPoly Y μ n x, one_div, inv_pow]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  rw [probBellPoly_poisson hα.le hY (n - l) x, probBellPoly_poisson hα.le hY l (-x),
    mul_assoc, sum_mul, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [pow_add α j k]
  ring

/-- Degree-$1$ evaluation of `probCentralBellPoly` for a Poisson($\alpha$) random variable:
$B_1^{(c, Y)}(x) = \alpha x$. -/
theorem probCentralBellPoly_poisson_one {α : ℝ} (hα : 0 < α) {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ) (x : ℝ) :
    probCentralBellPoly Y μ 1 x = α * x := by
  rw [probCentralBellPoly_one, moment_poisson hα.le hY 1, Combinatorics.touchardBellPoly_def,
    sum_range_succ, sum_range_one]
  simp [Nat.stirlingSecond_self]

private lemma printed_poisson_rhs_one (α x : ℝ) :
    ((2 : ℝ) ^ (1 : ℕ))⁻¹ *
      ∑ l ∈ Finset.range (1 + 1), ∑ k ∈ Finset.range (l + 1),
        ∑ j ∈ Finset.range (1 - l + 1),
          (-1 : ℝ) ^ l * ((1 : ℕ).choose l : ℝ) *
            ((1 - l).choose j : ℝ) * (Nat.stirlingSecond l k : ℝ) *
            α ^ (j + k) * Combinatorics.touchardBellPoly j x *
            Combinatorics.touchardBellPoly k (-x) =
      1 / 2 + α * x := by
  have ht0 : ∀ z : ℝ, Combinatorics.touchardBellPoly 0 z = 1 :=
    Combinatorics.touchardBellPoly_zero
  have ht1 : ∀ z : ℝ, Combinatorics.touchardBellPoly 1 z = z := fun z ↦ by
    rw [Combinatorics.touchardBellPoly_def, sum_range_succ, sum_range_one]
    simp [Nat.stirlingSecond_self]
  have hs00 : Nat.stirlingSecond 0 0 = 1 := rfl
  have hs10 : Nat.stirlingSecond 1 0 = 0 := rfl
  have hs11 : Nat.stirlingSecond 1 1 = 1 := rfl
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_self, hs00, hs10, hs11, ht0, ht1]
  norm_num
  ring

/-- At $n = 1$, the printed Poisson formula with $\binom{n - l}{j}$ in place of
$\genfrac{\{}{\}}{0pt}{}{n - l}{j}$ disagrees with `probCentralBellPoly` by $1 / 2$ for every
$\alpha > 0$ and every $x \in \mathbb{R}$. -/
theorem probCentralBellPoly_poisson_one_ne_printed {α : ℝ} (hα : 0 < α) {Y : Ω → ℝ}
    {μ : Measure Ω} (hY : HasLaw Y ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ)) μ)
    (x : ℝ) :
    probCentralBellPoly Y μ 1 x ≠
      ((2 : ℝ) ^ (1 : ℕ))⁻¹ *
        ∑ l ∈ Finset.range (1 + 1), ∑ k ∈ Finset.range (l + 1),
          ∑ j ∈ Finset.range (1 - l + 1),
            (-1 : ℝ) ^ l * ((1 : ℕ).choose l : ℝ) *
              ((1 - l).choose j : ℝ) * (Nat.stirlingSecond l k : ℝ) *
              α ^ (j + k) * Combinatorics.touchardBellPoly j x *
              Combinatorics.touchardBellPoly k (-x) := by
  rw [probCentralBellPoly_poisson_one hα hY x, printed_poisson_rhs_one α x]
  linarith

/-- Explicit concrete counterexample at $\alpha = 1, n = 1, x = 1$ on the canonical real Poisson
measure `(poissonMeasure 1).map Nat.cast`, simultaneously certifying the standing probability and
moment-generating-function regularity hypotheses and showing $B_1^{(c, Y)}(1) = 1 \ne 3 / 2$. -/
theorem counterexample_probCentralBellPoly_poisson_printed :
    let μ : Measure ℝ := (poissonMeasure 1).map (Nat.cast : ℕ → ℝ)
    let Y : ℝ → ℝ := fun y ↦ y
    IsProbabilityMeasure μ ∧
      (0 : ℝ) ∈ interior (integrableExpSet Y μ) ∧
      HasLaw Y ((poissonMeasure (1 : ℝ).toNNReal).map (Nat.cast : ℕ → ℝ)) μ ∧
      probCentralBellPoly Y μ 1 1 = 1 ∧
      ((2 : ℝ) ^ (1 : ℕ))⁻¹ *
        (∑ l ∈ Finset.range (1 + 1), ∑ k ∈ Finset.range (l + 1),
          ∑ j ∈ Finset.range (1 - l + 1),
            (-1 : ℝ) ^ l * ((1 : ℕ).choose l : ℝ) *
              ((1 - l).choose j : ℝ) * (Nat.stirlingSecond l k : ℝ) *
              (1 : ℝ) ^ (j + k) * Combinatorics.touchardBellPoly j (1 : ℝ) *
              Combinatorics.touchardBellPoly k (-(1 : ℝ))) = 3 / 2 ∧
      probCentralBellPoly Y μ 1 1 ≠
        ((2 : ℝ) ^ (1 : ℕ))⁻¹ *
          ∑ l ∈ Finset.range (1 + 1), ∑ k ∈ Finset.range (l + 1),
            ∑ j ∈ Finset.range (1 - l + 1),
              (-1 : ℝ) ^ l * ((1 : ℕ).choose l : ℝ) *
                ((1 - l).choose j : ℝ) * (Nat.stirlingSecond l k : ℝ) *
                (1 : ℝ) ^ (j + k) * Combinatorics.touchardBellPoly j (1 : ℝ) *
                Combinatorics.touchardBellPoly k (-(1 : ℝ)) := by
  let μ : Measure ℝ := (poissonMeasure 1).map (Nat.cast : ℕ → ℝ)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint : (0 : ℝ) ∈ interior (integrableExpSet (fun y : ℝ ↦ y) μ) := by
    dsimp [μ]
    rw [TauCeti.Probability.integrableExpSet_id_map_cast_poissonMeasure]
    simp
  have hnn : (1 : ℝ).toNNReal = 1 := by simp
  have hlaw : HasLaw (fun y : ℝ ↦ y)
      ((poissonMeasure (1 : ℝ).toNNReal).map (Nat.cast : ℕ → ℝ)) μ :=
    { aemeasurable := aemeasurable_id
      map_eq := by simp [μ, hnn] }
  have hval : probCentralBellPoly (fun y : ℝ ↦ y) μ 1 1 = 1 := by
    rw [probCentralBellPoly_poisson_one zero_lt_one hlaw 1, mul_one]
  have hprint : ((2 : ℝ) ^ (1 : ℕ))⁻¹ *
      (∑ l ∈ Finset.range (1 + 1), ∑ k ∈ Finset.range (l + 1),
        ∑ j ∈ Finset.range (1 - l + 1),
          (-1 : ℝ) ^ l * ((1 : ℕ).choose l : ℝ) *
            ((1 - l).choose j : ℝ) * (Nat.stirlingSecond l k : ℝ) *
            (1 : ℝ) ^ (j + k) * Combinatorics.touchardBellPoly j (1 : ℝ) *
            Combinatorics.touchardBellPoly k (-(1 : ℝ))) = 3 / 2 := by
    rw [printed_poisson_rhs_one]
    norm_num
  refine ⟨hprob, hint, hlaw, hval, hprint, ?_⟩
  rw [hval, hprint]
  norm_num

/-- Direct negation of the printed binomial Poisson formula on the canonical `poissonMeasure`
carrier. -/
theorem not_probCentralBellPoly_poisson_printed :
    ¬ (∀ (α : ℝ), 0 < α → ∀ (n : ℕ) (x : ℝ),
        probCentralBellPoly (fun y : ℝ ↦ y) ((poissonMeasure α.toNNReal).map (Nat.cast : ℕ → ℝ))
          n x =
        ((2 : ℝ) ^ n)⁻¹ *
          ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1),
            ∑ j ∈ Finset.range (n - l + 1),
              (-1 : ℝ) ^ l * (n.choose l : ℝ) *
                ((n - l).choose j : ℝ) * (Nat.stirlingSecond l k : ℝ) *
                α ^ (j + k) * Combinatorics.touchardBellPoly j x *
                Combinatorics.touchardBellPoly k (-x)) := by
  intro hall
  have h1 := hall 1 zero_lt_one 1 1
  have hnn : (1 : ℝ).toNNReal = 1 := by simp
  rw [hnn] at h1
  exact counterexample_probCentralBellPoly_poisson_printed.2.2.2.2.2 h1

end PoissonSpecialization

/-! ### Bernoulli specialization -/

section BernoulliSpecialization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a Bernoulli($p$) random variable taking values in $\{0, 1\}$, $E[Y^0] = 1$. -/
theorem moment_bernoulli_zero {p : I} {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) μ) :
    moment Y 0 μ = 1 := by
  rw [moment_eq_of_hasLaw hY, moment_def]
  simp only [Pi.pow_apply, pow_zero]
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp

/-- Positive-order moments of a Bernoulli($p$) random variable: for $n \ge 1$, $E[Y^n] = p$. -/
theorem moment_bernoulli_of_pos {p : I} {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) μ) {n : ℕ} (hn : 1 ≤ n) :
    moment Y n μ = (p : ℝ) := by
  rw [moment_eq_of_hasLaw hY, moment_def]
  simp only [Pi.pow_apply]
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp [zero_pow (Nat.ne_of_gt hn)]

/-- Incomplete-Bell specialization of $T^Y(2n, 2k)$ for a Bernoulli($p$) random variable:
$$T^Y(2n, 2k) = B_{2n, 2k}\!\left(p, 0, \left(\frac{1}{2}\right)^2 p, 0, \dots,
\left(\frac{1}{2}\right)^{2n - 2k} p\right).$$ -/
theorem probCentralFactorialSecond_two_mul_bernoulli_incompleteBellPoly {p : I} {Y : Ω → ℝ}
    {μ : Measure Ω} (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) μ) (n k : ℕ) :
    probCentralFactorialSecond Y μ (2 * n) (2 * k) =
      Combinatorics.incompleteBellPoly (2 * n) (2 * k)
        (fun m ↦ if m ≤ 2 * n - 2 * k + 1 ∧ Odd m then
          (1 / 2 : ℝ) ^ (m - 1) * (p : ℝ) else 0) := by
  rw [probCentralFactorialSecond_two_mul Y μ n k]
  refine Combinatorics.incompleteBellPoly_congr fun m hm1 _ ↦ ?_
  rw [moment_bernoulli_of_pos hY hm1]

/-- Scaling identity for `probCentralFactorialSecond` of a Bernoulli($p$) random variable:
$T^Y(n, k) = p^k T(n, k)$ for all $n, k \in \mathbb{N}$. -/
theorem probCentralFactorialSecond_bernoulli {p : I} {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) μ) (n k : ℕ) :
    probCentralFactorialSecond Y μ n k = (p : ℝ) ^ k * (centralFactorialSecond n k : ℝ) := by
  let μ₁ : Measure Unit := Measure.dirac ()
  rw [probCentralFactorialSecond_eq_incompleteBellPoly Y μ n k,
    ← probCentralFactorialSecond_const_one μ₁ n k,
    probCentralFactorialSecond_eq_incompleteBellPoly (fun _ : Unit ↦ (1 : ℝ)) μ₁ n k,
    ← Combinatorics.incompleteBellPoly_smul]
  refine Combinatorics.incompleteBellPoly_congr fun m hm1 _ ↦ ?_
  have hm_one : moment (fun _ : Unit ↦ (1 : ℝ)) m μ₁ = 1 := by simp [moment_def, μ₁]
  rw [moment_bernoulli_of_pos hY hm1, hm_one]
  ring

/-- Even-index Bernoulli specialization: $T^Y(2n, 2k) = p^{2k} T(2n, 2k)$. -/
theorem probCentralFactorialSecond_two_mul_bernoulli {p : I} {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) μ) (n k : ℕ) :
    probCentralFactorialSecond Y μ (2 * n) (2 * k) =
      (p : ℝ) ^ (2 * k) * (centralFactorialSecond (2 * n) (2 * k) : ℝ) :=
  probCentralFactorialSecond_bernoulli hY (2 * n) (2 * k)

end BernoulliSpecialization

/-! ### Number-level specializations, polynomial degree, and joint non-vacuity witnesses -/

section CorollariesAndWitnesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Degree-$3$ evaluation of `centralFactorial`: $x^{[3]} = x (x^2 - 1 / 4)$. -/
theorem centralFactorial_three {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    centralFactorial x 3 = x * (x ^ 2 - algebraMap ℚ R (1 / 4)) := by
  rw [centralFactorial_succ x 2, prod_range_succ, prod_range_one]
  have hq : algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 2) = algebraMap ℚ R (1 / 4) := by
    rw [← map_mul]
    norm_num
  push_cast
  calc
    x * ((x + algebraMap ℚ R (3 / 2) - 1) * (x + algebraMap ℚ R (3 / 2) - 2))
      = x * ((x + (algebraMap ℚ R (3 / 2) - algebraMap ℚ R 1)) *
          (x + (algebraMap ℚ R (3 / 2) - algebraMap ℚ R 2))) := by
        rw [map_one, map_ofNat]
        ring
    _ = x * ((x + algebraMap ℚ R (1 / 2)) * (x - algebraMap ℚ R (1 / 2))) := by
        rw [← map_sub, ← map_sub, show (3 / 2 : ℚ) - 1 = 1 / 2 by norm_num,
          show (3 / 2 : ℚ) - 2 = -(1 / 2) by norm_num, map_neg, sub_eq_add_neg]
    _ = x * (x ^ 2 - algebraMap ℚ R (1 / 4)) := by
        linear_combination -x * hq

/-- Entire real exponential generating function of the classical central Bell numbers $B_n^{(c)}$:
$\sum_{n=0}^{\infty} B_n^{(c)} \frac{t^n}{n!} = \exp(e^{t / 2} - e^{-t / 2})$. -/
theorem hasSum_centralBellNumber_div_factorial (t : ℝ) :
    HasSum (fun n : ℕ ↦ centralBellNumber ℝ n * t ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp (t / 2) - Real.exp (-t / 2))) := by
  simpa [centralBellNumber_def] using hasSum_centralBellPoly_div_factorial 1 t

/-- Convergent exponential generating function of `probCentralBellNumber`:
$\sum_{n=0}^{\infty} B_n^{(c, Y)} \frac{t^n}{n!} = \exp(E[e^{t Y / 2}] - E[e^{-t Y / 2}])$ for
$|t| < 2r$. -/
theorem hasSum_probCentralBellNumber_div_factorial (Y : Ω → ℝ) (μ : Measure Ω)
    {r t : ℝ} (hr : 0 < r) (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) (ht : |t| < 2 * r) :
    HasSum (fun n : ℕ ↦ probCentralBellNumber Y μ n * t ^ n / (n.factorial : ℝ))
      (Real.exp (mgf Y μ (t / 2) - mgf Y μ (-t / 2))) := by
  simpa [probCentralBellNumber_def] using hasSum_probCentralBellPoly_div_factorial Y μ 1 hr hY ht

/-- Explicit expansion of `probCentralFubiniNumber` in terms of `probCentralFactorialSecond`:
$F_n^{(c, Y)} = \sum_{k=0}^{n} k!\, T^Y(n, k)$. -/
theorem probCentralFubiniNumber_eq_sum_probCentralFactorialSecond (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) :
    probCentralFubiniNumber Y μ n =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ) * probCentralFactorialSecond Y μ n k := by
  simpa [probCentralFubiniNumber_def] using
    probCentralFubiniPoly_eq_sum_probCentralFactorialSecond Y μ n 1

/-- Explicit expansion of `probCentralFubiniNumber` in terms of `probStirlingSecond`. -/
theorem probCentralFubiniNumber_eq_sum_probStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) :
    probCentralFubiniNumber Y μ n =
      (1 / 2 : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.Icc (k - j) (n - j),
            (-1 : ℝ) ^ ((n : ℤ) - (i : ℤ) - (j : ℤ)) * (k.factorial : ℝ) *
              probStirlingSecond Y μ i (k - j) * probStirlingSecond Y μ (n - i) j *
              (n.choose i : ℝ) := by
  simpa [probCentralFubiniNumber_def] using
    probCentralFubiniPoly_eq_sum_probStirlingSecond Y μ n 1

/-- Local convergent exponential generating function of `probCentralFubiniNumber` around $t = 0$. -/
theorem exists_hasSum_probCentralFubiniNumber_div_factorial (Y : Ω → ℝ) (μ : Measure Ω)
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probCentralFubiniNumber Y μ n * t ^ n / (n.factorial : ℝ))
        ((1 - (mgf Y μ (t / 2) - mgf Y μ (-t / 2)))⁻¹) := by
  simpa [probCentralFubiniNumber_def] using
    exists_hasSum_probCentralFubiniPoly_div_factorial Y μ hY 1

/-- The polynomial degree of `probCentralBellPolynomial Y μ n` is at most $n$. -/
theorem natDegree_probCentralBellPolynomial_le (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    (probCentralBellPolynomial Y μ n).natDegree ≤ n := by
  rw [probCentralBellPolynomial_def]
  refine (Polynomial.natDegree_sum_le (range (n + 1)) _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun k hk ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

/-- Whenever $E[Y] \ne 0$, `probCentralBellPolynomial Y μ n` has exact degree $n$. -/
theorem natDegree_probCentralBellPolynomial_eq (Y : Ω → ℝ) (μ : Measure Ω)
    (hmean : moment Y 1 μ ≠ 0) (n : ℕ) :
    (probCentralBellPolynomial Y μ n).natDegree = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [probCentralBellPolynomial_def]
  · refine le_antisymm (natDegree_probCentralBellPolynomial_le Y μ n)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_probCentralBellPolynomial, probCentralFactorialSecond_self]
    exact pow_ne_zero n hmean

/-- Joint non-vacuity witness on an infinite i.i.d. product of Poisson($1$) laws, simultaneously
satisfying `[IsProbabilityMeasure μ]`, `Set.Ioo (-1) 1 ⊆ integrableExpSet Y μ`,
`0 ∈ interior (integrableExpSet Y μ)`, `iIndepFun Y_seq μ`, `∀ j, IdentDistrib (Y_seq j) Y μ μ`,
`HasLaw Y ((poissonMeasure 1).map Nat.cast) μ`, and `moment Y 1 μ = 1 ≠ 0`. -/
theorem exists_iid_poisson_witness :
    ∃ (μ : Measure (ℕ → ℕ)) (Y : (ℕ → ℕ) → ℝ) (Y_seq : ℕ → (ℕ → ℕ) → ℝ),
      IsProbabilityMeasure μ ∧
      Set.Ioo (-1 : ℝ) 1 ⊆ integrableExpSet Y μ ∧
      (0 : ℝ) ∈ interior (integrableExpSet Y μ) ∧
      iIndepFun Y_seq μ ∧
      (∀ j : ℕ, IdentDistrib (Y_seq j) Y μ μ) ∧
      HasLaw Y ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) μ ∧
      moment Y 1 μ = 1 ∧
      probCentralBellPoly Y μ 1 1 = 1 := by
  let P : ℕ → Measure ℕ := fun _ ↦ poissonMeasure 1
  let μ : Measure (ℕ → ℕ) := Measure.infinitePi P
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let Y_seq : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
  let Y : (ℕ → ℕ) → ℝ := Y_seq 0
  have hmc : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  have hindep : iIndepFun Y_seq μ :=
    iIndepFun_infinitePi (P := P) (X := fun _ (k : ℕ) ↦ (k : ℝ)) (fun _ ↦ hmc)
  have hmap : ∀ j : ℕ, μ.map (Y_seq j) = (poissonMeasure 1).map (Nat.cast : ℕ → ℝ) := fun j ↦ by
    have hcomp : Y_seq j = (Nat.cast : ℕ → ℝ) ∘ (fun ω : ℕ → ℕ ↦ ω j) := rfl
    rw [hcomp, ← Measure.map_map hmc (measurable_pi_apply j), Measure.infinitePi_map_eval P j]
  have hmeas : ∀ j : ℕ, Measurable (Y_seq j) :=
    fun j ↦ hmc.comp (measurable_pi_apply j)
  have hident : ∀ j : ℕ, IdentDistrib (Y_seq j) Y μ μ := fun j ↦
    { aemeasurable_fst := (hmeas j).aemeasurable
      aemeasurable_snd := (hmeas 0).aemeasurable
      map_eq := by rw [hmap j, hmap 0] }
  have hlaw : HasLaw Y ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) μ :=
    { aemeasurable := (hmeas 0).aemeasurable
      map_eq := hmap 0 }
  have hexp_univ : integrableExpSet Y μ = Set.univ := by
    rw [integrableExpSet_eq_of_hasLaw hlaw]
    exact TauCeti.Probability.integrableExpSet_id_map_cast_poissonMeasure 1
  have hIoo : Set.Ioo (-1 : ℝ) 1 ⊆ integrableExpSet Y μ := by
    rw [hexp_univ]
    exact Set.subset_univ _
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet Y μ) := by
    rw [hexp_univ]
    simp
  have hlaw1 : HasLaw Y ((poissonMeasure (1 : ℝ).toNNReal).map (Nat.cast : ℕ → ℝ)) μ := by
    have hnn : (1 : ℝ).toNNReal = 1 := by simp
    rwa [hnn]
  have hmom1 : moment Y 1 μ = 1 := by
    rw [moment_poisson zero_le_one hlaw1 1, Combinatorics.touchardBellPoly_def,
      sum_range_succ, sum_range_one]
    simp [Nat.stirlingSecond_self]
  have hbell1 : probCentralBellPoly Y μ 1 1 = 1 := by
    rw [probCentralBellPoly_poisson_one zero_lt_one hlaw1 1, mul_one]
  exact ⟨μ, Y, Y_seq, hμ_prob, hIoo, h0_int, hindep, hident, hlaw, hmom1, hbell1⟩

end CorollariesAndWitnesses

end Papers.arxiv_2403_00468
