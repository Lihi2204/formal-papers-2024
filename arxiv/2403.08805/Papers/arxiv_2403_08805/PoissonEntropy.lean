module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Braiman, Anatoliy Malyarenko,
   Yuliya Mishura, Yevheniia Anastasiia Rudyk, "Properties of Shannon and R\'{e}nyi entropies of
   the Poisson distribution as the functions of intensity parameter", arXiv:2403.08805 (v1),
   https://arxiv.org/abs/2403.08805. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poisson Shannon and Rényi Entropies (`arXiv:2403.08805`)

Formalization of the Poisson distribution weights, `PMF ℕ` representation, Shannon entropy,
Rényi entropy, auxiliary power-sum function `ψ(α, λ)`, derivative remainder `R(α, λ)`, bridges
to `ProbabilityTheory.poissonMeasure`, `InformationTheory.shannonEntropy`,
`InformationTheory.pmfShannonEntropy`, and `InformationTheory.pmfRenyiEntropy`, and the
`α → 1` limit `H_R^α(λ) → H_S(λ)`, following
`Poisson.tex` (`arXiv:2403.08805v1`).

## Main declarations

- `Papers.arxiv_2403_08805.poissonWeight`, `Papers.arxiv_2403_08805.poissonWeight_def`,
  `Papers.arxiv_2403_08805.poissonWeight_zero_nat`,
  `Papers.arxiv_2403_08805.poissonWeight_pos`,
  `Papers.arxiv_2403_08805.poissonWeight_nonneg`,
  `Papers.arxiv_2403_08805.poissonWeight_lt_one`,
  `Papers.arxiv_2403_08805.poissonWeight_succ`,
  `Papers.arxiv_2403_08805.hasSum_poissonWeight`,
  `Papers.arxiv_2403_08805.summable_poissonWeight`,
  `Papers.arxiv_2403_08805.tendsto_poissonWeight_zero`,
  `Papers.arxiv_2403_08805.tsum_nat_mul_poissonWeight`.
- `Papers.arxiv_2403_08805.poissonPMF`, `Papers.arxiv_2403_08805.poissonPMF_def`,
  `Papers.arxiv_2403_08805.poissonPMF_apply`,
  `Papers.arxiv_2403_08805.toReal_poissonPMF`,
  `Papers.arxiv_2403_08805.toMeasure_poissonPMF`.
- `Papers.arxiv_2403_08805.summable_poly_mul_poissonWeight_rpow`,
  `Papers.arxiv_2403_08805.summable_rpow_div_factorial`.
- `Papers.arxiv_2403_08805.poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.poissonShannonEntropy_def`,
  `Papers.arxiv_2403_08805.summable_pow_mul_log_factorial_div_factorial`,
  `Papers.arxiv_2403_08805.poissonShannonEntropy_eq_neg_mul_log_div`,
  `Papers.arxiv_2403_08805.poissonShannonEntropy_eq_tsum_negMulLog`,
  `Papers.arxiv_2403_08805.poissonShannonEntropy_pos`,
  `Papers.arxiv_2403_08805.pmfShannonEntropy_poissonPMF`,
  `Papers.arxiv_2403_08805.shannonEntropy_poissonMeasure`.
- `Papers.arxiv_2403_08805.poissonPsi`, `Papers.arxiv_2403_08805.poissonPsi_def`,
  `Papers.arxiv_2403_08805.poissonPsi_eq_tsum_rpow`,
  `Papers.arxiv_2403_08805.poissonPsi_pos`, `Papers.arxiv_2403_08805.poissonPsi_one`,
  `Papers.arxiv_2403_08805.poissonPsi_lt_one_of_one_lt`,
  `Papers.arxiv_2403_08805.one_lt_poissonPsi_of_lt_one`.
- `Papers.arxiv_2403_08805.poissonRenyiEntropy`,
  `Papers.arxiv_2403_08805.poissonRenyiEntropy_def`,
  `Papers.arxiv_2403_08805.poissonRenyiEntropy_pos`,
  `Papers.arxiv_2403_08805.pmfRenyiEntropy_poissonPMF`,
  `Papers.arxiv_2403_08805.tendsto_poissonRenyiEntropy_one`,
  `Papers.arxiv_2403_08805.tendsto_pmfRenyiEntropy_poissonPMF_one`.
- `Papers.arxiv_2403_08805.poissonRemainder`,
  `Papers.arxiv_2403_08805.poissonRemainder_def`,
  `Papers.arxiv_2403_08805.summable_poissonRemainder`,
  `Papers.arxiv_2403_08805.poissonRemainder_eq_mul_tsum`,
  `Papers.arxiv_2403_08805.exists_poissonEntropy_witness`.

## Source correspondence

In `Poisson.tex` (`arXiv:2403.08805v1`):
- Section 2 (Poisson weights): `poissonWeight`, `poissonWeight_def`, `poissonWeight_zero_nat`,
  `poissonWeight_pos`, `poissonWeight_nonneg`, `poissonWeight_lt_one`, `poissonWeight_succ`,
  `hasSum_poissonWeight`, `summable_poissonWeight`, `tendsto_poissonWeight_zero`,
  `tsum_nat_mul_poissonWeight`, `poissonPMF`, `poissonPMF_def`, `poissonPMF_apply`,
  `toReal_poissonPMF`, `toMeasure_poissonPMF`.
- Section 2 (`\eqref{entr1}`): `poissonShannonEntropy`, `poissonShannonEntropy_def`,
  `summable_pow_mul_log_factorial_div_factorial`, `poissonShannonEntropy_eq_neg_mul_log_div`,
  `poissonShannonEntropy_eq_tsum_negMulLog`, `poissonShannonEntropy_pos`,
  `pmfShannonEntropy_poissonPMF`, `shannonEntropy_poissonMeasure`.
- Section 3 (`\eqref{rpoi}`, `\eqref{psi}`, `\alpha \to 1` limit): `poissonPsi`,
  `poissonPsi_def`, `poissonPsi_eq_tsum_rpow`, `poissonPsi_pos`, `poissonPsi_one`,
  `poissonPsi_lt_one_of_one_lt`, `one_lt_poissonPsi_of_lt_one`, `poissonRenyiEntropy`,
  `poissonRenyiEntropy_def`, `poissonRenyiEntropy_pos`, `pmfRenyiEntropy_poissonPMF`,
  `tendsto_poissonRenyiEntropy_one`, `tendsto_pmfRenyiEntropy_poissonPMF_one`.
- Section 4 (derivative remainder `R(α, λ)`): `poissonRemainder`, `poissonRemainder_def`,
  `summable_poissonRemainder`, `poissonRemainder_eq_mul_tsum`.
- Concrete non-vacuity witness: `exists_poissonEntropy_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08805

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory

/-! ### Poisson weights and probability mass function -/

/-- Pointwise Poisson probability weight `exp (-lam) * lam ^ k / k!`. -/
def poissonWeight (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `poissonWeight`. -/
lemma poissonWeight_def (lam : ℝ) (k : ℕ) :
    poissonWeight lam k = Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) := rfl

/-- At `k = 0`, `poissonWeight lam 0 = Real.exp (-lam)`. -/
@[simp, grind =]
theorem poissonWeight_zero_nat (lam : ℝ) :
    poissonWeight lam 0 = Real.exp (-lam) := by
  simp [poissonWeight_def]

/-- For strictly positive intensity `0 < lam`, every Poisson weight is strictly positive. -/
theorem poissonWeight_pos (lam : ℝ) (hlam : 0 < lam) (k : ℕ) :
    0 < poissonWeight lam k := by
  rw [poissonWeight_def]
  positivity

/-- For nonnegative intensity `0 ≤ lam`, every Poisson weight is nonnegative. -/
theorem poissonWeight_nonneg (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ poissonWeight lam k := by
  rw [poissonWeight_def]
  positivity

/-- Recurrence relation `poissonWeight lam (k + 1) = (lam / (k + 1)) * poissonWeight lam k`. -/
theorem poissonWeight_succ (lam : ℝ) (k : ℕ) :
    poissonWeight lam (k + 1) = (lam / (k + 1 : ℝ)) * poissonWeight lam k := by
  rw [poissonWeight_def, poissonWeight_def, Nat.factorial_succ]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp
  ring

/-- For `0 ≤ lam`, the Poisson weights have sum `1`. -/
theorem hasSum_poissonWeight (lam : ℝ) (hlam : 0 ≤ lam) :
    HasSum (poissonWeight lam) 1 := by
  lift lam to ℝ≥0 using hlam
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (lam : ℝ)).mul_left (Real.exp (-(lam : ℝ)))
  have hfn : (fun n : ℕ ↦ Real.exp (-(lam : ℝ)) * ((lam : ℝ) ^ n / (n.factorial : ℝ))) =
      poissonWeight (lam : ℝ) := by
    ext n
    rw [poissonWeight_def, mul_div_assoc]
  rw [hfn] at hexp
  simp only [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp
  exact hexp

/-- For `0 ≤ lam`, the sequence `poissonWeight lam` is summable. -/
theorem summable_poissonWeight (lam : ℝ) (hlam : 0 ≤ lam) :
    Summable (poissonWeight lam) :=
  (hasSum_poissonWeight lam hlam).summable

/-- For strictly positive intensity `0 < lam`, every Poisson weight is strictly less than `1`. -/
theorem poissonWeight_lt_one (lam : ℝ) (hlam : 0 < lam) (k : ℕ) :
    poissonWeight lam k < 1 := by
  have hsum := summable_poissonWeight lam hlam.le
  have hle : ({k, k + 1} : Finset ℕ).sum (poissonWeight lam) ≤ ∑' n, poissonWeight lam n :=
    hsum.sum_le_tsum {k, k + 1} fun n _ ↦ poissonWeight_nonneg lam hlam.le n
  rw [Finset.sum_pair (by omega), (hasSum_poissonWeight lam hlam.le).tsum_eq] at hle
  linarith [poissonWeight_pos lam hlam (k + 1)]

/-- For `0 ≤ lam`, `poissonWeight lam k` tends to `0` as `k → ∞`. -/
theorem tendsto_poissonWeight_zero (lam : ℝ) (hlam : 0 ≤ lam) :
    Tendsto (poissonWeight lam) atTop (𝓝 0) :=
  (summable_poissonWeight lam hlam).tendsto_atTop_zero

/-- Poisson probability mass function on `ℕ` with rate `lam : ℝ≥0`. -/
def poissonPMF (lam : ℝ≥0) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (poissonWeight (lam : ℝ) k),
    CompleteLattice.summable.hasSum_iff.2 <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ poissonWeight_nonneg lam lam.coe_nonneg k)
        (summable_poissonWeight lam lam.coe_nonneg),
        (hasSum_poissonWeight lam lam.coe_nonneg).tsum_eq, ENNReal.ofReal_one]⟩

/-- Definitional unfolding of `poissonPMF`. -/
lemma poissonPMF_def (lam : ℝ≥0) :
    (poissonPMF lam : ℕ → ℝ≥0∞) = fun k ↦ ENNReal.ofReal (poissonWeight (lam : ℝ) k) := rfl

/-- Pointwise evaluation of `poissonPMF lam` at `k : ℕ`. -/
@[simp, grind =]
theorem poissonPMF_apply (lam : ℝ≥0) (k : ℕ) :
    poissonPMF lam k = ENNReal.ofReal (poissonWeight (lam : ℝ) k) := rfl

/-- Real-valued mass `(poissonPMF lam k).toReal` equals `poissonWeight (lam : ℝ) k`. -/
theorem toReal_poissonPMF (lam : ℝ≥0) (k : ℕ) :
    (poissonPMF lam k).toReal = poissonWeight (lam : ℝ) k := by
  rw [poissonPMF_apply, ENNReal.toReal_ofReal (poissonWeight_nonneg lam lam.coe_nonneg k)]

/-- Converting `poissonPMF lam` to a measure recovers `ProbabilityTheory.poissonMeasure lam`. -/
theorem toMeasure_poissonPMF (lam : ℝ≥0) :
    (poissonPMF lam).toMeasure = poissonMeasure lam := by
  ext s hs
  rw [(poissonPMF lam).toMeasure_apply hs, poissonMeasure, Measure.sum_apply _ hs]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ s <;>
    simp [poissonPMF_apply, poissonWeight_def, hk, Measure.dirac_apply' _ hs]

/-! ### Summability of weighted Poisson power series -/

private lemma poissonWeight_rpow_eq {α lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (poissonWeight lam k) ^ α =
      Real.exp (-α * lam) * (lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α) := by
  rw [poissonWeight_def,
    Real.div_rpow (mul_nonneg (Real.exp_pos _).le (pow_nonneg hlam.le k)) (Nat.cast_nonneg _),
    Real.mul_rpow (Real.exp_pos _).le (pow_nonneg hlam.le k),
    ← Real.exp_mul, ← Real.rpow_natCast lam k, ← Real.rpow_mul hlam.le,
    show -lam * α = -α * lam by ring, mul_comm (k : ℝ) α, mul_div_assoc]

/-- For `α > 0`, `lam > 0`, and `d : ℕ`, `(k : ℝ) ^ d * (poissonWeight lam k) ^ α` is
summable over `k : ℕ`. -/
theorem summable_poly_mul_poissonWeight_rpow (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 < lam)
    (d : ℕ) : Summable (fun k : ℕ ↦ (k : ℝ) ^ d * (poissonWeight lam k) ^ α) := by
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact (mul_pos (pow_pos hk0 d) (Real.rpow_pos_of_pos (poissonWeight_pos lam hlam k) α)).ne'
  · have hlim : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ d * (lam / ((k : ℝ) + 1)) ^ α)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ d) atTop (𝓝 ((1 + (0 : ℝ)) ^ d)) :=
        (tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat).pow d
      have h2 : Tendsto (fun k : ℕ ↦ lam / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul lam
      have h3 : Tendsto (fun k : ℕ ↦ (lam / ((k : ℝ) + 1)) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
        ((Real.continuous_rpow_const hα.le).tendsto 0).comp h2
      simpa [Real.zero_rpow hα.ne'] using h1.mul h3
    refine hlim.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfk : 0 ≤ (k : ℝ) ^ d * (poissonWeight lam k) ^ α :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg k) d)
        (Real.rpow_nonneg (poissonWeight_nonneg lam hlam.le k) α)
    have hfk1 : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ d * (poissonWeight lam (k + 1)) ^ α :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (k + 1)) d)
        (Real.rpow_nonneg (poissonWeight_nonneg lam hlam.le (k + 1)) α)
    dsimp only
    rw [Real.norm_of_nonneg hfk1, Real.norm_of_nonneg hfk, poissonWeight_succ lam k,
      Real.mul_rpow (div_nonneg hlam.le hk1.le) (poissonWeight_nonneg lam hlam.le k)]
    have hpw : (poissonWeight lam k) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (poissonWeight_pos lam hlam k) α).ne'
    have hdiv : ((k + 1 : ℕ) : ℝ) ^ d / (k : ℝ) ^ d = (1 + (k : ℝ)⁻¹) ^ d := by
      rw [Nat.cast_add, Nat.cast_one, ← div_pow, add_div, div_self hk0, one_div]
    symm
    calc
      ((k + 1 : ℕ) : ℝ) ^ d * ((lam / ((k : ℝ) + 1)) ^ α * (poissonWeight lam k) ^ α) /
          ((k : ℝ) ^ d * (poissonWeight lam k) ^ α)
        = (((k + 1 : ℕ) : ℝ) ^ d / (k : ℝ) ^ d) * (lam / ((k : ℝ) + 1)) ^ α *
            ((poissonWeight lam k) ^ α / (poissonWeight lam k) ^ α) := by ring
      _ = (1 + (k : ℝ)⁻¹) ^ d * (lam / ((k : ℝ) + 1)) ^ α := by
          rw [hdiv, div_self hpw, mul_one]

/-- For `α > 0`, `lam > 0`, and `d : ℕ`, `(k : ℝ) ^ d * lam ^ (α * k) / (k!) ^ α` is
summable over `k : ℕ`. -/
theorem summable_rpow_div_factorial (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 < lam) (d : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ d * lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α) := by
  have hfn : (fun k : ℕ ↦ (k : ℝ) ^ d * lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α) =
      fun k : ℕ ↦ Real.exp (α * lam) * ((k : ℝ) ^ d * (poissonWeight lam k) ^ α) := by
    ext k
    rw [poissonWeight_rpow_eq hlam k]
    calc
      (k : ℝ) ^ d * lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α
        = (Real.exp (α * lam) * Real.exp (-(α * lam))) *
            ((k : ℝ) ^ d * (lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_div_assoc]
      _ = Real.exp (α * lam) *
            ((k : ℝ) ^ d *
              (Real.exp (-α * lam) * (lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α))) := by
          rw [neg_mul]; ring
  rw [hfn]
  exact (summable_poly_mul_poissonWeight_rpow α hα lam hlam d).mul_left (Real.exp (α * lam))

/-- First moment identity `∑' k : ℕ, (k : ℝ) * poissonWeight lam k = lam` for `0 ≤ lam`. -/
theorem tsum_nat_mul_poissonWeight (lam : ℝ) (hlam : 0 ≤ lam) :
    ∑' k : ℕ, (k : ℝ) * poissonWeight lam k = lam := by
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) * poissonWeight lam k) := by
    rcases eq_or_lt_of_le hlam with rfl | hpos
    · have hzero : (fun k : ℕ ↦ (k : ℝ) * poissonWeight 0 k) = 0 := by
        ext k
        cases k <;> simp [poissonWeight_def]
      rw [hzero]
      exact summable_zero
    · simpa using summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hpos 1
  rw [hsum.tsum_eq_zero_add]
  have hshift : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * poissonWeight lam (k + 1) =
      lam * poissonWeight lam k := by
    intro k
    rw [poissonWeight_succ lam k, Nat.cast_add, Nat.cast_one]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  simp_rw [hshift]
  rw [Nat.cast_zero, zero_mul, zero_add, tsum_mul_left,
    (hasSum_poissonWeight lam hlam).tsum_eq, mul_one]

/-! ### Shannon entropy of the Poisson distribution -/

private lemma log_factorial_le_sq (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (sub_le_self _ zero_le_one)
    calc
      Real.log (k.factorial : ℝ) ≤ Real.log ((k : ℝ) ^ k) := by
        refine Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) ?_
        exact_mod_cast Nat.factorial_le_pow k
      _ = (k : ℝ) * Real.log (k : ℝ) := Real.log_pow (k : ℝ) k
      _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hlog_le hk_pos.le
      _ = (k : ℝ) ^ 2 := (sq (k : ℝ)).symm

/-- Shannon entropy `H_S(lam)` of the Poisson distribution with intensity `lam`. -/
def poissonShannonEntropy (lam : ℝ) : ℝ :=
  lam - lam * Real.log lam +
    Real.exp (-lam) * ∑' k : ℕ, lam ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ)

/-- Definitional unfolding of `poissonShannonEntropy`. -/
lemma poissonShannonEntropy_def (lam : ℝ) :
    poissonShannonEntropy lam = lam - lam * Real.log lam +
      Real.exp (-lam) * ∑' k : ℕ, lam ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ) :=
  rfl

/-- For `0 ≤ lam`, `lam ^ k * Real.log (k!) / k!` is summable over `k : ℕ`. -/
theorem summable_pow_mul_log_factorial_div_factorial (lam : ℝ) (hlam : 0 ≤ lam) :
    Summable (fun k : ℕ ↦ lam ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ)) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have hzero : (fun k : ℕ ↦ (0 : ℝ) ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ)) =
        0 := by
      ext k
      cases k <;> simp
    rw [hzero]
    exact summable_zero
  · have hmaj := summable_rpow_div_factorial 1 zero_lt_one lam hpos 2
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hmaj
    · exact div_nonneg
        (mul_nonneg (pow_nonneg hpos.le k) (Real.log_natCast_nonneg k.factorial))
        (Nat.cast_nonneg k.factorial)
    · simp only [one_mul, Real.rpow_natCast, Real.rpow_one]
      rw [mul_comm ((k : ℝ) ^ 2) (lam ^ k)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_factorial_le_sq k) (pow_nonneg hpos.le k))
        (Nat.cast_nonneg k.factorial)

/-- Equation `(\ref{entr1})` form of `poissonShannonEntropy` for `0 < lam`. -/
theorem poissonShannonEntropy_eq_neg_mul_log_div (lam : ℝ) (hlam : 0 < lam) :
    poissonShannonEntropy lam = -lam * Real.log (lam / Real.exp 1) +
      Real.exp (-lam) *
        ∑' k : ℕ,
          if k < 2 then 0 else lam ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ) := by
  rw [poissonShannonEntropy_def]
  have hlog : Real.log (lam / Real.exp 1) = Real.log lam - 1 := by
    rw [Real.log_div hlam.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have htsum : (∑' k : ℕ, lam ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ)) =
      ∑' k : ℕ,
        if k < 2 then 0 else lam ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ) := by
    refine tsum_congr fun k ↦ ?_
    rcases lt_or_ge k 2 with hk | hk
    · interval_cases k <;> simp [hk]
    · have hnot : ¬ (k < 2) := not_lt.mpr hk
      simp [hnot]
  rw [hlog, htsum]
  ring

private lemma log_poissonWeight_eq {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Real.log (poissonWeight lam k) =
      -lam + (k : ℝ) * Real.log lam - Real.log (k.factorial : ℝ) := by
  rw [poissonWeight_def,
    Real.log_div (mul_pos (Real.exp_pos _) (pow_pos hlam k)).ne'
      (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
    Real.log_mul (Real.exp_pos _).ne' (pow_pos hlam k).ne', Real.log_exp, Real.log_pow]

private lemma summable_negMulLog_poissonWeight (lam : ℝ) (hlam : 0 < lam) :
    Summable (fun k : ℕ ↦ -(poissonWeight lam k * Real.log (poissonWeight lam k))) := by
  have h1 := (summable_poissonWeight lam hlam.le).mul_left lam
  have h2 : Summable (fun k : ℕ ↦ (Real.log lam) * ((k : ℝ) * poissonWeight lam k)) := by
    simpa using (summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hlam 1).mul_left
      (Real.log lam)
  have h3 := (summable_pow_mul_log_factorial_div_factorial lam hlam.le).mul_left (Real.exp (-lam))
  refine ((h1.sub h2).add h3).congr fun k ↦ ?_
  rw [log_poissonWeight_eq hlam k, poissonWeight_def]
  ring

/-- Series representation of `poissonShannonEntropy lam` as `∑' k, -p_k log p_k` for `0 < lam`. -/
theorem poissonShannonEntropy_eq_tsum_negMulLog (lam : ℝ) (hlam : 0 < lam) :
    poissonShannonEntropy lam =
      ∑' k : ℕ, -(poissonWeight lam k * Real.log (poissonWeight lam k)) := by
  have h1 := (summable_poissonWeight lam hlam.le).mul_left lam
  have h2 : Summable (fun k : ℕ ↦ (Real.log lam) * ((k : ℝ) * poissonWeight lam k)) := by
    simpa using (summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hlam 1).mul_left
      (Real.log lam)
  have h3 := (summable_pow_mul_log_factorial_div_factorial lam hlam.le).mul_left (Real.exp (-lam))
  have hpoint : (fun k : ℕ ↦ -(poissonWeight lam k * Real.log (poissonWeight lam k))) =
      fun k : ℕ ↦ lam * poissonWeight lam k -
        (Real.log lam) * ((k : ℝ) * poissonWeight lam k) +
        Real.exp (-lam) * (lam ^ k * Real.log (k.factorial : ℝ) / (k.factorial : ℝ)) := by
    ext k
    rw [log_poissonWeight_eq hlam k, poissonWeight_def]
    ring
  rw [hpoint, Summable.tsum_add (h1.sub h2) h3, Summable.tsum_sub h1 h2,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    (hasSum_poissonWeight lam hlam.le).tsum_eq, tsum_nat_mul_poissonWeight lam hlam.le,
    poissonShannonEntropy_def]
  ring

/-- For strictly positive intensity `0 < lam`, `poissonShannonEntropy lam` is strictly
positive. -/
theorem poissonShannonEntropy_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < poissonShannonEntropy lam := by
  rw [poissonShannonEntropy_eq_tsum_negMulLog lam hlam]
  refine (summable_negMulLog_poissonWeight lam hlam).tsum_pos (fun k ↦ ?_) 0 ?_
  · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (poissonWeight_nonneg lam hlam.le k)
      (Real.log_nonpos (poissonWeight_nonneg lam hlam.le k)
        (poissonWeight_lt_one lam hlam k).le))
  · exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (poissonWeight_pos lam hlam 0)
      (Real.log_neg (poissonWeight_pos lam hlam 0)
        (poissonWeight_lt_one lam hlam 0)))

/-- Bridge between `InformationTheory.pmfShannonEntropy (poissonPMF lam)` and
`poissonShannonEntropy lam` for `0 < lam`. -/
theorem pmfShannonEntropy_poissonPMF (lam : ℝ≥0) (hlam : 0 < lam) :
    pmfShannonEntropy (poissonPMF lam) = ENNReal.ofReal (poissonShannonEntropy lam) := by
  have hlam_r : (0 : ℝ) < lam := hlam
  rw [pmfShannonEntropy_def]
  have hcongr : (fun k : ℕ ↦ ENNReal.ofReal (-(poissonPMF lam k).toReal *
      Real.log (poissonPMF lam k).toReal)) =
      fun k : ℕ ↦ ENNReal.ofReal (-(poissonWeight lam k * Real.log (poissonWeight lam k))) := by
    ext k
    rw [toReal_poissonPMF lam k, neg_mul]
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ ?_)
    (summable_negMulLog_poissonWeight lam hlam_r),
    ← poissonShannonEntropy_eq_tsum_negMulLog lam hlam_r]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (poissonWeight_nonneg lam lam.coe_nonneg k)
    (Real.log_nonpos (poissonWeight_nonneg lam lam.coe_nonneg k)
      (poissonWeight_lt_one lam hlam_r k).le))

/-- Bridge between `InformationTheory.shannonEntropy (poissonMeasure lam)` and
`poissonShannonEntropy lam` for `0 < lam`. -/
theorem shannonEntropy_poissonMeasure (lam : ℝ≥0) (hlam : 0 < lam) :
    shannonEntropy (poissonMeasure lam) = ENNReal.ofReal (poissonShannonEntropy lam) := by
  rw [← toMeasure_poissonPMF lam, shannonEntropy_toMeasure, pmfShannonEntropy_poissonPMF lam hlam]

/-! ### Auxiliary function `ψ(α, λ)` and Rényi entropy -/

/-- Auxiliary function `ψ(α, lam) = exp (-α * lam) * ∑' k, lam ^ (α * k) / (k!) ^ α`. -/
def poissonPsi (α lam : ℝ) : ℝ :=
  Real.exp (-α * lam) * ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α

/-- Definitional unfolding of `poissonPsi`. -/
lemma poissonPsi_def (α lam : ℝ) :
    poissonPsi α lam =
      Real.exp (-α * lam) * ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α :=
  rfl

/-- For `0 < α` and `0 < lam`, `poissonPsi α lam = ∑' k, (poissonWeight lam k) ^ α`. -/
theorem poissonPsi_eq_tsum_rpow (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 < lam) :
    poissonPsi α lam = ∑' k : ℕ, (poissonWeight lam k) ^ α := by
  have hsum : Summable (fun k : ℕ ↦ lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α) := by
    simpa using summable_rpow_div_factorial α hα lam hlam 0
  rw [poissonPsi_def, ← hsum.tsum_mul_left (Real.exp (-α * lam))]
  exact tsum_congr fun k ↦ (poissonWeight_rpow_eq hlam k).symm

/-- For `0 < α` and `0 < lam`, `0 < poissonPsi α lam`. -/
theorem poissonPsi_pos (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 < lam) :
    0 < poissonPsi α lam := by
  rw [poissonPsi_eq_tsum_rpow α hα lam hlam]
  have hsum : Summable (fun k : ℕ ↦ (poissonWeight lam k) ^ α) := by
    simpa using summable_poly_mul_poissonWeight_rpow α hα lam hlam 0
  exact hsum.tsum_pos
    (fun k ↦ Real.rpow_nonneg (poissonWeight_nonneg lam hlam.le k) α)
    0 (Real.rpow_pos_of_pos (poissonWeight_pos lam hlam 0) α)

/-- At `α = 1`, `poissonPsi 1 lam = 1` for `0 < lam`. -/
theorem poissonPsi_one (lam : ℝ) (hlam : 0 < lam) :
    poissonPsi 1 lam = 1 := by
  rw [poissonPsi_eq_tsum_rpow 1 zero_lt_one lam hlam]
  simp [(hasSum_poissonWeight lam hlam.le).tsum_eq]

/-- For `1 < α` and `0 < lam`, `poissonPsi α lam < 1`. -/
theorem poissonPsi_lt_one_of_one_lt (α : ℝ) (hα : 1 < α) (lam : ℝ) (hlam : 0 < lam) :
    poissonPsi α lam < 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [poissonPsi_eq_tsum_rpow α hα0 lam hlam, ← (hasSum_poissonWeight lam hlam.le).tsum_eq]
  have hsum_α : Summable (fun k : ℕ ↦ (poissonWeight lam k) ^ α) := by
    simpa using summable_poly_mul_poissonWeight_rpow α hα0 lam hlam 0
  refine hsum_α.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ (summable_poissonWeight lam hlam.le)
  · simpa using Real.rpow_le_rpow_of_exponent_ge (poissonWeight_pos lam hlam k)
      (poissonWeight_lt_one lam hlam k).le hα.le
  · simpa using Real.rpow_lt_rpow_of_exponent_gt (poissonWeight_pos lam hlam 0)
      (poissonWeight_lt_one lam hlam 0) hα

/-- For `0 < α < 1` and `0 < lam`, `1 < poissonPsi α lam`. -/
theorem one_lt_poissonPsi_of_lt_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) (hlam : 0 < lam) :
    1 < poissonPsi α lam := by
  rw [poissonPsi_eq_tsum_rpow α hα0 lam hlam, ← (hasSum_poissonWeight lam hlam.le).tsum_eq]
  have hsum_α : Summable (fun k : ℕ ↦ (poissonWeight lam k) ^ α) := by
    simpa using summable_poly_mul_poissonWeight_rpow α hα0 lam hlam 0
  refine (summable_poissonWeight lam hlam.le).tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hsum_α
  · simpa using Real.rpow_le_rpow_of_exponent_ge (poissonWeight_pos lam hlam k)
      (poissonWeight_lt_one lam hlam k).le hα1.le
  · simpa using Real.rpow_lt_rpow_of_exponent_gt (poissonWeight_pos lam hlam 0)
      (poissonWeight_lt_one lam hlam 0) hα1

/-- Rényi entropy `H_R^α(lam) = (1 - α)⁻¹ * log (ψ(α, lam))` of the Poisson distribution. -/
def poissonRenyiEntropy (α lam : ℝ) : ℝ :=
  (1 - α)⁻¹ * Real.log (poissonPsi α lam)

/-- Definitional unfolding of `poissonRenyiEntropy`. -/
lemma poissonRenyiEntropy_def (α lam : ℝ) :
    poissonRenyiEntropy α lam = (1 - α)⁻¹ * Real.log (poissonPsi α lam) := rfl

/-- For `0 < α`, `α ≠ 1`, and `0 < lam`, `0 < poissonRenyiEntropy α lam`. -/
theorem poissonRenyiEntropy_pos (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) (lam : ℝ) (hlam : 0 < lam) :
    0 < poissonRenyiEntropy α lam := by
  rw [poissonRenyiEntropy_def]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact mul_pos (inv_pos.mpr (sub_pos.mpr hlt))
      (Real.log_pos (one_lt_poissonPsi_of_lt_one α hα0 hlt lam hlam))
  · exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr (sub_neg.mpr hgt))
      (Real.log_neg (poissonPsi_pos α hα0 lam hlam) (poissonPsi_lt_one_of_one_lt α hgt lam hlam))

/-- Bridge between `InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) (poissonPMF lam)` and
`poissonRenyiEntropy α lam` for `0 < α`, `α ≠ 1`, and `0 < lam`. -/
theorem pmfRenyiEntropy_poissonPMF (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) (lam : ℝ≥0)
    (hlam : 0 < lam) :
    pmfRenyiEntropy (ENNReal.ofReal α) (poissonPMF lam) =
      ENNReal.ofReal (poissonRenyiEntropy α lam) := by
  have hlam_r : (0 : ℝ) < lam := hlam
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := by
    intro heq
    apply hα1
    have hto := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal hα0.le, ENNReal.toReal_one] at hto
  rw [pmfRenyiEntropy_of_ne h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα0.le]
  have hsum_α : Summable (fun k : ℕ ↦ (poissonWeight lam k) ^ α) := by
    simpa using summable_poly_mul_poissonWeight_rpow α hα0 lam hlam_r 0
  have htsum : (∑' k : ℕ, (poissonPMF lam k) ^ α) = ENNReal.ofReal (poissonPsi α lam) := by
    rw [poissonPsi_eq_tsum_rpow α hα0 lam hlam_r,
      ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ Real.rpow_nonneg (poissonWeight_nonneg lam lam.coe_nonneg k) α) hsum_α]
    exact tsum_congr fun k ↦ by
      rw [poissonPMF_apply, ← ENNReal.ofReal_rpow_of_nonneg
        (poissonWeight_nonneg lam lam.coe_nonneg k) hα0.le]
  rw [htsum, ENNReal.log_ofReal_of_pos (poissonPsi_pos α hα0 lam hlam_r),
    ← EReal.coe_mul, EReal.real_coe_toENNReal, poissonRenyiEntropy_def]

private lemma hasDerivAt_poissonPsi_one (lam : ℝ) (hlam : 0 < lam) :
    HasDerivAt (fun α : ℝ ↦ poissonPsi α lam)
      (∑' k : ℕ, poissonWeight lam k * Real.log (poissonWeight lam k)) 1 := by
  let p : ℕ → ℝ := poissonWeight lam
  let g : ℕ → ℝ → ℝ := fun k α ↦ (p k) ^ α
  let g' : ℕ → ℝ → ℝ := fun k α ↦ (p k) ^ α * Real.log (p k)
  let u : ℕ → ℝ := fun k ↦
    lam * ((k : ℝ) ^ 0 * (p k) ^ (1 / 2 : ℝ)) +
      |Real.log lam| * ((k : ℝ) ^ 1 * (p k) ^ (1 / 2 : ℝ)) +
      (k : ℝ) ^ 2 * (p k) ^ (1 / 2 : ℝ)
  have hu : Summable u := by
    have hs0 := (summable_poly_mul_poissonWeight_rpow (1 / 2) (by norm_num) lam hlam 0).mul_left lam
    have hs1 := (summable_poly_mul_poissonWeight_rpow (1 / 2) (by norm_num) lam hlam 1).mul_left
      |Real.log lam|
    have hs2 := summable_poly_mul_poissonWeight_rpow (1 / 2) (by norm_num) lam hlam 2
    exact (hs0.add hs1).add hs2
  have hg : ∀ k α, α ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) → HasDerivAt (g k) (g' k α) α :=
    fun k α _ ↦ (Real.hasStrictDerivAt_const_rpow (poissonWeight_pos lam hlam k) α).hasDerivAt
  have hg' : ∀ k α, α ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) → ‖g' k α‖ ≤ u k := by
    intro k α hα
    have hpk_pos : 0 < p k := poissonWeight_pos lam hlam k
    have hpk_lt : p k < 1 := poissonWeight_lt_one lam hlam k
    have hpow_le : (p k) ^ α ≤ (p k) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hpk_pos hpk_lt.le hα.1.le
    have hlog_neg : Real.log (p k) < 0 := Real.log_neg hpk_pos hpk_lt
    have hnorm : ‖g' k α‖ = (p k) ^ α * (-Real.log (p k)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpk_pos α),
        abs_of_neg hlog_neg]
    have hneg_log : -Real.log (p k) ≤ lam + (k : ℝ) * |Real.log lam| + (k : ℝ) ^ 2 := by
      have hlog_eq : Real.log (p k) =
          -lam + (k : ℝ) * Real.log lam - Real.log (k.factorial : ℝ) :=
        log_poissonWeight_eq hlam k
      have h1 : -((k : ℝ) * Real.log lam) ≤ (k : ℝ) * |Real.log lam| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs (Real.log lam)) (Nat.cast_nonneg k)
      linarith [log_factorial_le_sq k]
    rw [hnorm]
    calc
      (p k) ^ α * (-Real.log (p k))
        ≤ (p k) ^ (1 / 2 : ℝ) * (lam + (k : ℝ) * |Real.log lam| + (k : ℝ) ^ 2) :=
          mul_le_mul hpow_le hneg_log (neg_nonneg.mpr hlog_neg.le)
            (Real.rpow_nonneg hpk_pos.le _)
      _ = u k := by dsimp only [u]; ring
  have hg0 : Summable (fun k ↦ g k 1) := by
    simpa [g, p] using summable_poissonWeight lam hlam.le
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    (by norm_num : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) hg0
    (by norm_num : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2))
  have heq : (fun α : ℝ ↦ poissonPsi α lam) =ᶠ[𝓝 1] fun α : ℝ ↦ ∑' k : ℕ, g k α := by
    refine Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2))
      fun α hα ↦ ?_
    exact poissonPsi_eq_tsum_rpow α (by linarith [hα.1]) lam hlam
  have hder : (∑' n : ℕ, g' n 1) =
      ∑' k : ℕ, poissonWeight lam k * Real.log (poissonWeight lam k) :=
    tsum_congr fun k ↦ by simp [g', p]
  exact hder ▸ hderiv_tsum.congr_of_eventuallyEq heq

/-- As `α → 1` (`α ≠ 1`), the Rényi entropy `poissonRenyiEntropy α lam` converges to the
Shannon entropy `poissonShannonEntropy lam` for `0 < lam`. -/
theorem tendsto_poissonRenyiEntropy_one (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun α : ℝ ↦ poissonRenyiEntropy α lam) (𝓝[≠] 1) (𝓝 (poissonShannonEntropy lam)) := by
  have hderiv_psi := hasDerivAt_poissonPsi_one lam hlam
  have hsum_neg : (∑' k : ℕ, poissonWeight lam k * Real.log (poissonWeight lam k)) =
      -poissonShannonEntropy lam := by
    rw [poissonShannonEntropy_eq_tsum_negMulLog lam hlam, ← tsum_neg]
    exact tsum_congr fun k ↦ (neg_neg _).symm
  rw [hsum_neg] at hderiv_psi
  have hderiv_log : HasDerivAt (fun α : ℝ ↦ Real.log (poissonPsi α lam))
      (-poissonShannonEntropy lam) 1 := by
    have hlog := hderiv_psi.log (by rw [poissonPsi_one lam hlam]; exact one_ne_zero)
    simpa [poissonPsi_one lam hlam] using hlog
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv_log
  have hcongr : slope (fun α : ℝ ↦ Real.log (poissonPsi α lam)) 1 =ᶠ[𝓝[≠] 1]
      fun α : ℝ ↦ -poissonRenyiEntropy α lam := by
    refine eventually_nhdsWithin_of_forall fun α (_ : α ≠ 1) ↦ ?_
    dsimp only
    rw [slope_def_field, poissonPsi_one lam hlam, Real.log_one, sub_zero,
      poissonRenyiEntropy_def, div_eq_inv_mul,
      show (α - 1)⁻¹ = -((1 - α)⁻¹) by rw [← inv_neg]; congr 1; ring, neg_mul]
  have hneg := (hslope.congr' hcongr).neg
  simpa using hneg

/-- As `α → 1` (`α ≠ 1`), `InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) (poissonPMF lam)`
converges to `InformationTheory.pmfShannonEntropy (poissonPMF lam)` for `0 < lam`. -/
theorem tendsto_pmfRenyiEntropy_poissonPMF_one (lam : ℝ≥0) (hlam : 0 < lam) :
    Tendsto
      (fun α : ℝ ↦ pmfRenyiEntropy (ENNReal.ofReal α) (poissonPMF lam))
      (𝓝[≠] 1) (𝓝 (pmfShannonEntropy (poissonPMF lam))) := by
  have htend := (ENNReal.continuous_ofReal.tendsto (poissonShannonEntropy (lam : ℝ))).comp
    (tendsto_poissonRenyiEntropy_one (lam : ℝ) hlam)
  rw [← pmfShannonEntropy_poissonPMF lam hlam] at htend
  refine htend.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with α hα0 hα1
  exact (pmfRenyiEntropy_poissonPMF α hα0 hα1 lam hlam).symm

/-! ### Section 4 derivative remainder `R(α, λ)` and witness -/

/-- Derivative remainder series `R(α, lam) = ∑' k, (k - lam) * lam ^ (α * k - 1) / (k!) ^ α`. -/
def poissonRemainder (α lam : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) - lam) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α

/-- Definitional unfolding of `poissonRemainder`. -/
lemma poissonRemainder_def (α lam : ℝ) :
    poissonRemainder α lam =
      ∑' k : ℕ, ((k : ℝ) - lam) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α := rfl

private lemma poissonRemainder_term_eq {α lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ((k : ℝ) - lam) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α =
      (lam⁻¹ * Real.exp (α * lam)) * (((k : ℝ) - lam) * (poissonWeight lam k) ^ α) := by
  rw [poissonWeight_rpow_eq hlam k,
    show α * (k : ℝ) - 1 = α * (k : ℝ) + (-1) from sub_eq_add_neg _ _,
    Real.rpow_add hlam, Real.rpow_neg_one]
  calc
    ((k : ℝ) - lam) * (lam ^ (α * (k : ℝ)) * lam⁻¹) / (k.factorial : ℝ) ^ α
      = (lam⁻¹ * (Real.exp (α * lam) * Real.exp (-(α * lam)))) *
          (((k : ℝ) - lam) * (lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        ring
    _ = (lam⁻¹ * Real.exp (α * lam)) *
          (((k : ℝ) - lam) *
            (Real.exp (-α * lam) * (lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α))) := by
        rw [neg_mul]
        ring

private lemma summable_sub_mul_poissonWeight_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Summable (fun k : ℕ ↦ ((k : ℝ) - lam) * (poissonWeight lam k) ^ α) := by
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * (poissonWeight lam k) ^ α) := by
    simpa using summable_poly_mul_poissonWeight_rpow α hα lam hlam 1
  have h0 : Summable (fun k : ℕ ↦ lam * (poissonWeight lam k) ^ α) := by
    simpa using (summable_poly_mul_poissonWeight_rpow α hα lam hlam 0).mul_left lam
  exact (h1.sub h0).congr fun k ↦ (sub_mul (k : ℝ) lam _).symm

/-- For `0 < α` and `0 < lam`, the remainder series `poissonRemainder α lam` is summable. -/
theorem summable_poissonRemainder (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 < lam) :
    Summable (fun k : ℕ ↦ ((k : ℝ) - lam) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α) := by
  have hfn : (fun k : ℕ ↦ ((k : ℝ) - lam) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α) =
      fun k : ℕ ↦ (lam⁻¹ * Real.exp (α * lam)) * (((k : ℝ) - lam) * (poissonWeight lam k) ^ α) :=
    funext (poissonRemainder_term_eq hlam)
  rw [hfn]
  exact (summable_sub_mul_poissonWeight_rpow hα hlam).mul_left (lam⁻¹ * Real.exp (α * lam))

/-- Relation `R(α, lam) = lam⁻¹ * exp (α * lam) * ∑' k, (k - lam) * (poissonWeight lam k) ^ α`. -/
theorem poissonRemainder_eq_mul_tsum (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 < lam) :
    poissonRemainder α lam =
      lam⁻¹ * Real.exp (α * lam) * ∑' k : ℕ, ((k : ℝ) - lam) * (poissonWeight lam k) ^ α := by
  rw [poissonRemainder_def,
    ← (summable_sub_mul_poissonWeight_rpow hα hlam).tsum_mul_left (lam⁻¹ * Real.exp (α * lam))]
  exact tsum_congr (poissonRemainder_term_eq hlam)

/-- Concrete non-vacuity witness verifying `0 < poissonShannonEntropy 1`,
`0 < poissonRenyiEntropy 2 1`, and `poissonPsi 1 1 = 1`. -/
theorem exists_poissonEntropy_witness :
    0 < poissonShannonEntropy 1 ∧ 0 < poissonRenyiEntropy 2 1 ∧ poissonPsi 1 1 = 1 :=
  ⟨poissonShannonEntropy_pos zero_lt_one,
    poissonRenyiEntropy_pos 2 (by norm_num) (by norm_num) 1 zero_lt_one,
    poissonPsi_one 1 zero_lt_one⟩

end Papers.arxiv_2403_08805
