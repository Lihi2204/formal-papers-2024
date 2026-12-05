module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import PaperLib.NumberTheory.Harmonic.Defs
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic

import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Moments.Variance

/-!
# Basic Probabilistic and Generating-Function Infrastructure

This module builds the foundational probability measures, random variables, generating functions,
moments, and integral identities used across the formalization of José A. Adell's preprint
*Explicit estimates for the Stirling numbers of the second kind* (`arXiv:2407.08246`).

## Main declarations

- Exponential weighted sum $S_m = \sum_{j=1}^m j T_j$:
  `expWeightedSpace`, `expProdMeasure`, `expWeightedSum`, `integrable_exp_mul_expWeightedSum_iff`,
  `mgf_expWeightedSum`, `integral_complex_exp_mul_expWeightedSum`, `memLp_expWeightedSum`,
  `integrable_pow_expWeightedSum`, `integral_expWeightedSum`, `variance_expWeightedSum`,
  `hasSum_exp_mul_expWeightedSum`, `hasLaw_expWeightedSum_of_iIndepFun`.
- Geometric law with failure probability $q \in [0, 1)$ and finite independent sums $Y_m$,
  $W_m(q)$, $V_{m-1}$:
  `geomFailProb`, `geomFailMeasure`, `geomFailMeasure_singleton`, `geomFailMeasure_real_singleton`,
  `integral_geomFailMeasure_cast`, `variance_geomFailMeasure_cast`,
  `integral_sq_geomFailMeasure_cast`, `hasSum_geomFailMeasure_pow`,
  `integral_pow_complex_geomFailMeasure`, `integral_pow_real_geomFailMeasure`,
  `charFun_map_cast_geomFailMeasure`, `geomProdMeasure`, `geomSum`, `adellQ`, `adellProdMeasure`,
  `adellVQ`, `adellVProdMeasure`, `integral_cast_geomSum`, `variance_cast_geomSum`,
  `integral_pow_complex_geomSum`, `integral_pow_real_geomSum`, `charFun_map_cast_geomSum`,
  `hasLaw_geomSum_of_iIndepFun`.
- Power-series and Taylor remainder identities:
  `eq_of_hasSum_pow`, `hasSum_stirlingSecond_shifted`, `hasSum_stirlingSecond_ogf`,
  `tsum_stirlingSecond_ogf`, `cexp_eq_sum_add_integral_betaMeasure`.

## Source correspondence

Source file: `AdellARXIV2024.tex`:
- Equation `(1.i)`: `hasSum_stirlingSecond_ogf`, `tsum_stirlingSecond_ogf`.
- Equations `(2.1)`–`(2.2)` and `(3.9)`: `expWeightedSpace`, `expProdMeasure`,
  `expWeightedSum`, `integral_complex_exp_mul_expWeightedSum`, `integral_expWeightedSum`,
  `variance_expWeightedSum`, `hasSum_exp_mul_expWeightedSum`.
- Equations `(2.3)`–`(2.6)`: `geomFailProb`, `geomFailMeasure`, `geomProdMeasure`, `geomSum`,
  `adellQ`, `adellProdMeasure`, `adellVQ`, `adellVProdMeasure`, `integral_geomFailMeasure_cast`,
  `variance_geomFailMeasure_cast`, `integral_pow_complex_geomFailMeasure`,
  `charFun_map_cast_geomFailMeasure`, `charFun_map_cast_geomSum`.
- Equation `(4.19)`: `cexp_eq_sum_add_integral_betaMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Exponential Weighted Sum -/

section ExpWeightedSum

/-- The product sample space $\mathbb{R}^m$ for $m$ independent unit-rate exponential random
variables. -/
abbrev expWeightedSpace (m : ℕ) : Type := Fin m → ℝ

/-- The canonical product probability measure of $m$ independent unit-rate exponential laws. -/
def expProdMeasure (m : ℕ) : Measure (expWeightedSpace m) :=
  Measure.pi (fun _ : Fin m ↦ expMeasure (1 : ℝ))

/-- Definitional unfolding of `expProdMeasure`. -/
theorem expProdMeasure_def (m : ℕ) :
    expProdMeasure m = Measure.pi (fun _ : Fin m ↦ expMeasure (1 : ℝ)) :=
  rfl

/-- `expProdMeasure m` is a probability measure for every `m : ℕ`. -/
instance isProbabilityMeasure_expProdMeasure (m : ℕ) :
    IsProbabilityMeasure (expProdMeasure m) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [expProdMeasure_def]
  infer_instance

/-- The weighted sum $S_m = \sum_{j=1}^m j T_j$ of $m$ unit-rate exponential coordinates. -/
def expWeightedSum (m : ℕ) (ω : expWeightedSpace m) : ℝ :=
  ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * ω j

/-- Definitional unfolding of `expWeightedSum`. -/
theorem expWeightedSum_def (m : ℕ) (ω : expWeightedSpace m) :
    expWeightedSum m ω = ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * ω j :=
  rfl

/-- When $m = 0$, the weighted sum vanishes identically. -/
@[simp, grind =]
theorem expWeightedSum_zero (ω : expWeightedSpace 0) : expWeightedSum 0 ω = 0 := by
  simp [expWeightedSum_def]

/-- `expWeightedSum m` is measurable. -/
@[fun_prop]
theorem measurable_expWeightedSum (m : ℕ) : Measurable (expWeightedSum m) := by
  have hfun : expWeightedSum m = fun ω ↦ ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * ω j :=
    funext (expWeightedSum_def m)
  rw [hfun]
  fun_prop

/-- `expWeightedSum m` is almost everywhere measurable with respect to any measure. -/
@[fun_prop]
theorem aemeasurable_expWeightedSum (m : ℕ) (μ : Measure (expWeightedSpace m)) :
    AEMeasurable (expWeightedSum m) μ :=
  (measurable_expWeightedSum m).aemeasurable

/-- Every coordinate under `expProdMeasure m` is almost surely strictly positive. -/
theorem ae_pos_coord_expProdMeasure (m : ℕ) (j : Fin m) :
    ∀ᵐ ω ∂expProdMeasure m, 0 < ω j := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [expProdMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin m ↦ expMeasure (1 : ℝ)) j).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_pos_expMeasure 1)

/-- The weighted sum $S_m$ is almost surely nonnegative under `expProdMeasure m`. -/
theorem ae_nonneg_expWeightedSum (m : ℕ) :
    ∀ᵐ ω ∂expProdMeasure m, 0 ≤ expWeightedSum m ω := by
  have hall : ∀ᵐ ω ∂expProdMeasure m, ∀ j : Fin m, 0 < ω j :=
    ae_all_iff.2 (ae_pos_coord_expProdMeasure m)
  filter_upwards [hall] with ω hω
  rw [expWeightedSum_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hω j).le

/-- When $m \ge 1$, the weighted sum $S_m$ is almost surely strictly positive under
`expProdMeasure m`. -/
theorem ae_pos_expWeightedSum {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ ω ∂expProdMeasure m, 0 < expWeightedSum m ω := by
  have hall : ∀ᵐ ω ∂expProdMeasure m, ∀ j : Fin m, 0 < ω j :=
    ae_all_iff.2 (ae_pos_coord_expProdMeasure m)
  filter_upwards [hall] with ω hω
  rw [expWeightedSum_def]
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (by positivity) (hω j).le)
    ⟨⟨0, hm⟩, Finset.mem_univ _, mul_pos (by positivity) (hω ⟨0, hm⟩)⟩

private lemma forall_coeff_mul_lt_one_iff (m : ℕ) (t : ℝ) :
    (∀ j : Fin m, ((j : ℕ) + 1 : ℝ) * t < 1) ↔ (m : ℝ) * t < 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · constructor
    · intro h
      have hlast := h ⟨m - 1, Nat.sub_lt hm one_pos⟩
      have hm_eq : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one]
        ring
      simpa only [hm_eq] using hlast
    · intro hm_lt j
      rcases le_or_gt t 0 with ht | ht
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans_lt one_pos
      · have hj : ((j : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt j.isLt
        exact (mul_le_mul_of_nonneg_right hj ht.le).trans_lt hm_lt

/-- Exact exponential-integrability domain of `expWeightedSum m` under `expProdMeasure m`. -/
@[simp]
theorem integrableExpSet_expWeightedSum (m : ℕ) :
    integrableExpSet (expWeightedSum m) (expProdMeasure m) = {t : ℝ | (m : ℝ) * t < 1} := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsum : expWeightedSum m = fun ω ↦ ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * ω j :=
    funext (expWeightedSum_def m)
  have hpi : integrableExpSet (expWeightedSum m) (expProdMeasure m) =
      ⋂ j : Fin m, integrableExpSet (fun x : ℝ ↦ ((j : ℕ) + 1 : ℝ) * x) (expMeasure 1) := by
    rw [hsum, expProdMeasure_def]
    exact TauCeti.integrableExpSet_sum_pi (ι := Fin m)
      (fun (j : Fin m) (x : ℝ) ↦ ((j : ℕ) + 1 : ℝ) * x)
  rw [hpi]
  ext t
  simp only [Set.mem_iInter, integrableExpSet, Set.mem_ofPred_eq]
  have hj (j : Fin m) :
      Integrable (fun x : ℝ ↦ Real.exp (t * (((j : ℕ) + 1 : ℝ) * x))) (expMeasure 1) ↔
        ((j : ℕ) + 1 : ℝ) * t < 1 := by
    have hfun : (fun x : ℝ ↦ Real.exp (t * (((j : ℕ) + 1 : ℝ) * x))) =
        fun x : ℝ ↦ Real.exp ((((j : ℕ) + 1 : ℝ) * t) * x) := by
      ext x
      ring_nf
    rw [hfun, TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos]
  simp_rw [hj]
  exact forall_coeff_mul_lt_one_iff m t

/-- Exact criterion for real exponential integrability of `expWeightedSum m` under
`expProdMeasure m`: $\exp(t S_m)$ is integrable if and only if $m t < 1$. -/
@[simp]
theorem integrable_exp_mul_expWeightedSum_iff (m : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * expWeightedSum m ω)) (expProdMeasure m) ↔
      (m : ℝ) * t < 1 := by
  have h := Set.ext_iff.1 (integrableExpSet_expWeightedSum m) t
  simpa only [integrableExpSet, Set.mem_ofPred_eq] using h

/-- Exact criterion for complex exponential integrability of `expWeightedSum m` under
`expProdMeasure m`: $\exp(z S_m)$ is integrable if and only if $m \mathrm{Re}(z) < 1$. -/
theorem integrable_complex_exp_mul_expWeightedSum_iff (m : ℕ) (z : ℂ) :
    Integrable (fun ω ↦ Complex.exp (z * (expWeightedSum m ω : ℂ))) (expProdMeasure m) ↔
      (m : ℝ) * z.re < 1 := by
  have hnorm : (fun ω ↦ ‖Complex.exp (z * (expWeightedSum m ω : ℂ))‖) =
      fun ω ↦ Real.exp (z.re * expWeightedSum m ω) := by
    ext ω
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [← integrable_norm_iff (by fun_prop), hnorm, integrable_exp_mul_expWeightedSum_iff]

/-- Zero lies in the interior of the exponential-integrability domain of `expWeightedSum m`. -/
theorem zero_mem_interior_integrableExpSet_expWeightedSum (m : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (expWeightedSum m) (expProdMeasure m)) := by
  rw [integrableExpSet_expWeightedSum]
  have hopen : IsOpen {t : ℝ | (m : ℝ) * t < 1} :=
    isOpen_lt (continuous_const.mul continuous_id) continuous_const
  rw [hopen.interior_eq]
  simp

/-- `expWeightedSum m` belongs to $L^p$ of `expProdMeasure m` for every finite order $p$. -/
theorem memLp_expWeightedSum (m : ℕ) (p : ℝ≥0) :
    MemLp (expWeightedSum m) p (expProdMeasure m) :=
  memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_expWeightedSum m) p

/-- Every natural power of `expWeightedSum m` is integrable under `expProdMeasure m`. -/
theorem integrable_pow_expWeightedSum (m k : ℕ) :
    Integrable (fun ω ↦ expWeightedSum m ω ^ k) (expProdMeasure m) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_expWeightedSum m) k

/-- `expWeightedSum m` is integrable under `expProdMeasure m`. -/
theorem integrable_expWeightedSum (m : ℕ) :
    Integrable (expWeightedSum m) (expProdMeasure m) :=
  memLp_one_iff_integrable.mp (memLp_expWeightedSum m 1)

/-- The real moment-generating function of `expWeightedSum m` under `expProdMeasure m` on its
finiteness domain $m t < 1$. -/
theorem mgf_expWeightedSum (m : ℕ) {t : ℝ} (ht : (m : ℝ) * t < 1) :
    mgf (expWeightedSum m) (expProdMeasure m) t =
      ∏ j : Fin m, (1 - ((j : ℕ) + 1 : ℝ) * t)⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hj_lt : ∀ j : Fin m, ((j : ℕ) + 1 : ℝ) * t < 1 :=
    (forall_coeff_mul_lt_one_iff m t).2 ht
  have hsum : expWeightedSum m = fun ω ↦ ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * ω j :=
    funext (expWeightedSum_def m)
  rw [hsum, expProdMeasure_def, TauCeti.mgf_sum_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmgf : mgf (fun x : ℝ ↦ ((j : ℕ) + 1 : ℝ) * x) (expMeasure 1) t =
      mgf id (expMeasure 1) (((j : ℕ) + 1 : ℝ) * t) := by
    simp only [mgf, id_eq]
    congr 1
    ext x
    ring_nf
  rw [hmgf, TauCeti.Probability.mgf_id_expMeasure one_pos (hj_lt j), one_div]

/-- The complex moment-generating function of `expWeightedSum m` under `expProdMeasure m` on
the half-plane $m \mathrm{Re}(z) < 1$. -/
theorem integral_complex_exp_mul_expWeightedSum (m : ℕ) {z : ℂ} (hz : (m : ℝ) * z.re < 1) :
    ∫ ω, Complex.exp (z * (expWeightedSum m ω : ℂ)) ∂expProdMeasure m =
      ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hz_lt : ∀ j : Fin m, ((j : ℕ) + 1 : ℝ) * z.re < 1 :=
    (forall_coeff_mul_lt_one_iff m z.re).2 hz
  have hfactor : (fun ω : expWeightedSpace m ↦ Complex.exp (z * (expWeightedSum m ω : ℂ))) =
      fun ω ↦ ∏ j : Fin m,
        Complex.exp (((((j : ℕ) + 1 : ℝ) : ℂ) * z) * (ω j : ℂ)) := by
    ext ω
    simp only [expWeightedSum_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  rw [hfactor, expProdMeasure_def,
    integral_fintype_prod_eq_prod
      (fun (j : Fin m) (x : ℝ) ↦ Complex.exp (((((j : ℕ) + 1 : ℝ) : ℂ) * z) * (x : ℂ)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcmgf :
      ∫ x : ℝ, Complex.exp (((((j : ℕ) + 1 : ℝ) : ℂ) * z) * (x : ℂ)) ∂expMeasure 1 =
        complexMGF id (gammaMeasure 1 1) ((((j : ℕ) + 1 : ℝ) : ℂ) * z) := rfl
  have hre : ((((j : ℕ) + 1 : ℝ) : ℂ) * z).re < 1 := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      hz_lt j
  rw [hcmgf, TauCeti.Probability.complexMGF_id_gammaMeasure one_pos one_pos hre,
    Complex.ofReal_one, div_one, Complex.cpow_neg_one]

/-- The complex moment-generating function of `expWeightedSum m` on the open disk
$m \|z\| < 1$. -/
theorem integral_complex_exp_mul_expWeightedSum_of_norm (m : ℕ) {z : ℂ}
    (hz : (m : ℝ) * ‖z‖ < 1) :
    ∫ ω, Complex.exp (z * (expWeightedSum m ω : ℂ)) ∂expProdMeasure m =
      ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹ :=
  integral_complex_exp_mul_expWeightedSum m
    ((mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (Nat.cast_nonneg m)).trans_lt hz)

/-- The expectation of `expWeightedSum m` in terms of the generalized harmonic number
$H_{m,-1}$. -/
theorem integral_expWeightedSum_eq_genHarmonic (m : ℕ) :
    ∫ ω, expWeightedSum m ω ∂expProdMeasure m = Harmonic.genHarmonic m (-1 : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint (j : Fin m) :
      Integrable (fun ω : expWeightedSpace m ↦ ((j : ℕ) + 1 : ℝ) * ω j) (expProdMeasure m) := by
    refine Integrable.const_mul ?_ _
    rw [expProdMeasure_def]
    exact ((TauCeti.Probability.memLp_id_expMeasure one_pos).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ expMeasure (1 : ℝ)) j)).integrable one_le_two
  have hfun : expWeightedSum m =
      fun ω : expWeightedSpace m ↦ ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * ω j :=
    funext (expWeightedSum_def m)
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ hint j]
  have hterm (j : Fin m) :
      ∫ ω : expWeightedSpace m, ((j : ℕ) + 1 : ℝ) * ω j ∂expProdMeasure m =
        ((j : ℕ) + 1 : ℝ) := by
    have heval : ∫ ω : expWeightedSpace m, ω j ∂Measure.pi (fun _ : Fin m ↦ expMeasure (1 : ℝ)) =
        ∫ x : ℝ, x ∂expMeasure 1 := by
      have hmap := integral_map (μ := Measure.pi fun _ : Fin m ↦ expMeasure (1 : ℝ))
        (measurable_pi_apply j).aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
      rw [(measurePreserving_eval (fun _ : Fin m ↦ expMeasure (1 : ℝ)) j).map_eq] at hmap
      exact hmap.symm
    rw [integral_const_mul, expProdMeasure_def, heval,
      TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, mul_one]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)), Harmonic.genHarmonic_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_neg, Real.rpow_one]

/-- The expectation of `expWeightedSum m` is $\frac{m(m+1)}{2}$. -/
theorem integral_expWeightedSum (m : ℕ) :
    ∫ ω, expWeightedSum m ω ∂expProdMeasure m = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rw [integral_expWeightedSum_eq_genHarmonic, Harmonic.genHarmonic_neg_one]

/-- The variance of `expWeightedSum m` in terms of the generalized harmonic number
$H_{m,-2}$. -/
theorem variance_expWeightedSum_eq_genHarmonic (m : ℕ) :
    variance (expWeightedSum m) (expProdMeasure m) = Harmonic.genHarmonic m (-2 : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hindep : iIndepFun (fun (j : Fin m) (ω : expWeightedSpace m) ↦ ω j) (expProdMeasure m) := by
    rw [expProdMeasure_def]
    exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hmem (j : Fin m) : MemLp (fun ω : expWeightedSpace m ↦ ω j) 2 (expProdMeasure m) := by
    rw [expProdMeasure_def]
    exact (TauCeti.Probability.memLp_id_expMeasure one_pos).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ expMeasure (1 : ℝ)) j)
  have hvar (j : Fin m) : variance (fun ω : expWeightedSpace m ↦ ω j) (expProdMeasure m) = 1 := by
    have hlaw : HasLaw (fun ω : expWeightedSpace m ↦ ω j) (expMeasure 1) (expProdMeasure m) := by
      rw [expProdMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin m ↦ expMeasure (1 : ℝ)) j).hasLaw
    rw [hlaw.variance_eq, TauCeti.Probability.variance_id_expMeasure one_pos, one_pow, inv_one]
  have hsum : expWeightedSum m = fun ω ↦ ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * ω j :=
    funext (expWeightedSum_def m)
  rw [hsum, TauCeti.Probability.variance_weighted_coordinate_sum
      (fun j : Fin m ↦ ((j : ℕ) + 1 : ℝ)) hmem (fun _ _ hij ↦ hindep.indepFun hij)]
  simp_rw [hvar, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1) ^ 2), Harmonic.genHarmonic_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]

/-- The variance of `expWeightedSum m` is $\frac{m(m+1)(2m+1)}{6}$. -/
theorem variance_expWeightedSum (m : ℕ) :
    variance (expWeightedSum m) (expProdMeasure m) =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  rw [variance_expWeightedSum_eq_genHarmonic, Harmonic.genHarmonic_neg_two]

/-- Power-series expansion of the complex exponential moment of `expWeightedSum m` on the open
disk $m \|z\| < 1$. -/
theorem hasSum_exp_mul_expWeightedSum (m : ℕ) {z : ℂ} (hz : (m : ℝ) * ‖z‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((∫ ω, expWeightedSum m ω ^ k ∂expProdMeasure m : ℝ) : ℂ) * z ^ k / (k.factorial : ℂ))
      (∫ ω, Complex.exp (z * (expWeightedSum m ω : ℂ)) ∂expProdMeasure m) := by
  let F : ℕ → expWeightedSpace m → ℂ :=
    fun k ω ↦ (z * (expWeightedSum m ω : ℂ)) ^ k / (k.factorial : ℂ)
  let bound : ℕ → expWeightedSpace m → ℝ :=
    fun k ω ↦ (‖z‖ * expWeightedSum m ω) ^ k / (k.factorial : ℝ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (expProdMeasure m) := fun k ↦ by
    dsimp only [F]
    fun_prop
  have h_bound : ∀ k, ∀ᵐ ω ∂expProdMeasure m, ‖F k ω‖ ≤ bound k ω := by
    intro k
    filter_upwards [ae_nonneg_expWeightedSum m] with ω hω
    dsimp only [F, bound]
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω,
      Complex.norm_natCast]
  have h_sum : ∀ᵐ ω ∂expProdMeasure m, Summable fun k ↦ bound k ω := by
    filter_upwards with ω
    exact Real.summable_pow_div_factorial (‖z‖ * expWeightedSum m ω)
  have h_tsum : (fun ω ↦ ∑' k : ℕ, bound k ω) =
      fun ω ↦ Real.exp (‖z‖ * expWeightedSum m ω) := by
    ext ω
    dsimp only [bound]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h_int : Integrable (fun ω ↦ ∑' k : ℕ, bound k ω) (expProdMeasure m) := by
    rw [h_tsum, integrable_exp_mul_expWeightedSum_iff]
    exact hz
  have h_lim : ∀ᵐ ω ∂expProdMeasure m,
      HasSum (fun k ↦ F k ω) (Complex.exp (z * (expWeightedSum m ω : ℂ))) := by
    filter_upwards with ω
    dsimp only [F]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (z * (expWeightedSum m ω : ℂ))).hasSum
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas h_bound h_sum h_int h_lim
  refine hdom.congr_fun fun k ↦ ?_
  have hterm : F k = fun ω ↦ ((expWeightedSum m ω ^ k : ℝ) : ℂ) * (z ^ k / (k.factorial : ℂ)) := by
    ext ω
    dsimp only [F]
    rw [mul_pow, ← Complex.ofReal_pow]
    ring
  rw [hterm, integral_mul_const, integral_complex_ofReal]
  ring

/-- Combined power-series expansion and product evaluation for `expWeightedSum m` on the open
disk $m \|z\| < 1$. -/
theorem hasSum_exp_mul_expWeightedSum_eq_prod (m : ℕ) {z : ℂ} (hz : (m : ℝ) * ‖z‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((∫ ω, expWeightedSum m ω ^ k ∂expProdMeasure m : ℝ) : ℂ) * z ^ k / (k.factorial : ℂ))
      (∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹) := by
  rw [← integral_complex_exp_mul_expWeightedSum_of_norm m hz]
  exact hasSum_exp_mul_expWeightedSum m hz

/-- A family of $m$ independent unit-rate exponential random variables has joint law
`expProdMeasure m`. -/
theorem hasLaw_expProdMeasure_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {T : Fin m → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j : Fin m, HasLaw (T j) (expMeasure (1 : ℝ)) P) :
    HasLaw (fun ω (j : Fin m) ↦ T j ω) (expProdMeasure m) P := by
  refine ⟨aemeasurable_pi_iff.2 fun j ↦ (hlaw j).aemeasurable, ?_⟩
  rw [hindep.map_fun_eq_pi_map fun j ↦ (hlaw j).aemeasurable, expProdMeasure_def]
  exact congrArg Measure.pi (funext fun j ↦ (hlaw j).map_eq)

/-- The weighted sum $\sum_{j=1}^m j T_j$ of independent unit-rate exponential random variables
has the law of `expWeightedSum m` under `expProdMeasure m`. -/
theorem hasLaw_expWeightedSum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {T : Fin m → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j : Fin m, HasLaw (T j) (expMeasure (1 : ℝ)) P) :
    HasLaw (fun ω ↦ ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * T j ω)
      ((expProdMeasure m).map (expWeightedSum m)) P := by
  have hpi := hasLaw_expProdMeasure_of_iIndepFun hindep hlaw
  simpa only [Function.comp_def, expWeightedSum_def] using
    (hasLaw_map (measurable_expWeightedSum m).aemeasurable).comp hpi

end ExpWeightedSum

/-! ### Geometric Distribution Parametrized by Failure Probability -/

section GeometricFailure

/-- Converts a failure probability $q \in \mathbb{R}$ (clamped to $[0, 1]$) into the
corresponding success probability $1 - q$ in `unitInterval`. -/
def geomFailProb (q : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - q)

/-- Definitional unfolding of `geomFailProb`. -/
theorem geomFailProb_def (q : ℝ) :
    geomFailProb q = Set.projIcc 0 1 zero_le_one (1 - q) :=
  rfl

/-- For $q \in [0, 1]$, the coerced success probability is $1 - q$. -/
@[simp]
theorem coe_geomFailProb {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (geomFailProb q : ℝ) = 1 - q := by
  have h1q : 1 - q ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hq.2, sub_le_self 1 hq.1⟩
  rw [geomFailProb_def, Set.projIcc_of_mem zero_le_one h1q]

/-- When $q < 1$, the converted success probability is nonzero. -/
theorem geomFailProb_ne_zero {q : ℝ} (hq : q < 1) : geomFailProb q ≠ 0 := by
  intro h0
  have hcoe : (geomFailProb q : ℝ) = 0 := by simp [h0]
  rw [geomFailProb_def, Set.coe_projIcc] at hcoe
  have hpos : 0 < 1 - q := sub_pos.2 hq
  have hmin : 0 < min (1 : ℝ) (1 - q) := lt_min one_pos hpos
  have hmax : 0 < max (0 : ℝ) (min 1 (1 - q)) := lt_max_of_lt_right hmin
  linarith

/-- When $0 < q$, the converted success probability is strictly less than $1$. -/
theorem geomFailProb_ne_one {q : ℝ} (hq : 0 < q) : geomFailProb q ≠ 1 := by
  intro h1
  have hcoe : (geomFailProb q : ℝ) = 1 := by simp [h1]
  rw [geomFailProb_def, Set.coe_projIcc] at hcoe
  have hlt : 1 - q < 1 := sub_lt_self 1 hq
  have hmax : max (0 : ℝ) (min 1 (1 - q)) < 1 := max_lt one_pos ((min_le_right _ _).trans_lt hlt)
  linarith

/-- At $q = 0$, the converted success probability is $1$. -/
@[simp]
theorem geomFailProb_zero : geomFailProb 0 = 1 := by
  ext
  simp [coe_geomFailProb]

/-- The geometric distribution on $\mathbb{N}$ parametrized by failure probability $q$. -/
def geomFailMeasure (q : ℝ) : Measure ℕ :=
  ProbabilityTheory.geometricMeasure (geomFailProb q)

/-- Definitional unfolding of `geomFailMeasure`. -/
theorem geomFailMeasure_def (q : ℝ) :
    geomFailMeasure q = ProbabilityTheory.geometricMeasure (geomFailProb q) :=
  rfl

/-- `geomFailMeasure q` is a probability measure for every `q : ℝ`. -/
instance isProbabilityMeasure_geomFailMeasure (q : ℝ) :
    IsProbabilityMeasure (geomFailMeasure q) := by
  rw [geomFailMeasure_def]
  infer_instance

/-- At failure probability $0$, `geomFailMeasure 0` is the Dirac mass at $0$. -/
@[simp]
theorem geomFailMeasure_zero : geomFailMeasure 0 = Measure.dirac 0 := by
  rw [geomFailMeasure_def, geomFailProb_zero, TauCeti.Probability.geometricMeasure_one]

/-- Singleton mass of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem geomFailMeasure_singleton {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    geomFailMeasure q {k} = ENNReal.ofReal ((1 - q) * q ^ k) := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def, geometricMeasure_singleton hp0, hp_coe]
  ring_nf

/-- Real-valued singleton mass of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem geomFailMeasure_real_singleton {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    (geomFailMeasure q).real {k} = (1 - q) * q ^ k := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def, geometricMeasure_real_singleton hp0, hp_coe]
  ring

/-- Cumulative distribution mass of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem geomFailMeasure_real_Iic {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (geomFailMeasure q).real {k | k ≤ n} = 1 - q ^ (n + 1) := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def, TauCeti.Probability.geometricMeasure_real_Iic hp0 n, hp_coe]
  ring_nf

/-- Upper tail mass of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem geomFailMeasure_real_Ici {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (geomFailMeasure q).real {k | n ≤ k} = q ^ n := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def, TauCeti.Probability.geometricMeasure_real_Ici hp0 n, hp_coe]
  ring

/-- The real cast belongs to every finite $L^r$ space of `geomFailMeasure q`. -/
theorem memLp_cast_geomFailMeasure (q : ℝ) (r : ℝ≥0) :
    MemLp (Nat.cast : ℕ → ℝ) r (geomFailMeasure q) := by
  rw [geomFailMeasure_def]
  have hmap : MemLp id r ((geometricMeasure (geomFailProb q)).map (Nat.cast : ℕ → ℝ)) := by
    by_cases hp : geomFailProb q = 0
    · rw [hp, TauCeti.Probability.geometricMeasure_zero, Measure.map_dirac' (by fun_prop)]
      exact memLp_dirac eNorm_lt_top
    · rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one _ hp]
      exact TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure r
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mp hmap

/-- The real cast is integrable under `geomFailMeasure q`. -/
theorem integrable_cast_geomFailMeasure (q : ℝ) :
    Integrable (Nat.cast : ℕ → ℝ) (geomFailMeasure q) := by
  rw [geomFailMeasure_def]
  exact TauCeti.Probability.integrable_cast_geometricMeasure

/-- Every natural power of the real cast is integrable under `geomFailMeasure q`. -/
theorem integrable_pow_cast_geomFailMeasure (q : ℝ) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (geomFailMeasure q) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem := memLp_cast_geomFailMeasure q (k : ℝ≥0)
    have hpow := (hmem.norm_rpow (by exact_mod_cast Nat.cast_ne_zero.2 hk)
      ENNReal.coe_ne_top).integrable le_rfl
    refine hpow.congr (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ENNReal.coe_toReal,
      NNReal.coe_natCast, Real.rpow_natCast]

/-- Mean of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem integral_geomFailMeasure_cast {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ∫ k : ℕ, (k : ℝ) ∂geomFailMeasure q = q / (1 - q) := by
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def]
  have hid := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := geomFailProb q)
  change ∫ y : ℝ, id y ∂((geometricMeasure (geomFailProb q)).map (Nat.cast : ℕ → ℝ)) = _ at hid
  rw [integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
    aestronglyMeasurable_id, hp_coe] at hid
  simpa only [id_eq, sub_sub_cancel] using hid

/-- Variance of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem variance_geomFailMeasure_cast {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    variance (Nat.cast : ℕ → ℝ) (geomFailMeasure q) = q / (1 - q) ^ 2 := by
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def]
  have hvar := TauCeti.Probability.variance_id_map_cast_geometricMeasure (p := geomFailProb q)
  rw [variance_id_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable,
    hp_coe] at hvar
  simpa only [sub_sub_cancel] using hvar

/-- Second raw moment of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem integral_sq_geomFailMeasure_cast {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂geomFailMeasure q = (q + q ^ 2) / (1 - q) ^ 2 := by
  have hvar := variance_geomFailMeasure_cast hq
  rw [variance_eq_sub (memLp_cast_geomFailMeasure q 2)] at hvar
  simp only [Pi.pow_apply, integral_geomFailMeasure_cast hq] at hvar
  have h1q : 1 - q ≠ 0 := sub_ne_zero.2 hq.2.ne'
  rw [sub_eq_iff_eq_add.1 hvar]
  field_simp [h1q]

/-- Complex probability-generating series for `geomFailMeasure q` when $q \in [0, 1)$ and
$q \|z\| < 1$. -/
theorem hasSum_geomFailMeasure_pow {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ}
    (hz : q * ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ ((geomFailMeasure q).real {k} : ℂ) * z ^ k)
      ((1 - (q : ℂ)) / (1 - (q : ℂ) * z)) := by
  have hqz : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.1]
    exact hz
  have hgeom := (hasSum_geometric_of_norm_lt_one hqz).mul_left (1 - (q : ℂ))
  refine hgeom.congr_fun fun k ↦ ?_
  rw [geomFailMeasure_real_singleton hq k, mul_pow]
  push_cast
  ring

/-- Complex monomial integrability under `geomFailMeasure q` when $q \in [0, 1)$ and
$q \|z\| < 1$. -/
theorem integrable_pow_complex_geomFailMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ}
    (hz : q * ‖z‖ < 1) :
    Integrable (fun k : ℕ ↦ z ^ k) (geomFailMeasure q) := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def, integrable_geometricMeasure_iff hp0]
  simp_rw [hp_coe, sub_sub_cancel, norm_pow]
  have hsumm : Summable (fun k : ℕ ↦ (1 - q) * (q * ‖z‖) ^ k) :=
    (summable_geometric_of_lt_one (mul_nonneg hq.1 (norm_nonneg z)) hz).mul_left (1 - q)
  refine hsumm.congr fun k ↦ ?_
  rw [mul_pow]
  ring

/-- Complex probability-generating function of `geomFailMeasure q` for $q \in [0, 1)$ and
$q \|z\| < 1$. -/
theorem integral_pow_complex_geomFailMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ}
    (hz : q * ‖z‖ < 1) :
    ∫ k : ℕ, z ^ k ∂geomFailMeasure q = (1 - (q : ℂ)) / (1 - (q : ℂ) * z) := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  have hint : Integrable (fun k : ℕ ↦ z ^ k) (geometricMeasure (geomFailProb q)) := by
    simpa only [geomFailMeasure_def] using integrable_pow_complex_geomFailMeasure hq hz
  have hsum_int := hasSum_integral_geometricMeasure hp0 hint
  have hsum' : HasSum (fun k : ℕ ↦ ((geomFailMeasure q).real {k} : ℂ) * z ^ k)
      (∫ k : ℕ, z ^ k ∂geomFailMeasure q) := by
    rw [geomFailMeasure_def]
    refine hsum_int.congr_fun fun k ↦ ?_
    rw [Complex.real_smul, ← geomFailMeasure_def, geomFailMeasure_real_singleton hq k, hp_coe,
      sub_sub_cancel]
    push_cast
    ring
  exact hsum'.unique (hasSum_geomFailMeasure_pow hq hz)

/-- Real monomial integrability under `geomFailMeasure q` when $q \in [0, 1)$ and
$q |t| < 1$. -/
theorem integrable_pow_real_geomFailMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {t : ℝ}
    (ht : q * |t| < 1) :
    Integrable (fun k : ℕ ↦ t ^ k) (geomFailMeasure q) := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def, TauCeti.Probability.integrable_pow_geometricMeasure_iff hp0, hp_coe,
    sub_sub_cancel, abs_mul, abs_of_nonneg hq.1]
  exact ht

/-- Real probability-generating function of `geomFailMeasure q` for $q \in [0, 1)$ and
$q |t| < 1$. -/
theorem integral_pow_real_geomFailMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {t : ℝ}
    (ht : q * |t| < 1) :
    ∫ k : ℕ, t ^ k ∂geomFailMeasure q = (1 - q) / (1 - q * t) := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  have hdom : |(1 - (geomFailProb q : ℝ)) * t| < 1 := by
    rw [hp_coe, sub_sub_cancel, abs_mul, abs_of_nonneg hq.1]
    exact ht
  have hpgf := TauCeti.Probability.pgf_geometricMeasure hp0 hdom
  rw [TauCeti.Probability.pgf_def, ← geomFailMeasure_def, hp_coe] at hpgf
  simpa only [id_eq, sub_sub_cancel] using hpgf

/-- Characteristic function of the real cast of `geomFailMeasure q` for $q \in [0, 1)$. -/
theorem charFun_map_cast_geomFailMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    charFun ((geomFailMeasure q).map (Nat.cast : ℕ → ℝ)) θ =
      (1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  rw [geomFailMeasure_def, TauCeti.Probability.charFun_map_cast_geometricMeasure hp0 θ, hp_coe]
  push_cast
  ring_nf

/-- Complex exponential expectation $\mathbb{E}[e^{i \theta X(q)}]$ under `geomFailMeasure q` for
$q \in [0, 1)$. -/
theorem integral_exp_I_mul_geomFailMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    ∫ k : ℕ, Complex.exp (Complex.I * θ * (k : ℂ)) ∂geomFailMeasure q =
      (1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hchar := charFun_map_cast_geomFailMeasure hq θ
  rw [charFun_apply_real,
    integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      (by fun_prop)] at hchar
  refine Eq.trans ?_ hchar
  congr 1
  ext k
  congr 1
  push_cast
  ring

end GeometricFailure

/-! ### Finite Sums of Independent Geometric Variables -/

section GeomSum

/-- The product probability measure on $\mathbb{N}^m$ of independent geometric laws with failure
probabilities `qs : Fin m → ℝ`. -/
def geomProdMeasure {m : ℕ} (qs : Fin m → ℝ) : Measure (Fin m → ℕ) :=
  Measure.pi (fun j ↦ geomFailMeasure (qs j))

/-- Definitional unfolding of `geomProdMeasure`. -/
theorem geomProdMeasure_def {m : ℕ} (qs : Fin m → ℝ) :
    geomProdMeasure qs = Measure.pi (fun j ↦ geomFailMeasure (qs j)) :=
  rfl

/-- `geomProdMeasure qs` is a probability measure. -/
instance isProbabilityMeasure_geomProdMeasure {m : ℕ} (qs : Fin m → ℝ) :
    IsProbabilityMeasure (geomProdMeasure qs) := by
  rw [geomProdMeasure_def]
  infer_instance

/-- The sum $\sum_{j=1}^m \omega_j$ on $\mathbb{N}^m$. -/
def geomSum {m : ℕ} (ω : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, ω j

/-- Definitional unfolding of `geomSum`. -/
theorem geomSum_def {m : ℕ} (ω : Fin m → ℕ) :
    geomSum ω = ∑ j : Fin m, ω j :=
  rfl

/-- When $m = 0$, `geomSum` vanishes identically. -/
@[simp, grind =]
theorem geomSum_zero (ω : Fin 0 → ℕ) : geomSum ω = 0 := by
  simp [geomSum_def]

/-- `geomSum` is measurable. -/
@[fun_prop]
theorem measurable_geomSum (m : ℕ) : Measurable (geomSum (m := m)) :=
  Measurable.of_discrete

/-- `geomSum` is almost everywhere measurable with respect to any measure. -/
@[fun_prop]
theorem aemeasurable_geomSum (m : ℕ) (μ : Measure (Fin m → ℕ)) :
    AEMeasurable (geomSum (m := m)) μ :=
  (measurable_geomSum m).aemeasurable

/-- The real cast of `geomSum` belongs to every finite $L^r$ space of `geomProdMeasure qs`. -/
theorem memLp_cast_geomSum {m : ℕ} (qs : Fin m → ℝ) (r : ℝ≥0) :
    MemLp (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ)) r (geomProdMeasure qs) := by
  have hfun : (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ)) =
      ∑ j : Fin m, fun ω : Fin m → ℕ ↦ (ω j : ℝ) := by
    ext ω
    simp [geomSum_def]
  rw [hfun]
  refine memLp_finsetSum' Finset.univ fun j _ ↦ ?_
  rw [geomProdMeasure_def]
  exact (memLp_cast_geomFailMeasure (qs j) r).comp_measurePreserving
    (measurePreserving_eval (fun i ↦ geomFailMeasure (qs i)) j)

/-- The real cast of `geomSum` is integrable under `geomProdMeasure qs`. -/
theorem integrable_cast_geomSum {m : ℕ} (qs : Fin m → ℝ) :
    Integrable (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ)) (geomProdMeasure qs) :=
  memLp_one_iff_integrable.mp (memLp_cast_geomSum qs 1)

/-- Every natural power of the real cast of `geomSum` is integrable under `geomProdMeasure qs`. -/
theorem integrable_pow_cast_geomSum {m : ℕ} (qs : Fin m → ℝ) (k : ℕ) :
    Integrable (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ) ^ k) (geomProdMeasure qs) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem := memLp_cast_geomSum qs (k : ℝ≥0)
    have hpow := (hmem.norm_rpow (by exact_mod_cast Nat.cast_ne_zero.2 hk)
      ENNReal.coe_ne_top).integrable le_rfl
    refine hpow.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) (geomSum ω)), ENNReal.coe_toReal,
      NNReal.coe_natCast, Real.rpow_natCast]

/-- Expectation of `geomSum` under `geomProdMeasure qs` when all failure probabilities lie in
$[0, 1)$. -/
theorem integral_cast_geomSum {m : ℕ} {qs : Fin m → ℝ} (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) :
    ∫ ω, (geomSum ω : ℝ) ∂geomProdMeasure qs = ∑ j : Fin m, qs j / (1 - qs j) := by
  have hint (j : Fin m) :
      Integrable (fun ω : Fin m → ℕ ↦ (ω j : ℝ)) (geomProdMeasure qs) := by
    rw [geomProdMeasure_def]
    exact ((memLp_cast_geomFailMeasure (qs j) 1).comp_measurePreserving
      (measurePreserving_eval (fun i ↦ geomFailMeasure (qs i)) j)).integrable le_rfl
  have hfun : (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ)) =
      fun ω ↦ ∑ j : Fin m, (ω j : ℝ) := by
    ext ω
    simp [geomSum_def]
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heval : ∫ ω : Fin m → ℕ, (ω j : ℝ) ∂Measure.pi (fun i ↦ geomFailMeasure (qs i)) =
      ∫ k : ℕ, (k : ℝ) ∂geomFailMeasure (qs j) := by
    rw [← (measurePreserving_eval (fun i ↦ geomFailMeasure (qs i)) j).map_eq,
      integral_map (measurable_pi_apply j).aemeasurable
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable]
  rw [geomProdMeasure_def, heval, integral_geomFailMeasure_cast (hqs j)]

/-- Variance of `geomSum` under `geomProdMeasure qs` when all failure probabilities lie in
$[0, 1)$. -/
theorem variance_cast_geomSum {m : ℕ} {qs : Fin m → ℝ} (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) :
    variance (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ)) (geomProdMeasure qs) =
      ∑ j : Fin m, qs j / (1 - qs j) ^ 2 := by
  have hindep : iIndepFun (fun (j : Fin m) (ω : Fin m → ℕ) ↦ (ω j : ℝ))
      (geomProdMeasure qs) := by
    rw [geomProdMeasure_def]
    exact iIndepFun_pi (X := fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦
      Measurable.of_discrete.aemeasurable
  have hmem (j : Fin m) : MemLp (fun ω : Fin m → ℕ ↦ (ω j : ℝ)) 2 (geomProdMeasure qs) := by
    rw [geomProdMeasure_def]
    exact (memLp_cast_geomFailMeasure (qs j) 2).comp_measurePreserving
      (measurePreserving_eval (fun i ↦ geomFailMeasure (qs i)) j)
  have hvar (j : Fin m) :
      variance (fun ω : Fin m → ℕ ↦ (ω j : ℝ)) (geomProdMeasure qs) =
        qs j / (1 - qs j) ^ 2 := by
    have hlaw : HasLaw (fun ω : Fin m → ℕ ↦ (ω j : ℝ))
        ((geomFailMeasure (qs j)).map (Nat.cast : ℕ → ℝ)) (geomProdMeasure qs) := by
      have hmeas : AEMeasurable (fun ω : Fin m → ℕ ↦ (ω j : ℝ)) (geomProdMeasure qs) :=
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_pi_apply j)).aemeasurable
      refine ⟨hmeas, ?_⟩
      have hcoord : (fun ω : Fin m → ℕ ↦ (ω j : ℝ)) =
          (Nat.cast : ℕ → ℝ) ∘ fun ω : Fin m → ℕ ↦ ω j := rfl
      rw [hcoord, ← Measure.map_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
        (measurable_pi_apply j), geomProdMeasure_def,
        (measurePreserving_eval (fun i ↦ geomFailMeasure (qs i)) j).map_eq]
    rw [hlaw.variance_eq, variance_id_map (Measurable.of_discrete).aemeasurable,
      variance_geomFailMeasure_cast (hqs j)]
  have hfun : (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ)) =
      fun ω ↦ ∑ j : Fin m, 1 * (ω j : ℝ) := by
    ext ω
    simp [geomSum_def]
  rw [hfun, TauCeti.Probability.variance_weighted_coordinate_sum
    (fun _ : Fin m ↦ (1 : ℝ)) hmem (fun _ _ hij ↦ hindep.indepFun hij)]
  simp_rw [one_pow, one_mul, hvar]

/-- Integrability of $z^{\mathrm{geomSum}\,\omega}$ under `geomProdMeasure qs`. -/
theorem integrable_pow_complex_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : ∀ j, qs j * ‖z‖ < 1) :
    Integrable (fun ω : Fin m → ℕ ↦ z ^ geomSum ω) (geomProdMeasure qs) := by
  have hfun : (fun ω : Fin m → ℕ ↦ z ^ geomSum ω) =
      fun ω ↦ ∏ j : Fin m, z ^ ω j := by
    ext ω
    rw [geomSum_def, Finset.prod_pow_eq_pow_sum]
  rw [hfun, geomProdMeasure_def]
  exact Integrable.fintype_prod_dep (f := fun (_ : Fin m) (k : ℕ) ↦ z ^ k) fun j ↦
    integrable_pow_complex_geomFailMeasure (hqs j) (hz j)

/-- Complex probability-generating function of `geomSum` under `geomProdMeasure qs`. -/
theorem integral_pow_complex_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : ∀ j, qs j * ‖z‖ < 1) :
    ∫ ω, z ^ geomSum ω ∂geomProdMeasure qs =
      ∏ j : Fin m, (1 - (qs j : ℂ)) / (1 - (qs j : ℂ) * z) := by
  have hfun : (fun ω : Fin m → ℕ ↦ z ^ geomSum ω) =
      fun ω ↦ ∏ j : Fin m, z ^ ω j := by
    ext ω
    rw [geomSum_def, Finset.prod_pow_eq_pow_sum]
  rw [hfun, geomProdMeasure_def,
    integral_fintype_prod_eq_prod (fun (_ : Fin m) (k : ℕ) ↦ z ^ k)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact integral_pow_complex_geomFailMeasure (hqs j) (hz j)

/-- Integrability of $t^{\mathrm{geomSum}\,\omega}$ under `geomProdMeasure qs`. -/
theorem integrable_pow_real_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (ht : ∀ j, qs j * |t| < 1) :
    Integrable (fun ω : Fin m → ℕ ↦ t ^ geomSum ω) (geomProdMeasure qs) := by
  have hfun : (fun ω : Fin m → ℕ ↦ t ^ geomSum ω) =
      fun ω ↦ ∏ j : Fin m, t ^ ω j := by
    ext ω
    rw [geomSum_def, Finset.prod_pow_eq_pow_sum]
  rw [hfun, geomProdMeasure_def]
  exact Integrable.fintype_prod_dep (f := fun (_ : Fin m) (k : ℕ) ↦ t ^ k) fun j ↦
    integrable_pow_real_geomFailMeasure (hqs j) (ht j)

/-- Real probability-generating function of `geomSum` under `geomProdMeasure qs`. -/
theorem integral_pow_real_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (ht : ∀ j, qs j * |t| < 1) :
    ∫ ω, t ^ geomSum ω ∂geomProdMeasure qs =
      ∏ j : Fin m, (1 - qs j) / (1 - qs j * t) := by
  have hfun : (fun ω : Fin m → ℕ ↦ t ^ geomSum ω) =
      fun ω ↦ ∏ j : Fin m, t ^ ω j := by
    ext ω
    rw [geomSum_def, Finset.prod_pow_eq_pow_sum]
  rw [hfun, geomProdMeasure_def,
    integral_fintype_prod_eq_prod (fun (_ : Fin m) (k : ℕ) ↦ t ^ k)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact integral_pow_real_geomFailMeasure (hqs j) (ht j)

/-- Characteristic function of the real cast of `geomSum` under `geomProdMeasure qs`. -/
theorem charFun_map_cast_geomSum {m : ℕ} {qs : Fin m → ℝ} (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1)
    (θ : ℝ) :
    charFun ((geomProdMeasure qs).map (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ))) θ =
      ∏ j : Fin m, (1 - (qs j : ℂ)) / (1 - (qs j : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hindep : iIndepFun (fun (j : Fin m) (ω : Fin m → ℕ) ↦ (ω j : ℝ))
      (geomProdMeasure qs) := by
    rw [geomProdMeasure_def]
    exact iIndepFun_pi (X := fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦
      Measurable.of_discrete.aemeasurable
  have hfun : (fun ω : Fin m → ℕ ↦ (geomSum ω : ℝ)) =
      fun ω ↦ ∑ j : Fin m, (ω j : ℝ) := by
    ext ω
    simp [geomSum_def]
  have hmeas (j : Fin m) : AEMeasurable (fun ω : Fin m → ℕ ↦ (ω j : ℝ)) (geomProdMeasure qs) :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_pi_apply j)).aemeasurable
  rw [hfun, hindep.charFun_map_fun_sum_eq_prod hmeas, Finset.prod_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcoord : (fun ω : Fin m → ℕ ↦ (ω j : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ fun ω : Fin m → ℕ ↦ ω j := rfl
  rw [hcoord, ← Measure.map_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
    (measurable_pi_apply j), geomProdMeasure_def,
    (measurePreserving_eval (fun i ↦ geomFailMeasure (qs i)) j).map_eq,
    charFun_map_cast_geomFailMeasure (hqs j) θ]

/-- Complex exponential expectation $\mathbb{E}[e^{i \theta \,\mathrm{geomSum}}]$ under
`geomProdMeasure qs`. -/
theorem integral_exp_I_mul_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    ∫ ω, Complex.exp (Complex.I * θ * (geomSum ω : ℂ)) ∂geomProdMeasure qs =
      ∏ j : Fin m, (1 - (qs j : ℂ)) / (1 - (qs j : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hchar := charFun_map_cast_geomSum hqs θ
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)] at hchar
  refine Eq.trans ?_ hchar
  congr 1
  ext ω
  congr 1
  push_cast
  ring

/-- Adell's scaled geometric failure probabilities $q_j = q j / m$ for $j = 1, \dots, m$. -/
def adellQ (q : ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  q * (((j : ℕ) + 1 : ℝ) / (m : ℝ))

/-- Definitional unfolding of `adellQ`. -/
theorem adellQ_def (q : ℝ) (m : ℕ) (j : Fin m) :
    adellQ q m j = q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) :=
  rfl

/-- When $q \in [0, 1)$, all Adell parameters `adellQ q m j` lie in $[0, 1)$. -/
theorem adellQ_mem_Ico {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) (j : Fin m) :
    adellQ q m j ∈ Set.Ico (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.isLt)
  have hj_le : ((j : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hdiv_le : ((j : ℕ) + 1 : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).2 hj_le
  refine ⟨mul_nonneg hq.1 (by positivity), ?_⟩
  calc
    adellQ q m j = q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) := adellQ_def q m j
    _ ≤ q * 1 := mul_le_mul_of_nonneg_left hdiv_le hq.1
    _ = q := mul_one q
    _ < 1 := hq.2

/-- When $q \in (0, 1)$, all Adell parameters `adellQ q m j` lie in $(0, 1)$. -/
theorem adellQ_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (j : Fin m) :
    adellQ q m j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hico := adellQ_mem_Ico ⟨hq.1.le, hq.2⟩ m j
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.isLt)
  exact ⟨mul_pos hq.1 (div_pos (by positivity) hm_pos), hico.2⟩

/-- For $m \ge 1$, the last Adell parameter is $q$. -/
@[simp]
theorem adellQ_last (q : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    adellQ q m ⟨m - 1, Nat.sub_lt hm one_pos⟩ = q := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [adellQ_def]
  have hnum : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [hnum, div_self hm_ne, mul_one]

/-- Product measure on $\mathbb{N}^m$ for Adell's random variable
$W_m(q) = \sum_{j=1}^m X(qj/m)$. -/
def adellProdMeasure (m : ℕ) (q : ℝ) : Measure (Fin m → ℕ) :=
  geomProdMeasure (adellQ q m)

/-- Definitional unfolding of `adellProdMeasure`. -/
theorem adellProdMeasure_def (m : ℕ) (q : ℝ) :
    adellProdMeasure m q = geomProdMeasure (adellQ q m) :=
  rfl

/-- `adellProdMeasure m q` is a probability measure. -/
instance isProbabilityMeasure_adellProdMeasure (m : ℕ) (q : ℝ) :
    IsProbabilityMeasure (adellProdMeasure m q) := by
  rw [adellProdMeasure_def]
  infer_instance

/-- Failure probabilities $j / m$ for $j = 1, \dots, m - 1$ appearing in $V_{m-1}$. -/
def adellVQ (m : ℕ) (j : Fin (m - 1)) : ℝ :=
  ((j : ℕ) + 1 : ℝ) / (m : ℝ)

/-- Definitional unfolding of `adellVQ`. -/
theorem adellVQ_def (m : ℕ) (j : Fin (m - 1)) :
    adellVQ m j = ((j : ℕ) + 1 : ℝ) / (m : ℝ) :=
  rfl

/-- Every failure probability in `adellVQ m` lies in $(0, 1)$. -/
theorem adellVQ_mem_Ioo (m : ℕ) (j : Fin (m - 1)) :
    adellVQ m j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hj_lt_sub : (j : ℕ) < m - 1 := j.isLt
  have hj_lt : (j : ℕ) + 1 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  refine ⟨div_pos (by positivity) hm_pos, (div_lt_one hm_pos).2 ?_⟩
  exact_mod_cast hj_lt

/-- Every failure probability in `adellVQ m` lies in $[0, 1)$. -/
theorem adellVQ_mem_Ico (m : ℕ) (j : Fin (m - 1)) :
    adellVQ m j ∈ Set.Ico (0 : ℝ) 1 :=
  Set.Ioo_subset_Ico_self (adellVQ_mem_Ioo m j)

/-- Product measure on $\mathbb{N}^{m-1}$ for Adell's random variable
$V_{m-1} = \sum_{j=1}^{m-1} X(j/m)$. -/
def adellVProdMeasure (m : ℕ) : Measure (Fin (m - 1) → ℕ) :=
  geomProdMeasure (adellVQ m)

/-- Definitional unfolding of `adellVProdMeasure`. -/
theorem adellVProdMeasure_def (m : ℕ) :
    adellVProdMeasure m = geomProdMeasure (adellVQ m) :=
  rfl

/-- `adellVProdMeasure m` is a probability measure. -/
instance isProbabilityMeasure_adellVProdMeasure (m : ℕ) :
    IsProbabilityMeasure (adellVProdMeasure m) := by
  rw [adellVProdMeasure_def]
  infer_instance

/-- A family of $m$ independent geometric random variables with failure probabilities `qs` has
joint law `geomProdMeasure qs`. -/
theorem hasLaw_geomProdMeasure_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {qs : Fin m → ℝ} {X : Fin m → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ j : Fin m, HasLaw (X j) (geomFailMeasure (qs j)) P) :
    HasLaw (fun ω (j : Fin m) ↦ X j ω) (geomProdMeasure qs) P := by
  refine ⟨aemeasurable_pi_iff.2 fun j ↦ (hlaw j).aemeasurable, ?_⟩
  rw [hindep.map_fun_eq_pi_map fun j ↦ (hlaw j).aemeasurable, geomProdMeasure_def]
  exact congrArg Measure.pi (funext fun j ↦ (hlaw j).map_eq)

/-- The sum $\sum_{j=1}^m X_j$ of independent geometric random variables with failure
probabilities `qs` has the law of `geomSum` under `geomProdMeasure qs`. -/
theorem hasLaw_geomSum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {qs : Fin m → ℝ} {X : Fin m → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ j : Fin m, HasLaw (X j) (geomFailMeasure (qs j)) P) :
    HasLaw (fun ω ↦ ∑ j : Fin m, X j ω) ((geomProdMeasure qs).map geomSum) P := by
  have hpi := hasLaw_geomProdMeasure_of_iIndepFun hindep hlaw
  simpa only [Function.comp_def, geomSum_def] using
    (hasLaw_map (measurable_geomSum m).aemeasurable).comp hpi

end GeomSum

/-! ### Stirling Generating Function and Beta Taylor Remainder -/

section GeneratingAndTaylor

/-- Uniqueness of power-series coefficients for two series converging to the same function on an
open disk around `0` of positive radius `r`. -/
theorem eq_of_hasSum_pow {a b : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k ↦ a k * z ^ k) (f z))
    (hb : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k ↦ b k * z ^ k) (f z)) (k : ℕ) :
    a k = b k := by
  let ρ : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hρ_pos : (0 : ℝ) < ρ := half_pos hr
  have hρ_lt : (ρ : ℝ) < r := half_lt_self hr
  have hρ_norm : ‖((ρ : ℝ) : ℂ)‖ < r := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] using hρ_lt
  have hpow (c : ℕ → ℂ)
      (hc : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k ↦ c k * z ^ k) (f z)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    have hsum : Summable (fun n : ℕ ↦ c n * ((ρ : ℝ) : ℂ) ^ n) := (hc _ hρ_norm).summable
    have htend : Filter.Tendsto (fun n : ℕ ↦ ‖c n * ((ρ : ℝ) : ℂ) ^ n‖) Filter.atTop (𝓝 0) := by
      simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    have hle_rad : (ρ : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
      refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound C fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hterm := hC ⟨n, rfl⟩
      dsimp only at hterm
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] at hterm
      exact hterm
    refine ⟨(ρ : ℝ≥0∞), hle_rad, ENNReal.coe_pos.mpr hρ_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
      hc y (hy.trans hρ_lt)
  have hser := (hpow a ha).eq_formalMultilinearSeries (hpow b hb)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hser) k

/-- Shifted ordinary generating function for the Stirling numbers of the second kind:
$\sum_{k=0}^\infty S(m + k, m) z^k = \prod_{j=1}^m (1 - j z)^{-1}$ for $m \|z\| < 1$. -/
theorem hasSum_stirlingSecond_shifted (m : ℕ) {z : ℂ} (hz : (m : ℝ) * ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (Nat.stirlingSecond (m + k) m : ℂ) * z ^ k)
      (∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.univ_eq_empty, Finset.prod_empty]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun k ↦ ?_
    cases k <;> simp [Nat.stirlingSecond_succ_zero]
  | succ m ih =>
    have hm_norm : (m : ℝ) * ‖z‖ < 1 := by
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      exact (mul_le_mul_of_nonneg_right hm_le (norm_nonneg z)).trans_lt hz
    have h_ih := ih hm_norm
    have h_summ : Summable (fun k : ℕ ↦ (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℂ) * z ^ k) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg (m + 1)) (norm_nonneg z))
          hz).mul_left (((m + 1 : ℕ) : ℝ) ^ (m + 1))) fun k ↦ ?_
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      have hbd_nat : Nat.stirlingSecond (m + 1 + k) (m + 1) ≤ (m + 1) ^ (m + 1 + k) := by
        calc
          Nat.stirlingSecond (m + 1 + k) (m + 1)
              = 1 * Nat.stirlingSecond (m + 1 + k) (m + 1) := (one_mul _).symm
          _ ≤ (m + 1).factorial * Nat.stirlingSecond (m + 1 + k) (m + 1) :=
              Nat.mul_le_mul_right _ (Nat.factorial_pos (m + 1))
          _ ≤ (m + 1) ^ (m + 1 + k) :=
              Nat.factorial_mul_stirlingSecond_le_pow (m + 1 + k) (m + 1)
      have hbd : (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) ^ (m + 1 + k) := by exact_mod_cast hbd_nat
      calc
        (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℝ) * ‖z‖ ^ k ≤
            ((m + 1 : ℕ) : ℝ) ^ (m + 1 + k) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right hbd (pow_nonneg (norm_nonneg z) k)
        _ = ((m + 1 : ℕ) : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * ‖z‖) ^ k := by
          rw [pow_add, mul_pow]
          ring
    have h_summ_shift :
        Summable (fun k : ℕ ↦ (Nat.stirlingSecond (m + 1 + (k + 1)) (m + 1) : ℂ) * z ^ (k + 1)) :=
      (summable_nat_add_iff 1).2 h_summ
    have h_summ_mul :
        Summable (fun k : ℕ ↦
          (((m + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℂ)) * z ^ (k + 1)) := by
      simpa only [pow_succ', mul_assoc, mul_left_comm] using
        h_summ.mul_left (((m + 1 : ℕ) : ℂ) * z)
    set G : ℂ := ∑' k : ℕ, (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℂ) * z ^ k
    have hG_split :
        G = 1 + ∑' k : ℕ, (Nat.stirlingSecond (m + 1 + (k + 1)) (m + 1) : ℂ) * z ^ (k + 1) := by
      dsimp only [G]
      rw [h_summ.tsum_eq_zero_add]
      simp [Nat.stirlingSecond_self]
    have hG_mul :
        (((m + 1 : ℕ) : ℂ) * z) * G =
          ∑' k : ℕ,
            (((m + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℂ)) * z ^ (k + 1) := by
      rw [← h_summ.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ']
      ring
    have h_rec (k : ℕ) :
        (Nat.stirlingSecond (m + 1 + (k + 1)) (m + 1) : ℂ) * z ^ (k + 1) -
            (((m + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℂ)) * z ^ (k + 1) =
          (Nat.stirlingSecond (m + (k + 1)) m : ℂ) * z ^ (k + 1) := by
      have heq1 : m + 1 + (k + 1) = m + 1 + k + 1 := by omega
      have heq2 : m + (k + 1) = m + 1 + k := by omega
      have hcast : (Nat.stirlingSecond (m + 1 + k + 1) (m + 1) : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℂ) +
            (Nat.stirlingSecond (m + 1 + k) m : ℂ) := by
        exact_mod_cast Nat.stirlingSecond_succ_succ (m + 1 + k) m
      rw [heq1, heq2, hcast]
      ring
    have h_diff : (1 - (((m + 1 : ℕ) : ℂ) * z)) * G =
        ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹ := by
      calc
        (1 - (((m + 1 : ℕ) : ℂ) * z)) * G = G - (((m + 1 : ℕ) : ℂ) * z) * G := by ring
        _ = 1 + (∑' k : ℕ, (Nat.stirlingSecond (m + 1 + (k + 1)) (m + 1) : ℂ) * z ^ (k + 1) -
              ∑' k : ℕ, (((m + 1 : ℕ) : ℂ) *
                (Nat.stirlingSecond (m + 1 + k) (m + 1) : ℂ)) * z ^ (k + 1)) := by
            nth_rw 1 [hG_split]
            rw [hG_mul]
            ring
        _ = 1 + ∑' k : ℕ, (Nat.stirlingSecond (m + (k + 1)) m : ℂ) * z ^ (k + 1) := by
            rw [← h_summ_shift.tsum_sub h_summ_mul]
            simp_rw [h_rec]
        _ = ∑' k : ℕ, (Nat.stirlingSecond (m + k) m : ℂ) * z ^ k := by
            rw [h_ih.summable.tsum_eq_zero_add]
            simp [Nat.stirlingSecond_self]
        _ = ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹ := h_ih.tsum_eq
    have hden_ne : (1 - (((m + 1 : ℕ) : ℂ) * z)) ≠ 0 := by
      intro h0
      have hnorm1 : ‖((m + 1 : ℕ) : ℂ) * z‖ = 1 := by
        rw [← sub_eq_zero.1 h0]
        simp
      rw [norm_mul, Complex.norm_natCast] at hnorm1
      linarith
    have hG_eq : G = (1 - (((m + 1 : ℕ) : ℂ) * z))⁻¹ *
        ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹ := by
      rw [← h_diff, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
    rw [Fin.prod_univ_castSucc, mul_comm]
    have hlast : (1 - ((((Fin.last m : Fin (m + 1)) : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹ =
        (1 - (((m + 1 : ℕ) : ℂ) * z))⁻¹ := by
      simp [Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [hlast, ← hG_eq]
    exact h_summ.hasSum

/-- Ordinary generating function for `Nat.stirlingSecond (m + k) m` on $m \|z\| < 1$. -/
theorem hasSum_stirlingSecond_ogf_add (m : ℕ) {z : ℂ} (hz : (m : ℝ) * ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (Nat.stirlingSecond (m + k) m : ℂ) * z ^ (m + k))
      (z ^ m / ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)) := by
  have hshift := (hasSum_stirlingSecond_shifted m hz).mul_left (z ^ m)
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine hshift.congr_fun fun k ↦ ?_
  rw [pow_add]
  ring

/-- Ordinary generating function for `Nat.stirlingSecond j m` on $m \|z\| < 1$:
$\sum_{j=0}^\infty S(j, m) z^j = z^m / \prod_{j=1}^m (1 - j z)$. -/
theorem hasSum_stirlingSecond_ogf (m : ℕ) {z : ℂ} (hz : (m : ℝ) * ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ (Nat.stirlingSecond j m : ℂ) * z ^ j)
      (z ^ m / ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)) := by
  have hinj : Function.Injective (fun k : ℕ ↦ m + k) := add_right_injective m
  refine (hinj.hasSum_iff fun j hj ↦ ?_).1 (hasSum_stirlingSecond_ogf_add m hz)
  have hlt : j < m := by
    by_contra hge
    push Not at hge
    exact hj ⟨j - m, Nat.add_sub_cancel' hge⟩
  simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

/-- `tsum` form of the ordinary generating function for `Nat.stirlingSecond`. -/
theorem tsum_stirlingSecond_ogf (m : ℕ) {z : ℂ} (hz : (m : ℝ) * ‖z‖ < 1) :
    (∑' j : ℕ, (Nat.stirlingSecond j m : ℂ) * z ^ j) =
      z ^ m / ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z) :=
  (hasSum_stirlingSecond_ogf m hz).tsum_eq

/-- Integral form of an expectation against `betaMeasure 1 (k : ℝ)` for $k \ge 1$. -/
theorem integral_betaMeasure_one_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (f : ℝ → E) :
    ∫ x : ℝ, f x ∂betaMeasure 1 (k : ℝ) =
      ∫ x in (0 : ℝ)..1, ((k : ℝ) * (1 - x) ^ (k - 1)) • f x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hbeta : ProbabilityTheory.beta 1 (k : ℝ) = (k : ℝ)⁻¹ := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul, add_comm,
      Real.Gamma_add_one hk_pos.ne']
    have hgk : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    field_simp [hgk, hk_pos.ne']
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul one_pos hk_pos,
    hbeta, one_div, inv_inv, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hk1 : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [sub_self (1 : ℝ), Real.rpow_zero, one_mul, hk1, Real.rpow_natCast, smul_smul]

/-- Complex exponential integrability against `betaMeasure 1 (k : ℝ)`. -/
theorem integrable_complex_exp_mul_betaMeasure {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) (betaMeasure 1 (k : ℝ)) := by
  have _ := isProbabilityMeasureBeta one_pos (Nat.cast_pos.2 hk)
  refine (integrable_const (Real.exp ‖z‖)).mono' (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 (k : ℝ)] with x hx
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hre : (z * (x : ℂ)).re = z.re * x := by
    simp [Complex.mul_re]
  rw [hre]
  calc
    z.re * x ≤ |z.re| * |x| := le_abs_self _ |>.trans_eq (abs_mul _ _)
    _ ≤ ‖z‖ * 1 := mul_le_mul (Complex.abs_re_le_norm z)
      (by rw [abs_of_nonneg hx.1]; exact hx.2) (abs_nonneg x) (norm_nonneg z)
    _ = ‖z‖ := mul_one _

private lemma beta_taylor_step {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (∫ x in (0 : ℝ)..1, (((k : ℝ) * (1 - x) ^ (k - 1)) : ℝ) • Complex.exp (z * (x : ℂ))) =
      1 + (z / ((k + 1 : ℕ) : ℂ)) *
        ∫ x in (0 : ℝ)..1,
          ((((k + 1 : ℕ) : ℝ) * (1 - x) ^ k) : ℝ) • Complex.exp (z * (x : ℂ)) := by
  let u : ℝ → ℂ := fun x ↦ -(((1 - x) ^ k : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun x ↦ (((k : ℝ) * (1 - x) ^ (k - 1) : ℝ) : ℂ)
  let v : ℝ → ℂ := fun x ↦ Complex.exp (z * (x : ℂ))
  let v' : ℝ → ℂ := fun x ↦ z * Complex.exp (z * (x : ℂ))
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
    intro x _
    have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ k) ((k : ℝ) * (1 - x) ^ (k - 1) * (-1)) x :=
      h1x.pow k
    have hneg : HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ k)) ((k : ℝ) * (1 - x) ^ (k - 1)) x := by
      simpa only [mul_neg_one, neg_neg] using hpow.fun_neg
    simpa only [u, u', Complex.ofReal_neg] using hneg.ofReal_comp
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
    intro x _
    have hid : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul z
    simpa only [v, v', mul_comm z] using hid.cexp
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous u').intervalIntegrable 0 1)
    ((by fun_prop : Continuous v').intervalIntegrable 0 1)
  have hu1 : u 1 = 0 := by simp [u, zero_pow (by omega : k ≠ 0)]
  have hu0 : u 0 = -1 := by simp [u]
  have hv0 : v 0 = 1 := by simp [v]
  rw [hu1, hu0, hv0, zero_mul, neg_one_mul, zero_sub, neg_neg] at h_ibp
  have hlhs : ∫ x in (0 : ℝ)..1, u x * v' x =
      -(z * ∫ x in (0 : ℝ)..1, (((1 - x) ^ k : ℝ) : ℂ) * Complex.exp (z * (x : ℂ))) := by
    have hfun : (fun x : ℝ ↦ u x * v' x) =
        fun x ↦ (-z) * ((((1 - x) ^ k : ℝ) : ℂ) * Complex.exp (z * (x : ℂ))) := by
      ext x
      dsimp only [u, v']
      ring
    rw [hfun, intervalIntegral.integral_const_mul, neg_mul]
  have hrhs_left :
      ∫ x in (0 : ℝ)..1, u' x * v x =
        ∫ x in (0 : ℝ)..1, ((k : ℝ) * (1 - x) ^ (k - 1)) • Complex.exp (z * (x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [u', v, Complex.real_smul]
  have hrhs_next :
      ∫ x in (0 : ℝ)..1, ((((k + 1 : ℕ) : ℝ) * (1 - x) ^ k)) • Complex.exp (z * (x : ℂ)) =
        ((k + 1 : ℕ) : ℂ) *
          ∫ x in (0 : ℝ)..1, (((1 - x) ^ k : ℝ) : ℂ) * Complex.exp (z * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  rw [hlhs, hrhs_left] at h_ibp
  have heq : ∫ x in (0 : ℝ)..1, ((k : ℝ) * (1 - x) ^ (k - 1)) • Complex.exp (z * (x : ℂ)) =
      1 + z * ∫ x in (0 : ℝ)..1, (((1 - x) ^ k : ℝ) : ℂ) * Complex.exp (z * (x : ℂ)) := by
    linear_combination h_ibp
  rw [heq, hrhs_next]
  field_simp [hk1_ne]

/-- Taylor's formula with Beta-distributed integral remainder for the complex exponential:
for every $k \ge 1$ and $z \in \mathbb{C}$,
$$e^z = \sum_{j=0}^{k-1} \frac{z^j}{j!}
  + \frac{z^k}{k!} \int_0^1 e^{zx} \, \mathrm{Beta}(1, k)(\mathrm{d}x).$$ -/
theorem cexp_eq_sum_add_integral_betaMeasure {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    Complex.exp z =
      (∑ j ∈ Finset.range k, z ^ j / (j.factorial : ℂ)) +
        (z ^ k / (k.factorial : ℂ)) *
          ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure 1 (k : ℝ) := by
  rw [integral_betaMeasure_one_nat hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.sub_self, mul_one, one_smul]
    by_cases hz : z = 0
    · simp [hz]
    · have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ z⁻¹ * Complex.exp (z * (t : ℂ)))
            (Complex.exp (z * (x : ℂ))) x := by
        intro x _
        have hid : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).const_mul z
        have hcexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)))
            (Complex.exp (z * (x : ℂ)) * z) x := hid.cexp
        have hmul := hcexp.const_mul z⁻¹
        refine hmul.congr_deriv ?_
        rw [mul_left_comm, inv_mul_cancel₀ hz, mul_one]
      have hcont : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp [hz]
      ring
  | succ m ih =>
    have hk_ge : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hstep := beta_taylor_step hk_ge z
    have h_ih := ih hk_ge
    rw [Finset.sum_range_succ, h_ih, hstep]
    have hm1 : m + 1 + 1 = (m + 1) + 1 := rfl
    rw [hm1, Nat.factorial_succ (m + 1), pow_succ']
    push_cast
    have hfac_ne : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (m + 1))
    have hm_ne : ((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero (m + 1))
    field_simp [hfac_ne, hm_ne]
    ring

end GeneratingAndTaylor

end

end Papers.arxiv_2407_08246
