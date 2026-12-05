module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, "On the tensorization of
   the variational distance", arXiv:2409.10368, https://arxiv.org/abs/2409.10368, DOI:
   https://doi.org/10.1214/25-ecp680. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2409_10368.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2409_10368.ElementaryBounds

/-!
# Symmetric Bernoulli Product Total-Variation Upper Bound (`arXiv:2409.10368`)

Upper bound on the normalized total-variation distance between conjugate finite product Bernoulli
distributions `bernoulliProductMeasure p` and
`bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)` for any finite index type `ι` and
`p : ι → unitInterval`, proved under standard Lean axioms together with unconditional proofs of the
Section 2.5 min-sum exponential lower bound, the hyperbolic reparametrization inequality, and the
counterexample plus repaired partial-derivative formula for `F(t₁, t₂)`.

## Main declarations

* `Papers.arxiv_2409_10368.probTvDist_bernoulliProduct_symm_le`: upper bound on
  `probTvDist (bernoulliProductMeasure p)` against its conjugate in terms of the `ℓ²` norm
  `‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖` for every finite index
  type `ι` and every `p : ι → unitInterval`.
* `Papers.arxiv_2409_10368.probTvDist_bernoulliProduct_symm_le_norm_marginalTvSeq`: equivalent
  formulation bounding the conjugate product total-variation distance by `‖marginalTvSeq ...‖`.
* `Papers.arxiv_2409_10368.bernoulliProduct_symm_sum_min_ge`: unconditional proof via Rademacher
  Jensen and Cauchy–Schwarz of the Section 2.5 min-sum lower bound
  `(∏ i, 2 * √(p_i * (1 - p_i))) * exp (-(1 / 2) * √(∑ i, (log (p_i / (1 - p_i)))²)) ≤
  ∑ ω, min (Ber(p)(ω)) (Ber(1 - p)(ω))` for `0 < p_i < 1`.
* `Papers.arxiv_2409_10368.one_sub_exp_neg_sum_log_cosh_sub_sqrt_le`: unconditional proof of the
  Section 2.5 hyperbolic inequality
  `1 - exp (-∑ i, log (cosh t_i) - √(∑ i, t_i²)) ≤ √(∑ i, tanh² t_i)` for `t_i ≥ 0`.
* `Papers.arxiv_2409_10368.exists_nontrivial_symm_ub_witness`: concrete nontrivial witness on
  `Fin 2` showing strict positivity and strict separation from the `ℓ²` upper bound.
* `Papers.arxiv_2409_10368.symmUb_partial_deriv_formula_counterexample`,
  `Papers.arxiv_2409_10368.hasDerivAt_symmUb_bivariate`: interior counterexample at
  `(t₁, t₂) = (1, 1)` documenting the sign discrepancy in the displayed partial derivative formula
  for `F(t₁, t₂)` in Section 2.5 (`ell2tv-arxiv.tex`, lines 1511–1536) together with the exact
  repaired partial-derivative formula.

## Source correspondence

* `ell2tv-arxiv.tex` (`arXiv:2409.10368`,
  lines 630–642 and Section 2.5, lines 1437–1545):
  `probTvDist_bernoulliProduct_symm_le`, `probTvDist_bernoulliProduct_symm_le_norm_marginalTvSeq`,
  `bernoulliProduct_symm_sum_min_ge`, `one_sub_exp_neg_sum_log_cosh_sub_sqrt_le`,
  `exists_nontrivial_symm_ub_witness`, `symmUb_partial_deriv_formula_counterexample`,
  `hasDerivAt_symmUb_bivariate`.

## Formalization Notes

The statement `\label{thm:symm-ub}` (lines 630–642) holds unconditionally for all
`p ∈ [0, 1]^n`. In Section 2.5 (lines 1511–1536), differentiating the second term
`exp (-∑_{i=1}^2 log cosh t_i - √(t₁² + t₂²))` of `F(t₁, t₂)` with respect to `t₁` introduces a
minus sign omitted in the displayed formula on lines 1529–1535
(`symmUb_partial_deriv_formula_counterexample` at `(t₁, t₂) = (1, 1)` and repaired derivative
`hasDerivAt_symmUb_bivariate`). Both `\label{thm:symm-ub}` (`probTvDist_bernoulliProduct_symm_le`)
and the cited `[Kontorovich 2024]` min-sum bound (`bernoulliProduct_symm_sum_min_ge`) plus the
hyperbolic inequality (`one_sub_exp_neg_sum_log_cosh_sub_sqrt_le`) are proved unconditionally under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_10368

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_cons_self a s)
    have ha1 : 0 ≤ 1 - x a := sub_nonneg.mpr (hx1 a (Finset.mem_cons_self a s))
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi ↦ hx0 i (Finset.mem_cons_of_mem hi)
    have hstep := mul_le_mul_of_nonneg_left
      (ih (fun i hi ↦ hx0 i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hx1 i (Finset.mem_cons_of_mem hi))) ha1
    nlinarith

private lemma hellingerAffinity_bernoulliProduct {ι : Type*} [Fintype ι]
    (p q : ι → unitInterval) :
    InformationTheory.hellingerAffinity (bernoulliProductMeasure p) (bernoulliProductMeasure q) =
      ∏ i : ι, InformationTheory.hellingerAffinity
        (bernoulliMeasure (1 : Fin 2) 0 (p i)) (bernoulliMeasure (1 : Fin 2) 0 (q i)) := by
  classical
  rw [InformationTheory.hellingerAffinity_eq_sum_sqrt]
  calc
    ∑ x : ι → Fin 2,
        √((bernoulliProductMeasure p).real {x} * (bernoulliProductMeasure q).real {x})
        = ∑ x : ι → Fin 2, ∏ i : ι,
            √((bernoulliMeasure (1 : Fin 2) 0 (p i)).real {x i} *
              (bernoulliMeasure (1 : Fin 2) 0 (q i)).real {x i}) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [bernoulliProductMeasure_real_singleton, bernoulliProductMeasure_real_singleton,
            ← Finset.prod_mul_distrib,
            Real.sqrt_prod _ fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg]
    _ = ∏ i : ι, ∑ b : Fin 2,
            √((bernoulliMeasure (1 : Fin 2) 0 (p i)).real {b} *
              (bernoulliMeasure (1 : Fin 2) 0 (q i)).real {b}) :=
          (Fintype.prod_sum fun i (b : Fin 2) ↦
            √((bernoulliMeasure (1 : Fin 2) 0 (p i)).real {b} *
              (bernoulliMeasure (1 : Fin 2) 0 (q i)).real {b})).symm
    _ = ∏ i : ι, InformationTheory.hellingerAffinity
            (bernoulliMeasure (1 : Fin 2) 0 (p i)) (bernoulliMeasure (1 : Fin 2) 0 (q i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact (InformationTheory.hellingerAffinity_eq_sum_sqrt _ _).symm

private lemma hellingerAffinity_bernoulli_symm (r : unitInterval) :
    InformationTheory.hellingerAffinity
        (bernoulliMeasure (1 : Fin 2) 0 r)
        (bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm r)) =
      2 * √((r : ℝ) * (1 - (r : ℝ))) := by
  rw [InformationTheory.hellingerAffinity_eq_sum_sqrt, Fin.sum_univ_two]
  change √((bernoulliMeasure (1 : Fin 2) (0 : Fin 2) r).real {0} *
        (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) (unitInterval.symm r)).real {0}) +
      √((bernoulliMeasure (1 : Fin 2) (0 : Fin 2) r).real {1} *
        (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) (unitInterval.symm r)).real {1}) =
    2 * √((r : ℝ) * (1 - (r : ℝ)))
  rw [bernoulliMeasure_fin2_real_zero, bernoulliMeasure_fin2_real_zero,
    bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one, unitInterval.coe_symm_eq]
  have h0 : (1 - (r : ℝ)) * (1 - (1 - (r : ℝ))) = (r : ℝ) * (1 - (r : ℝ)) := by ring
  rw [h0, two_mul]

private lemma hellingerAffinity_bernoulli_symm_sq (r : unitInterval) :
    InformationTheory.hellingerAffinity
        (bernoulliMeasure (1 : Fin 2) 0 r)
        (bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm r)) ^ 2 =
      1 - ((r : ℝ) - (unitInterval.symm r : ℝ)) ^ 2 := by
  rw [hellingerAffinity_bernoulli_symm, mul_pow,
    Real.sq_sqrt (mul_nonneg (unitInterval.nonneg r) (sub_nonneg.mpr (unitInterval.le_one r))),
    unitInterval.coe_symm_eq]
  ring

private lemma probTvDist_bernoulliProduct_symm_sq_le {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    probTvDist (bernoulliProductMeasure p)
        (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ^ 2 ≤
      1 - ∏ i : ι, (1 - ((p i : ℝ) - (unitInterval.symm (p i) : ℝ)) ^ 2) := by
  let q : ι → unitInterval := fun i ↦ unitInterval.symm (p i)
  have htv := InformationTheory.tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity
    (bernoulliProductMeasure p) (bernoulliProductMeasure q)
  have hha : InformationTheory.hellingerAffinity
      (bernoulliProductMeasure p) (bernoulliProductMeasure q) ^ 2 =
      ∏ i : ι, (1 - ((p i : ℝ) - (q i : ℝ)) ^ 2) := by
    rw [hellingerAffinity_bernoulliProduct, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ hellingerAffinity_bernoulli_symm_sq (p i)
  have hsq : probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ^ 2 =
      (1 / 4 : ℝ) * tvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ^ 2 := by
    rw [probTvDist_def]
    ring
  linarith [htv, hha, hsq]

/-- **Symmetric Bernoulli product total-variation upper bound**: for any finite index type `ι`
and parameter family `p : ι → unitInterval`, the normalized total-variation distance between
`bernoulliProductMeasure p` and `bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)` is at
most the `ℓ²` norm `‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖`. -/
theorem probTvDist_bernoulliProduct_symm_le {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    probTvDist (bernoulliProductMeasure p)
        (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ≤
      ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖ := by
  let x : ι → ℝ := fun i ↦ ((p i : ℝ) - (unitInterval.symm (p i) : ℝ)) ^ 2
  have hx0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ x i := fun i _ ↦ sq_nonneg _
  have hx1 : ∀ i ∈ (Finset.univ : Finset ι), x i ≤ 1 := fun i _ ↦ by
    dsimp [x]
    nlinarith [unitInterval.nonneg (p i), unitInterval.le_one (p i)]
  have hw := one_sub_sum_le_prod_one_sub (Finset.univ : Finset ι) hx0 hx1
  have hsq : probTvDist (bernoulliProductMeasure p)
      (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ^ 2 ≤ ∑ i : ι, x i := by
    linarith [probTvDist_bernoulliProduct_symm_sq_le p]
  calc
    probTvDist (bernoulliProductMeasure p)
        (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i))
        = √(probTvDist (bernoulliProductMeasure p)
            (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ^ 2) :=
          (Real.sqrt_sq (probTvDist_nonneg _ _)).symm
    _ ≤ √(∑ i : ι, x i) := Real.sqrt_le_sqrt hsq
    _ = ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖ := by
          rw [PiLp.norm_eq_of_L2]
          simp [x, Real.norm_eq_abs, sq_abs]

/-- **Symmetric Bernoulli product bound in terms of the marginal TV vector**: for any finite
index type `ι` and `p : ι → unitInterval`, the conjugate product total-variation distance
`probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i))`
is at most the Euclidean norm of
`marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
  (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm (p i)))`. -/
theorem probTvDist_bernoulliProduct_symm_le_norm_marginalTvSeq
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    probTvDist (bernoulliProductMeasure p)
        (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ≤
      ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm (p i)))‖ := by
  refine (probTvDist_bernoulliProduct_symm_le p).trans_eq ?_
  rw [marginalTvSeq_bernoulli, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Concrete nontrivial witness on `Fin 2` (`p = ![3 / 4, 3 / 4]`) showing that the symmetric
Bernoulli product total-variation distance is strictly positive and strictly smaller than the
`ℓ²` parameter-difference norm
`‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖`. -/
theorem exists_nontrivial_symm_ub_witness :
    ∃ p : Fin 2 → unitInterval,
      0 < probTvDist (bernoulliProductMeasure p)
          (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ∧
        probTvDist (bernoulliProductMeasure p)
          (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) <
          ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖ := by
  let p : Fin 2 → unitInterval := ![⟨3 / 4, by norm_num⟩, ⟨3 / 4, by norm_num⟩]
  let q : Fin 2 → unitInterval := fun i ↦ unitInterval.symm (p i)
  refine ⟨p, ?_, ?_⟩
  · let x : Fin 2 → Fin 2 := fun _ ↦ 1
    have hP : (bernoulliProductMeasure p).real {x} = 9 / 16 := by
      rw [bernoulliProductMeasure_real_singleton, Fin.prod_univ_two]
      dsimp only [x]
      rw [bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hQ : (bernoulliProductMeasure q).real {x} = 1 / 16 := by
      rw [bernoulliProductMeasure_real_singleton, Fin.prod_univ_two]
      dsimp only [x]
      rw [bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
      simp only [q, p, Matrix.cons_val_zero, Matrix.cons_val_one, unitInterval.coe_symm_eq]
      norm_num
    have hle := abs_measureReal_sub_le_probTvDist (bernoulliProductMeasure p)
      (bernoulliProductMeasure q) (measurableSet_singleton x)
    rw [hP, hQ] at hle
    norm_num at hle
    linarith
  · have htv_sq : probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ^ 2 ≤
        7 / 16 := by
      have h := probTvDist_bernoulliProduct_symm_sq_le p
      rw [Fin.prod_univ_two] at h
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        unitInterval.coe_symm_eq] at h ⊢
      linarith
    have hnorm_sq :
        ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖ ^ 2 = 1 / 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, unitInterval.coe_symm_eq,
        Real.norm_eq_abs]
      norm_num
    have hlt_sq :
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ^ 2 <
          ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ)‖ ^ 2 := by
      linarith
    nlinarith [probTvDist_nonneg (bernoulliProductMeasure p) (bernoulliProductMeasure q),
      norm_nonneg (WithLp.toLp 2 fun i ↦ (p i : ℝ) - (unitInterval.symm (p i) : ℝ))]

/-- Interior counterexample at `(t₁, t₂) = (1, 1)` (`0 < t₁ ∧ 0 < t₂`, with strictly positive
denominators) showing that for the bivariate function
`F(t₁, t₂) = √(tanh² t₁ + tanh² t₂) + exp (-(log cosh t₁ + log cosh t₂) - √(t₁² + t₂²)) - 1`,
differentiating the exponential term with respect to `t₁` produces a negative sign on the first
summand rather than the positive sign in the displayed expression. -/
theorem symmUb_partial_deriv_formula_counterexample :
    let F : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
      √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2) +
        Real.exp (-(Real.log (Real.cosh t₁) + Real.log (Real.cosh t₂)) - √(t₁ ^ 2 + t₂ ^ 2)) - 1
    let displayedFormula : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
      (Real.cosh t₁)⁻¹ *
        ((Real.exp (-√(t₁ ^ 2 + t₂ ^ 2)) * (Real.cosh t₂)⁻¹ *
            (√(t₁ ^ 2 + t₂ ^ 2) * Real.tanh t₁ + t₁)) / √(t₁ ^ 2 + t₂ ^ 2) +
          (Real.tanh t₁ * (Real.cosh t₁)⁻¹) / √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2))
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧
      0 < √(t₁ ^ 2 + t₂ ^ 2) ∧ 0 < √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2) ∧
      ¬ HasDerivAt (fun s ↦ F s t₂) (displayedFormula t₁ t₂) t₁ := by
  let F : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
    √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2) +
      Real.exp (-(Real.log (Real.cosh t₁) + Real.log (Real.cosh t₂)) - √(t₁ ^ 2 + t₂ ^ 2)) - 1
  let displayedFormula : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
    (Real.cosh t₁)⁻¹ *
      ((Real.exp (-√(t₁ ^ 2 + t₂ ^ 2)) * (Real.cosh t₂)⁻¹ *
          (√(t₁ ^ 2 + t₂ ^ 2) * Real.tanh t₁ + t₁)) / √(t₁ ^ 2 + t₂ ^ 2) +
        (Real.tanh t₁ * (Real.cosh t₁)⁻¹) / √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2))
  have hcosh : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have htanh : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh hcosh
  have hrad_pos : 0 < (1 : ℝ) ^ 2 + 1 ^ 2 := by norm_num
  have htanh_sq_pos : 0 < Real.tanh 1 ^ 2 + Real.tanh 1 ^ 2 := by positivity
  refine ⟨1, 1, one_pos, one_pos, Real.sqrt_pos.mpr hrad_pos, Real.sqrt_pos.mpr htanh_sq_pos, ?_⟩
  have hd_term1 : HasDerivAt (fun s : ℝ ↦ √(Real.tanh s ^ 2 + Real.tanh 1 ^ 2))
      ((2 * Real.tanh 1 ^ (2 - 1) * (1 / Real.cosh 1 ^ 2)) /
        (2 * √(Real.tanh 1 ^ 2 + Real.tanh 1 ^ 2))) 1 :=
    (((Real.hasDerivAt_tanh 1).pow 2).add_const (Real.tanh 1 ^ 2)).sqrt htanh_sq_pos.ne'
  have hd_logcosh : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh s) + Real.log (Real.cosh 1))
      (Real.sinh 1 / Real.cosh 1) 1 :=
    ((Real.hasDerivAt_cosh 1).log hcosh.ne').add_const (Real.log (Real.cosh 1))
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ √(s ^ 2 + 1 ^ 2))
      ((2 * (1 : ℝ) ^ (2 - 1) * 1) / (2 * √((1 : ℝ) ^ 2 + 1 ^ 2))) 1 :=
    (((hasDerivAt_id (1 : ℝ)).pow 2).add_const (1 ^ 2)).sqrt hrad_pos.ne'
  have hd_exp : HasDerivAt
      (fun s : ℝ ↦
        Real.exp (-(Real.log (Real.cosh s) + Real.log (Real.cosh 1)) - √(s ^ 2 + 1 ^ 2)))
      (Real.exp (-(Real.log (Real.cosh 1) + Real.log (Real.cosh 1)) - √((1 : ℝ) ^ 2 + 1 ^ 2)) *
        (-(Real.sinh 1 / Real.cosh 1) -
          (2 * (1 : ℝ) ^ (2 - 1) * 1) / (2 * √((1 : ℝ) ^ 2 + 1 ^ 2)))) 1 :=
    (hd_logcosh.neg.sub hd_sqrt).exp
  have hd_F : HasDerivAt (fun s : ℝ ↦ F s 1)
      ((2 * Real.tanh 1 ^ (2 - 1) * (1 / Real.cosh 1 ^ 2)) /
          (2 * √(Real.tanh 1 ^ 2 + Real.tanh 1 ^ 2)) +
        Real.exp (-(Real.log (Real.cosh 1) + Real.log (Real.cosh 1)) - √((1 : ℝ) ^ 2 + 1 ^ 2)) *
          (-(Real.sinh 1 / Real.cosh 1) -
            (2 * (1 : ℝ) ^ (2 - 1) * 1) / (2 * √((1 : ℝ) ^ 2 + 1 ^ 2)))) 1 :=
    (hd_term1.add hd_exp).sub_const 1
  intro hclaimed
  have heq := hd_F.unique hclaimed
  have hexp_split :
      Real.exp (-(Real.log (Real.cosh 1) + Real.log (Real.cosh 1)) - √((1 : ℝ) ^ 2 + 1 ^ 2)) =
        (Real.cosh 1)⁻¹ * (Real.cosh 1)⁻¹ * Real.exp (-√((1 : ℝ) ^ 2 + 1 ^ 2)) := by
    have harg : -(Real.log (Real.cosh 1) + Real.log (Real.cosh 1)) - √((1 : ℝ) ^ 2 + 1 ^ 2) =
        -Real.log (Real.cosh 1) + -Real.log (Real.cosh 1) + -√((1 : ℝ) ^ 2 + 1 ^ 2) := by ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hcosh]
  rw [hexp_split, ← Real.tanh_eq_sinh_div_cosh] at heq
  dsimp only [displayedFormula] at heq
  have hsqrt_pos : 0 < √((1 : ℝ) ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have htanh_rad_pos : 0 < √(Real.tanh 1 ^ 2 + Real.tanh 1 ^ 2) := Real.sqrt_pos.mpr htanh_sq_pos
  have hfirst_pos : 0 < (Real.cosh 1)⁻¹ *
      ((Real.exp (-√((1 : ℝ) ^ 2 + 1 ^ 2)) * (Real.cosh 1)⁻¹ *
          (√((1 : ℝ) ^ 2 + 1 ^ 2) * Real.tanh 1 + 1)) / √((1 : ℝ) ^ 2 + 1 ^ 2)) := by
    positivity
  have hdiff :
      (Real.cosh 1)⁻¹ *
          ((Real.exp (-√((1 : ℝ) ^ 2 + 1 ^ 2)) * (Real.cosh 1)⁻¹ *
              (√((1 : ℝ) ^ 2 + 1 ^ 2) * Real.tanh 1 + 1)) / √((1 : ℝ) ^ 2 + 1 ^ 2) +
            (Real.tanh 1 * (Real.cosh 1)⁻¹) / √(Real.tanh 1 ^ 2 + Real.tanh 1 ^ 2)) -
        ((2 * Real.tanh 1 ^ (2 - 1) * (1 / Real.cosh 1 ^ 2)) /
            (2 * √(Real.tanh 1 ^ 2 + Real.tanh 1 ^ 2)) +
          (Real.cosh 1)⁻¹ * (Real.cosh 1)⁻¹ * Real.exp (-√((1 : ℝ) ^ 2 + 1 ^ 2)) *
            (-Real.tanh 1 - (2 * (1 : ℝ) ^ (2 - 1) * 1) / (2 * √((1 : ℝ) ^ 2 + 1 ^ 2)))) =
      2 * ((Real.cosh 1)⁻¹ *
        ((Real.exp (-√((1 : ℝ) ^ 2 + 1 ^ 2)) * (Real.cosh 1)⁻¹ *
            (√((1 : ℝ) ^ 2 + 1 ^ 2) * Real.tanh 1 + 1)) / √((1 : ℝ) ^ 2 + 1 ^ 2))) := by
    have hc_ne : Real.cosh 1 ≠ 0 := hcosh.ne'
    have hs_ne : √((1 : ℝ) ^ 2 + 1 ^ 2) ≠ 0 := hsqrt_pos.ne'
    have ht_ne : √(Real.tanh 1 ^ 2 + Real.tanh 1 ^ 2) ≠ 0 := htanh_rad_pos.ne'
    field_simp
    ring
  linarith

/-- **Repaired partial-derivative formula for Section 2.5**: for any `0 < t₁` and `t₂ : ℝ`, the
partial derivative of
`F(s, t₂) = √(tanh² s + tanh² t₂) + exp (-(log cosh s + log cosh t₂) - √(s² + t₂²)) - 1` at `t₁`
has a minus sign on the exponential summand rather than the printed plus sign. -/
theorem hasDerivAt_symmUb_bivariate {t₁ : ℝ} (ht₁ : 0 < t₁) (t₂ : ℝ) :
    let F : ℝ → ℝ → ℝ := fun s₁ s₂ ↦
      √(Real.tanh s₁ ^ 2 + Real.tanh s₂ ^ 2) +
        Real.exp (-(Real.log (Real.cosh s₁) + Real.log (Real.cosh s₂)) - √(s₁ ^ 2 + s₂ ^ 2)) - 1
    HasDerivAt (fun s ↦ F s t₂)
      ((Real.cosh t₁)⁻¹ *
        ((Real.tanh t₁ * (Real.cosh t₁)⁻¹) / √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2) -
          (Real.exp (-√(t₁ ^ 2 + t₂ ^ 2)) * (Real.cosh t₂)⁻¹ *
              (√(t₁ ^ 2 + t₂ ^ 2) * Real.tanh t₁ + t₁)) / √(t₁ ^ 2 + t₂ ^ 2))) t₁ := by
  have hcosh1 : 0 < Real.cosh t₁ := Real.cosh_pos t₁
  have hcosh2 : 0 < Real.cosh t₂ := Real.cosh_pos t₂
  have hsinh1 : 0 < Real.sinh t₁ := Real.sinh_pos_iff.mpr ht₁
  have htanh1 : 0 < Real.tanh t₁ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh1 hcosh1
  have hrad_pos : 0 < t₁ ^ 2 + t₂ ^ 2 := by positivity
  have htanh_sq_pos : 0 < Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2 := by positivity
  have hd_term1 : HasDerivAt (fun s : ℝ ↦ √(Real.tanh s ^ 2 + Real.tanh t₂ ^ 2))
      ((2 * Real.tanh t₁ ^ (2 - 1) * (1 / Real.cosh t₁ ^ 2)) /
        (2 * √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2))) t₁ :=
    (((Real.hasDerivAt_tanh t₁).pow 2).add_const (Real.tanh t₂ ^ 2)).sqrt htanh_sq_pos.ne'
  have hd_logcosh : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh s) + Real.log (Real.cosh t₂))
      (Real.tanh t₁) t₁ :=
    (Real.hasDerivAt_log_cosh t₁).add_const (Real.log (Real.cosh t₂))
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ √(s ^ 2 + t₂ ^ 2))
      ((2 * t₁ ^ (2 - 1) * 1) / (2 * √(t₁ ^ 2 + t₂ ^ 2))) t₁ :=
    (((hasDerivAt_id t₁).pow 2).add_const (t₂ ^ 2)).sqrt hrad_pos.ne'
  have hd_exp : HasDerivAt
      (fun s : ℝ ↦
        Real.exp (-(Real.log (Real.cosh s) + Real.log (Real.cosh t₂)) - √(s ^ 2 + t₂ ^ 2)))
      (Real.exp (-(Real.log (Real.cosh t₁) + Real.log (Real.cosh t₂)) - √(t₁ ^ 2 + t₂ ^ 2)) *
        (-Real.tanh t₁ - (2 * t₁ ^ (2 - 1) * 1) / (2 * √(t₁ ^ 2 + t₂ ^ 2)))) t₁ :=
    (hd_logcosh.neg.sub hd_sqrt).exp
  have hd_raw := (hd_term1.add hd_exp).sub_const 1
  convert hd_raw using 1
  have hexp_split :
      Real.exp (-(Real.log (Real.cosh t₁) + Real.log (Real.cosh t₂)) - √(t₁ ^ 2 + t₂ ^ 2)) =
        (Real.cosh t₁)⁻¹ * (Real.cosh t₂)⁻¹ * Real.exp (-√(t₁ ^ 2 + t₂ ^ 2)) := by
    have harg : -(Real.log (Real.cosh t₁) + Real.log (Real.cosh t₂)) - √(t₁ ^ 2 + t₂ ^ 2) =
        -Real.log (Real.cosh t₁) + -Real.log (Real.cosh t₂) + -√(t₁ ^ 2 + t₂ ^ 2) := by ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log hcosh1, Real.exp_log hcosh2]
  rw [hexp_split]
  have hc1_ne : Real.cosh t₁ ≠ 0 := hcosh1.ne'
  have hs_ne : √(t₁ ^ 2 + t₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have ht_ne : √(Real.tanh t₁ ^ 2 + Real.tanh t₂ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr htanh_sq_pos).ne'
  field_simp
  ring

/-! ### Section 2.5 min-sum exponential lower bound and hyperbolic inequality -/

section Section25IntermediateBounds

private def unitsIntToFin2 : ℤˣ ≃ Fin 2 where
  toFun u := if u = 1 then 1 else 0
  invFun b := if b = 1 then 1 else -1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · decide
    · decide
  right_inv b := by
    fin_cases b
    · decide
    · decide

private lemma rademacher_sum_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, (∑ i : ι, (ε i : ℝ) * a i) ^ 2) = ∑ i : ι, a i ^ 2 := by
  have horth (i j : ι) :
      (∑ ε : ι → ℤˣ, ((ε i : ℝ) * a i) * ((ε j : ℝ) * a j)) =
        if i = j then (Fintype.card (ι → ℤˣ) : ℝ) * a i ^ 2 else 0 := by
    split_ifs with hij
    · subst hij
      have hsq (ε : ι → ℤˣ) : ((ε i : ℝ) * a i) * ((ε i : ℝ) * a i) = a i ^ 2 := by
        rcases Int.units_eq_one_or (ε i) with h | h
        · rw [h]
          simp [sq]
        · rw [h]
          simp [sq]
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · let flip : (ι → ℤˣ) ≃ (ι → ℤˣ) :=
        { toFun := fun ε ↦ Function.update ε i (-ε i)
          invFun := fun ε ↦ Function.update ε i (-ε i)
          left_inv := fun ε ↦ by
            ext k
            by_cases hk : k = i
            · simp [hk]
            · simp [hk]
          right_inv := fun ε ↦ by
            ext k
            by_cases hk : k = i
            · simp [hk]
            · simp [hk] }
      have hsum_neg :
          (∑ ε : ι → ℤˣ, ((ε i : ℝ) * a i) * ((ε j : ℝ) * a j)) =
            -(∑ ε : ι → ℤˣ, ((ε i : ℝ) * a i) * ((ε j : ℝ) * a j)) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        have hfi : flip ε i = -ε i := by simp [flip]
        have hfj : flip ε j = ε j := by simp [flip, Ne.symm hij]
        rw [hfi, hfj]
        push_cast
        ring
      linarith
  have hexp_expand :
      (∑ ε : ι → ℤˣ, (∑ i : ι, (ε i : ℝ) * a i) ^ 2) =
        ∑ i : ι, ∑ j : ι, ∑ ε : ι → ℤˣ, ((ε i : ℝ) * a i) * ((ε j : ℝ) * a j) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [Fintype.expect_eq_sum_div_card, hexp_expand]
  simp_rw [horth, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum]
  have hcard_ne : (Fintype.card (ι → ℤˣ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hcard_ne

private lemma rademacher_expect_abs_le_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, |∑ i : ι, (ε i : ℝ) * a i|) ≤ √(∑ i : ι, a i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → ℤˣ))
    (fun _ ↦ (1 : ℝ)) (fun ε ↦ |∑ i : ι, (ε i : ℝ) * a i|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_sq :
      (𝔼 ε : ι → ℤˣ, |∑ i : ι, (ε i : ℝ) * a i|) ^ 2 ≤ ∑ i : ι, a i ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, div_pow, div_le_iff₀ (sq_pos_of_pos hcard_pos)]
    have h2 := rademacher_sum_sq_eq a
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff hcard_pos.ne'] at h2
    nlinarith
  have hnn : 0 ≤ 𝔼 ε : ι → ℤˣ, |∑ i : ι, (ε i : ℝ) * a i| :=
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  calc
    (𝔼 ε : ι → ℤˣ, |∑ i : ι, (ε i : ℝ) * a i|)
        = √((𝔼 ε : ι → ℤˣ, |∑ i : ι, (ε i : ℝ) * a i|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ √(∑ i : ι, a i ^ 2) := Real.sqrt_le_sqrt hexp_sq

/-- **Unconditional Section 2.5 min-sum exponential lower bound** (proving the `[Kontorovich 2024]`
bound cited on lines 1445–1464 of `ell2tv-arxiv.tex`): for any finite index type `ι` and interior
parameter family `p : ι → unitInterval` with `0 < p_i < 1`,
`(∏ i, 2 * √(p_i * (1 - p_i))) * exp (-(1 / 2) * √(∑ i, (log (p_i / (1 - p_i)))²))` is at most
`∑ ω : ι → Fin 2, min (Ber(p)(ω)) (Ber(1 - p)(ω))`. -/
theorem bernoulliProduct_symm_sum_min_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (hp0 : ∀ i, 0 < (p i : ℝ)) (hp1 : ∀ i, (p i : ℝ) < 1) :
    (∏ i : ι, 2 * √((p i : ℝ) * (1 - (p i : ℝ)))) *
        Real.exp (-(1 / 2 : ℝ) * √(∑ i : ι, Real.log ((p i : ℝ) / (1 - (p i : ℝ))) ^ 2)) ≤
      ∑ ω : ι → Fin 2,
        min ((bernoulliProductMeasure p).real {ω})
          ((bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)).real {ω}) := by
  let q : ι → unitInterval := fun i ↦ unitInterval.symm (p i)
  let P : Measure (ι → Fin 2) := bernoulliProductMeasure p
  let Q : Measure (ι → Fin 2) := bernoulliProductMeasure q
  let a : ι → ℝ := fun i ↦ Real.log ((p i : ℝ) / (1 - (p i : ℝ)))
  have hq0 (i : ι) : 0 < (q i : ℝ) := by
    dsimp [q]
    linarith [hp1 i]
  have hcoord_pos (i : ι) (b : Fin 2) :
      0 < (bernoulliMeasure (1 : Fin 2) 0 (p i)).real {b} ∧
        0 < (bernoulliMeasure (1 : Fin 2) 0 (q i)).real {b} := by
    rw [bernoulliMeasure_fin2_real_singleton, bernoulliMeasure_fin2_real_singleton]
    dsimp [q]
    split_ifs
    · exact ⟨hp0 i, by linarith [hp1 i]⟩
    · exact ⟨by linarith [hp1 i], by linarith [hp0 i]⟩
  have hPQ_pos (ω : ι → Fin 2) : 0 < P.real {ω} ∧ 0 < Q.real {ω} := by
    dsimp [P, Q]
    rw [bernoulliProductMeasure_real_singleton, bernoulliProductMeasure_real_singleton]
    exact ⟨Finset.prod_pos fun i _ ↦ (hcoord_pos i (ω i)).1,
      Finset.prod_pos fun i _ ↦ (hcoord_pos i (ω i)).2⟩
  have hgeom (ω : ι → Fin 2) :
      √(P.real {ω} * Q.real {ω}) = ∏ i : ι, √((p i : ℝ) * (1 - (p i : ℝ))) := by
    dsimp [P, Q]
    rw [bernoulliProductMeasure_real_singleton, bernoulliProductMeasure_real_singleton,
      ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    rw [bernoulliMeasure_fin2_real_singleton, bernoulliMeasure_fin2_real_singleton]
    dsimp [q]
    split_ifs
    · ring
    · ring
  let e : (ι → ℤˣ) ≃ (ι → Fin 2) := Equiv.piCongrRight fun _ ↦ unitsIntToFin2
  have hlog_eq (ε : ι → ℤˣ) :
      Real.log (P.real {e ε} / Q.real {e ε}) = ∑ i : ι, (ε i : ℝ) * a i := by
    dsimp [P, Q]
    rw [bernoulliProductMeasure_real_singleton, bernoulliProductMeasure_real_singleton,
      ← Finset.prod_div_distrib,
      Real.log_prod fun i _ ↦ (div_pos (hcoord_pos i (e ε i)).1 (hcoord_pos i (e ε i)).2).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i) with h1 | hneg
    · have hb : e ε i = 1 := by simp [e, unitsIntToFin2, h1]
      rw [hb, h1, bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
      dsimp [q, a]
      simp
    · have hb : e ε i = 0 := by simp [e, unitsIntToFin2, hneg]
      rw [hb, hneg, bernoulliMeasure_fin2_real_zero, bernoulliMeasure_fin2_real_zero]
      dsimp [q, a]
      rw [show 1 - (1 - (p i : ℝ)) = (p i : ℝ) by ring, ← inv_div, Real.log_inv]
      simp
  have hcard : (Fintype.card (ι → ℤˣ) : ℝ) = (2 : ℝ) ^ (Fintype.card ι) := by
    have hc : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, hc]
    norm_cast
  have hprod_two :
      (∏ i : ι, 2 * √((p i : ℝ) * (1 - (p i : ℝ)))) * ((2 : ℝ) ^ (Fintype.card ι))⁻¹ =
        ∏ i : ι, √((p i : ℝ) * (1 - (p i : ℝ))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_right_comm,
      mul_inv_cancel₀ (by positivity), one_mul]
  have hsum_eq :
      ∑ ω : ι → Fin 2, min (P.real {ω}) (Q.real {ω}) =
        (∏ i : ι, 2 * √((p i : ℝ) * (1 - (p i : ℝ)))) *
          𝔼 ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) * |∑ i : ι, (ε i : ℝ) * a i|) := by
    have h1 : ∑ ω : ι → Fin 2, min (P.real {ω}) (Q.real {ω}) =
        (∏ i : ι, √((p i : ℝ) * (1 - (p i : ℝ)))) *
          ∑ ω : ι → Fin 2, Real.exp (-(1 / 2 : ℝ) * |Real.log (P.real {ω} / Q.real {ω})|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [min_eq_sqrt_mul_exp_abs_log_div (hPQ_pos ω).1 (hPQ_pos ω).2, hgeom ω]
    have h2 : (∑ ω : ι → Fin 2, Real.exp (-(1 / 2 : ℝ) * |Real.log (P.real {ω} / Q.real {ω})|)) =
        ∑ ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) * |∑ i : ι, (ε i : ℝ) * a i|) := by
      rw [← Fintype.sum_equiv e
        (fun ε ↦ Real.exp (-(1 / 2 : ℝ) * |∑ i : ι, (ε i : ℝ) * a i|))
        (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * |Real.log (P.real {ω} / Q.real {ω})|))]
      intro ε
      rw [hlog_eq ε]
    rw [h1, h2, Fintype.expect_eq_sum_div_card, hcard, ← hprod_two, mul_assoc]
    congr 1
    rw [inv_mul_eq_div]
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) := by
    simpa [Function.comp_def, LinearMap.mul_apply'] using
      convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-(1 / 2 : ℝ)))
  have hjensen :
      Real.exp (-(1 / 2 : ℝ) * (𝔼 ε : ι → ℤˣ, |∑ i : ι, (ε i : ℝ) * a i|)) ≤
        𝔼 ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) * |∑ i : ι, (ε i : ℝ) * a i|) := by
    let w : (ι → ℤˣ) → ℝ := fun _ ↦ (Fintype.card (ι → ℤˣ) : ℝ)⁻¹
    have hw0 : ∀ ε ∈ (Finset.univ : Finset (ι → ℤˣ)), 0 ≤ w ε := fun _ _ ↦ by positivity
    have hw1 : ∑ ε ∈ (Finset.univ : Finset (ι → ℤˣ)), w ε = 1 := by
      dsimp [w]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have hj := hconv.map_sum_le hw0 hw1 (fun ε _ ↦ Set.mem_univ |∑ i : ι, (ε i : ℝ) * a i|)
    simp only [w, smul_eq_mul, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul] at hj ⊢
    exact hj
  have hcs := rademacher_expect_abs_le_sqrt_sum_sq a
  have hexp_mono :
      Real.exp (-(1 / 2 : ℝ) * √(∑ i : ι, a i ^ 2)) ≤
        Real.exp (-(1 / 2 : ℝ) * (𝔼 ε : ι → ℤˣ, |∑ i : ι, (ε i : ℝ) * a i|)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left (hexp_mono.trans hjensen)
    (Finset.prod_nonneg fun i _ ↦ by positivity)

private lemma convexOn_artanh_Ico : ConvexOn ℝ (Set.Ico 0 1) Real.artanh := by
  have hderiv : ∀ y ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt Real.artanh ((1 / 2 : ℝ) * ((1 + y)⁻¹ + (1 - y)⁻¹)) y := by
    intro y hy
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds y :=
      Ioo_mem_nhds (by linarith [hy.1]) hy.2
    have heq : Real.artanh =ᶠ[nhds y]
        fun z ↦ (1 / 2 : ℝ) * (Real.log (1 + z) - Real.log (1 - z)) := by
      filter_upwards [hmem] with z hz
      rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hz),
        Real.log_div (by linarith [hz.1]) (by linarith [hz.2])]
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id y)
    have hd2 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    have hd_log1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + y)) y :=
      hd1.log (by linarith [hy.1])
    have hd_log2 : HasDerivAt (fun z : ℝ ↦ Real.log (1 - z)) (-1 / (1 - y)) y :=
      hd2.log (by linarith [hy.2])
    have hd_rhs := ((hd_log1.fun_sub hd_log2).const_mul (1 / 2 : ℝ))
    refine (hd_rhs.congr_of_eventuallyEq heq).congr_deriv ?_
    ring
  have hmono : MonotoneOn (deriv Real.artanh) (interior (Set.Ico 0 1)) := by
    intro a ha b hb hab
    have ha' := interior_subset ha
    have hb' := interior_subset hb
    rw [(hderiv a ha').deriv, (hderiv b hb').deriv]
    have hdiff :
        (1 / 2 : ℝ) * ((1 + b)⁻¹ + (1 - b)⁻¹) - (1 / 2 : ℝ) * ((1 + a)⁻¹ + (1 - a)⁻¹) =
          (b ^ 2 - a ^ 2) / ((1 - a ^ 2) * (1 - b ^ 2)) := by
      have ha1 : 1 + a ≠ 0 := by linarith [ha'.1]
      have ha2 : 1 - a ≠ 0 := by linarith [ha'.2]
      have hb1 : 1 + b ≠ 0 := by linarith [hb'.1]
      have hb2 : 1 - b ≠ 0 := by linarith [hb'.2]
      have ha_sq : 1 - a ^ 2 ≠ 0 := by nlinarith [ha'.1, ha'.2]
      have hb_sq : 1 - b ^ 2 ≠ 0 := by nlinarith [hb'.1, hb'.2]
      field_simp
      ring
    have hnum : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ ha'.1 hab 2)
    have hden : 0 < (1 - a ^ 2) * (1 - b ^ 2) :=
      mul_pos (by nlinarith [ha'.1, ha'.2]) (by nlinarith [hb'.1, hb'.2])
    linarith [div_nonneg hnum hden.le]
  exact hmono.convexOn_of_deriv (convex_Ico 0 1)
    (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)

/-- **Section 2.5 hyperbolic inequality** (lines 1492–1506 of `ell2tv-arxiv.tex`): for any finite
index type `ι` and nonnegative coordinates `t : ι → ℝ`,
`1 - exp (-∑ i, log (cosh (t i)) - √(∑ i, t_i²)) ≤ √(∑ i, tanh² (t i))`. -/
theorem one_sub_exp_neg_sum_log_cosh_sub_sqrt_le {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) :
    1 - Real.exp (-(∑ i : ι, Real.log (Real.cosh (t i))) - √(∑ i : ι, t i ^ 2)) ≤
      √(∑ i : ι, Real.tanh (t i) ^ 2) := by
  set S : ℝ := √(∑ i : ι, Real.tanh (t i) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  by_cases hS1 : 1 ≤ S
  · linarith [Real.exp_pos (-(∑ i : ι, Real.log (Real.cosh (t i))) - √(∑ i : ι, t i ^ 2))]
  have hS_lt1 : S < 1 := lt_of_not_ge hS1
  have hS_sq : S ^ 2 = ∑ i : ι, Real.tanh (t i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hsum0 : ∑ i : ι, Real.tanh (t i) ^ 2 = 0 := by
      rw [← hS_sq, ← hS0, zero_pow (by decide)]
    have ht0 : ∀ i : ι, t i = 0 := by
      intro i
      have hsq0 : Real.tanh (t i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (Real.tanh (t j)))).mp hsum0 i
          (Finset.mem_univ i)
      exact Real.tanh_injective ((sq_eq_zero_iff.mp hsq0).trans Real.tanh_zero.symm)
    simp [S, ht0]
  · have hS2_lt1 : S ^ 2 < 1 := by nlinarith
    have hu0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ Real.tanh (t i) ^ 2 := fun i _ ↦ sq_nonneg _
    have hu1 : ∀ i ∈ (Finset.univ : Finset ι), Real.tanh (t i) ^ 2 ≤ 1 := fun i _ ↦ by
      have h := Real.one_sub_tanh_sq (t i)
      have hc : 0 ≤ 1 / Real.cosh (t i) ^ 2 := by positivity
      linarith
    have hw := one_sub_sum_le_prod_one_sub (Finset.univ : Finset ι) hu0 hu1
    rw [← hS_sq] at hw
    have hprod_cosh :
        ∏ i : ι, (1 - Real.tanh (t i) ^ 2) =
          (Real.exp (-(∑ i : ι, Real.log (Real.cosh (t i))))) ^ 2 := by
      have h1 : ∏ i : ι, (1 - Real.tanh (t i) ^ 2) = (∏ i : ι, (Real.cosh (t i))⁻¹) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Real.one_sub_tanh_sq, one_div, inv_pow]
      have h2 : Real.exp (-(∑ i : ι, Real.log (Real.cosh (t i)))) =
          ∏ i : ι, (Real.cosh (t i))⁻¹ := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Real.exp_neg, Real.exp_log (Real.cosh_pos (t i))]
      rw [h1, h2]
    rw [hprod_cosh] at hw
    have hpartA : √(1 - S ^ 2) ≤ Real.exp (-(∑ i : ι, Real.log (Real.cosh (t i)))) := by
      calc
        √(1 - S ^ 2)
            ≤ √((Real.exp (-(∑ i : ι, Real.log (Real.cosh (t i))))) ^ 2) := Real.sqrt_le_sqrt hw
        _ = Real.exp (-(∑ i : ι, Real.log (Real.cosh (t i)))) := Real.sqrt_sq (Real.exp_pos _).le
    have hcoord_sq (i : ι) :
        t i ^ 2 ≤ (Real.tanh (t i) ^ 2 / S ^ 2) * Real.artanh S ^ 2 := by
      let x : ℝ := Real.tanh (t i)
      have hx0 : 0 ≤ x := Real.tanh_nonneg (ht i)
      have hx_sq_le : x ^ 2 ≤ S ^ 2 := by
        rw [hS_sq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (Real.tanh (t j))) (Finset.mem_univ i)
      have hx_le_S : x ≤ S := by nlinarith
      let θ : ℝ := x / S
      have hθ0 : 0 ≤ θ := div_nonneg hx0 hS_pos.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hS_pos).mpr hx_le_S)
      have hcomb : (1 - θ) • (0 : ℝ) + θ • S = x := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ x hS_pos.ne'
      have hconv := convexOn_artanh_Ico.2 (Set.mem_Ico.mpr ⟨le_rfl, one_pos⟩)
        (Set.mem_Ico.mpr ⟨hS_pos.le, hS_lt1⟩) hθ1 hθ0 (by ring)
      rw [hcomb, Real.artanh_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
      have hti : Real.artanh x = t i := Real.artanh_tanh (t i)
      rw [hti] at hconv
      have hsq := pow_le_pow_left₀ (ht i) hconv 2
      simpa [θ, x, mul_pow, div_pow] using hsq
    have hsum_t_sq : ∑ i : ι, t i ^ 2 ≤ Real.artanh S ^ 2 := by
      calc
        ∑ i : ι, t i ^ 2
            ≤ ∑ i : ι, (Real.tanh (t i) ^ 2 / S ^ 2) * Real.artanh S ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hcoord_sq i
        _ = ((∑ i : ι, Real.tanh (t i) ^ 2) / S ^ 2) * Real.artanh S ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
        _ = Real.artanh S ^ 2 := by
              rw [← hS_sq, div_self (pow_ne_zero 2 hS_pos.ne'), one_mul]
    have hsqrt_t_le : √(∑ i : ι, t i ^ 2) ≤ Real.artanh S := by
      calc
        √(∑ i : ι, t i ^ 2) ≤ √(Real.artanh S ^ 2) := Real.sqrt_le_sqrt hsum_t_sq
        _ = Real.artanh S := Real.sqrt_sq (Real.artanh_nonneg hS_pos.le)
    have hexp_artanh : Real.exp (-Real.artanh S) = √((1 - S) / (1 + S)) := by
      have hexp := Real.exp_artanh (Set.mem_Ioo.mpr ⟨by linarith, hS_lt1⟩)
      rw [Real.exp_neg, hexp, ← Real.sqrt_inv, inv_div]
    have hpartB : √((1 - S) / (1 + S)) ≤ Real.exp (-√(∑ i : ι, t i ^ 2)) := by
      rw [← hexp_artanh]
      exact Real.exp_le_exp.mpr (neg_le_neg hsqrt_t_le)
    have hprod_alg : √(1 - S ^ 2) * √((1 - S) / (1 + S)) = 1 - S := by
      rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 - S ^ 2)]
      have h1 : (1 - S ^ 2) * ((1 - S) / (1 + S)) = (1 - S) ^ 2 := by
        have hden : 1 + S ≠ 0 := by linarith
        field_simp
        ring
      rw [h1, Real.sqrt_sq (by linarith)]
    have hcomb_exp :
        1 - S ≤ Real.exp (-(∑ i : ι, Real.log (Real.cosh (t i))) - √(∑ i : ι, t i ^ 2)) := by
      have hexp_arg :
          -(∑ i : ι, Real.log (Real.cosh (t i))) - √(∑ i : ι, t i ^ 2) =
            -(∑ i : ι, Real.log (Real.cosh (t i))) + -√(∑ i : ι, t i ^ 2) := by ring
      rw [hexp_arg, Real.exp_add, ← hprod_alg]
      exact mul_le_mul hpartA hpartB (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith

end Section25IntermediateBounds

end Papers.arxiv_2409_10368
