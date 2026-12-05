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

public import PaperLib.Probability.Moments.Lowther
public import Papers.arxiv_2409_10368.Defs

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Papers.arxiv_2409_10368.ElementaryBounds
import Papers.arxiv_2409_10368.Preliminaries
import Papers.arxiv_2409_10368.SymmetricUpperBound
import Papers.arxiv_2409_10368.Symmetrization

/-!
# Main Total-Variation Tensorization Lower Bound (`arXiv:2409.10368`)

Main dimension-free `ℓ²` total-variation tensorization lower bound for finite product probability
measures on heterogeneous measurable spaces, together with its product Bernoulli specialization,
two-sided constant-factor equivalence for symmetric Bernoulli products, universal constant
estimates, and an explicit non-degenerate heterogeneous product witness.

## Main declarations

* `Papers.arxiv_2409_10368.kontorovichConst`,
  `Papers.arxiv_2409_10368.kontorovichConst_def`,
  `Papers.arxiv_2409_10368.kontorovichConst_pos`,
  `Papers.arxiv_2409_10368.kontorovichConst_lt_one`,
  `Papers.arxiv_2409_10368.kontorovichConst_gt`,
  `Papers.arxiv_2409_10368.two_mul_kontorovichConst_gt`:
  universal constant `lowtherConst⁻¹ * (1 - Real.exp (-1 / 2))` satisfying
  `1798 / 10000 < kontorovichConst < 1` and `3597 / 10000 < 2 * kontorovichConst`.
* `Papers.arxiv_2409_10368.probTvDist_bernoulliProduct_ge`,
  `Papers.arxiv_2409_10368.probTvDist_bernoulliProduct_symm_bounds`:
  product Bernoulli specialization of the tensorization lower bound and two-sided `Θ(min 1 ‖δ‖₂)`
  equivalence in the symmetric Bernoulli case `q_i = 1 - p_i`.
* `Papers.arxiv_2409_10368.probTvDist_pi_ge_kontorovich`:
  explicit-constant heterogeneous product total-variation lower bound
  `kontorovichConst * min 1 ‖marginalTvSeq P Q‖ ≤ probTvDist (Measure.pi P) (Measure.pi Q)`.
* `Papers.arxiv_2409_10368.exists_const_probTvDist_pi_ge`:
  existential universal-constant formulation asserting `∃ c > 1798 / 10000` such that
  `c * min 1 ‖marginalTvSeq P Q‖ ≤ probTvDist (Measure.pi P) (Measure.pi Q)` across arbitrary
  universes `u` and `v`.
* `Papers.arxiv_2409_10368.exists_nontrivial_kontorovich_witness`:
  concrete intended-domain witness on `∀ i : Fin 2, Fin (i.val + 2)` exhibiting overlapping
  non-degenerate product probability measures satisfying all joint hypotheses with
  `0 < kontorovichConst * min 1 ‖marginalTvSeq P Q‖ ≤ probTvDist (Measure.pi P) (Measure.pi Q) < 1`.

## Source correspondence

In `ell2tv-arxiv.tex` (`arXiv:2409.10368`):
* `\label{thm:main}` (lines 541–575, proof lines 1126–1405):
  `kontorovichConst`, `kontorovichConst_def`, `kontorovichConst_pos`, `kontorovichConst_lt_one`,
  `kontorovichConst_gt`, `probTvDist_bernoulliProduct_ge`, `probTvDist_pi_ge_kontorovich`,
  `exists_const_probTvDist_pi_ge`, `exists_nontrivial_kontorovich_witness`.
* `\label{lem:red-ber}` reduction in the proof of `\label{thm:main}`:
  `probTvDist_pi_ge_kontorovich` via `probTvDist_pi_lower_of_bernoulli`.

## Formalization Notes

None. Note that the proof of `\label{thm:main}` depends on the sharp repaired domain `[0, 1)` for
`\label{eq:log2x}` (`two_mul_le_log_one_add_div_one_sub` in
`Papers.arxiv_2409_10368.ElementaryBounds`), handling the extreme-bias boundary
`symmetrizedGamma (p i) (q i) = 1` separately via the single-coordinate marginal lower bound
`probTvDist_le_probTvDist_pi`.
-/

public section

namespace Papers.arxiv_2409_10368

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Universal Kontorovich constant -/

section Constants

/-- **Universal Kontorovich tensorization constant**
`lowtherConst⁻¹ * (1 - Real.exp (-1 / 2)) ≈ 0.17985`. -/
noncomputable def kontorovichConst : ℝ :=
  lowtherConst⁻¹ * (1 - Real.exp (-1 / 2))

/-- Definitional unfolding of `kontorovichConst`. -/
theorem kontorovichConst_def :
    kontorovichConst = lowtherConst⁻¹ * (1 - Real.exp (-1 / 2)) := by
  rfl

/-- `kontorovichConst` is strictly positive. -/
theorem kontorovichConst_pos : 0 < kontorovichConst := by
  rw [kontorovichConst_def]
  have h1 : 0 < lowtherConst⁻¹ := inv_pos.mpr lowtherConst_pos
  have h2 : 0 < 1 - Real.exp (-1 / 2) := by
    have hexp : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact mul_pos h1 h2

/-- `kontorovichConst` is strictly less than `1`. -/
theorem kontorovichConst_lt_one : kontorovichConst < 1 := by
  rw [kontorovichConst_def]
  have hlow_gt : 1 < lowtherConst := lt_trans (by norm_num) lowtherConst_gt
  have h1 : lowtherConst⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlow_gt
  have h1_pos : 0 < lowtherConst⁻¹ := inv_pos.mpr lowtherConst_pos
  have h2_pos : 0 < 1 - Real.exp (-1 / 2) := by
    have hexp : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have h2_lt : 1 - Real.exp (-1 / 2) < 1 := by
    linarith [Real.exp_pos (-1 / 2)]
  nlinarith

/-- Strict rational lower bound `1798 / 10000 < kontorovichConst`. -/
theorem kontorovichConst_gt : (1798 / 10000 : ℝ) < kontorovichConst := by
  rw [kontorovichConst_def]
  have h1 : (4571 / 10000 : ℝ) < lowtherConst⁻¹ := inv_lowtherConst_gt
  have h2 : (6487 / 16487 : ℝ) < 1 - Real.exp (-1 / 2) := by
    linarith [exp_neg_half_lt]
  have hprod : (4571 / 10000 : ℝ) * (6487 / 16487) <
      lowtherConst⁻¹ * (1 - Real.exp (-1 / 2)) := by
    nlinarith
  linarith [show (1798 / 10000 : ℝ) < (4571 / 10000 : ℝ) * (6487 / 16487) by norm_num]

/-- Strict rational lower bound `3597 / 10000 < 2 * kontorovichConst` corresponding to step `(f)`
(`0.3597 * min {‖p̂ - q̂‖₂, 1 / 2}`) in the proof of Theorem 1 (`ell2tv-arxiv.tex`, line 1363). -/
theorem two_mul_kontorovichConst_gt : (3597 / 10000 : ℝ) < 2 * kontorovichConst := by
  rw [kontorovichConst_def]
  have h1 : (4571 / 10000 : ℝ) < lowtherConst⁻¹ := inv_lowtherConst_gt
  have h2 : (6487 / 16487 : ℝ) < 1 - Real.exp (-1 / 2) := by
    linarith [exp_neg_half_lt]
  have hprod : 2 * ((4571 / 10000 : ℝ) * (6487 / 16487)) <
      2 * (lowtherConst⁻¹ * (1 - Real.exp (-1 / 2))) := by
    nlinarith
  linarith [show (3597 / 10000 : ℝ) < 2 * ((4571 / 10000 : ℝ) * (6487 / 16487)) by norm_num]

end Constants

/-! ### Product Bernoulli lower bound -/

section BernoulliLowerBound

private def unitsIntEquivFin2 : ℤˣ ≃ Fin 2 where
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

private lemma bernoulliMeasure_symm_mul_eq (p q : unitInterval) (b : Fin 2) :
    (bernoulliMeasure (1 : Fin 2) 0 (symmetrizedUpperParam p q)).real {b} *
        (bernoulliMeasure (1 : Fin 2) 0 (symmetrizedLowerParam p q)).real {b} =
      (symmetrizedUpperParam p q : ℝ) * (symmetrizedLowerParam p q : ℝ) := by
  have hsum : (symmetrizedUpperParam p q : ℝ) + (symmetrizedLowerParam p q : ℝ) = 1 :=
    symmetrizedUpperParam_add_symmetrizedLowerParam p q
  rw [bernoulliMeasure_fin2_real_singleton, bernoulliMeasure_fin2_real_singleton]
  by_cases hb : b = 1
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    have h1 : 1 - (symmetrizedUpperParam p q : ℝ) = (symmetrizedLowerParam p q : ℝ) := by
      linarith
    have h2 : 1 - (symmetrizedLowerParam p q : ℝ) = (symmetrizedUpperParam p q : ℝ) := by
      linarith
    rw [h1, h2, mul_comm]

private lemma sqrt_symmetrized_mul_le_half (p q : unitInterval) :
    √((symmetrizedUpperParam p q : ℝ) * (symmetrizedLowerParam p q : ℝ)) ≤ 1 / 2 := by
  have hsum : (symmetrizedUpperParam p q : ℝ) + (symmetrizedLowerParam p q : ℝ) = 1 :=
    symmetrizedUpperParam_add_symmetrizedLowerParam p q
  have hle : (symmetrizedUpperParam p q : ℝ) * (symmetrizedLowerParam p q : ℝ) ≤ (1 / 2) ^ 2 := by
    nlinarith [sq_nonneg ((symmetrizedUpperParam p q : ℝ) - (symmetrizedLowerParam p q : ℝ))]
  calc
    √((symmetrizedUpperParam p q : ℝ) * (symmetrizedLowerParam p q : ℝ))
        ≤ √((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

private lemma log_bernoulliMeasure_symm_div {p q : unitInterval}
    (hne : symmetrizedGamma p q ≠ 1) (u : ℤˣ) :
    Real.log ((bernoulliMeasure (1 : Fin 2) 0 (symmetrizedUpperParam p q)).real
          {unitsIntEquivFin2 u} /
        (bernoulliMeasure (1 : Fin 2) 0 (symmetrizedLowerParam p q)).real
          {unitsIntEquivFin2 u}) =
      (u : ℝ) *
        Real.log ((symmetrizedUpperParam p q : ℝ) / (symmetrizedLowerParam p q : ℝ)) := by
  have hsum : (symmetrizedUpperParam p q : ℝ) + (symmetrizedLowerParam p q : ℝ) = 1 :=
    symmetrizedUpperParam_add_symmetrizedLowerParam p q
  have hp_pos : 0 < (symmetrizedUpperParam p q : ℝ) := by
    linarith [half_le_symmetrizedUpperParam p q]
  have hq_pos : 0 < (symmetrizedLowerParam p q : ℝ) :=
    unitInterval.coe_pos.mpr ((symmetrizedLowerParam_pos_iff p q).mpr hne)
  rcases Int.units_eq_one_or u with rfl | rfl
  · have hb : unitsIntEquivFin2 (1 : ℤˣ) = 1 := by decide
    rw [hb, bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
    simp
  · have hb : unitsIntEquivFin2 (-1 : ℤˣ) = 0 := by decide
    rw [hb, bernoulliMeasure_fin2_real_zero, bernoulliMeasure_fin2_real_zero,
      show (1 - (symmetrizedUpperParam p q : ℝ)) = (symmetrizedLowerParam p q : ℝ) by
        linarith,
      show (1 - (symmetrizedLowerParam p q : ℝ)) = (symmetrizedUpperParam p q : ℝ) by
        linarith,
      ← inv_div, Real.log_inv]
    simp

private lemma bernoulliProduct_symm_pos {ι : Type*} [Fintype ι] (p q : ι → unitInterval)
    (hne : ∀ i, symmetrizedGamma (p i) (q i) ≠ 1) (ω : ι → Fin 2) :
    0 < (bernoulliProductMeasure fun i ↦ symmetrizedUpperParam (p i) (q i)).real {ω} ∧
      0 < (bernoulliProductMeasure fun i ↦ symmetrizedLowerParam (p i) (q i)).real {ω} := by
  rw [bernoulliProductMeasure_real_singleton, bernoulliProductMeasure_real_singleton]
  refine ⟨Finset.prod_pos fun i _ ↦ ?_, Finset.prod_pos fun i _ ↦ ?_⟩
  · have hp_pos : 0 < (symmetrizedUpperParam (p i) (q i) : ℝ) := by
      linarith [half_le_symmetrizedUpperParam (p i) (q i)]
    have hp_lt : (symmetrizedUpperParam (p i) (q i) : ℝ) < 1 :=
      unitInterval.coe_lt_one.mpr ((symmetrizedUpperParam_lt_one_iff (p i) (q i)).mpr (hne i))
    rw [bernoulliMeasure_fin2_real_singleton]
    split_ifs
    · linarith
    · linarith
  · have hq_pos : 0 < (symmetrizedLowerParam (p i) (q i) : ℝ) :=
      unitInterval.coe_pos.mpr ((symmetrizedLowerParam_pos_iff (p i) (q i)).mpr (hne i))
    have hq_lt : (symmetrizedLowerParam (p i) (q i) : ℝ) < 1 := by
      linarith [symmetrizedLowerParam_le_half (p i) (q i)]
    rw [bernoulliMeasure_fin2_real_singleton]
    split_ifs
    · linarith
    · linarith

private lemma bernoulliProduct_symm_sum_min_le_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → unitInterval) (hne : ∀ i, symmetrizedGamma (p i) (q i) ≠ 1) :
    ∑ ω : ι → Fin 2,
        min ((bernoulliProductMeasure fun i ↦ symmetrizedUpperParam (p i) (q i)).real {ω})
          ((bernoulliProductMeasure fun i ↦ symmetrizedLowerParam (p i) (q i)).real {ω}) ≤
      𝔼 ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) * |∑ i, (ε i : ℝ) * Real.log
        ((symmetrizedUpperParam (p i) (q i) : ℝ) / (symmetrizedLowerParam (p i) (q i) : ℝ))|) := by
  let pHat : ι → unitInterval := fun i ↦ symmetrizedUpperParam (p i) (q i)
  let qHat : ι → unitInterval := fun i ↦ symmetrizedLowerParam (p i) (q i)
  let Phat : Measure (ι → Fin 2) := bernoulliProductMeasure pHat
  let Qhat : Measure (ι → Fin 2) := bernoulliProductMeasure qHat
  have hsqrt_le : ∀ ω : ι → Fin 2,
      √(Phat.real {ω} * Qhat.real {ω}) ≤ ((2 : ℝ) ^ (Fintype.card ι))⁻¹ := by
    intro ω
    have hmul : Phat.real {ω} * Qhat.real {ω} = ∏ i : ι, (pHat i : ℝ) * (qHat i : ℝ) := by
      dsimp [Phat, Qhat]
      rw [bernoulliProductMeasure_real_singleton, bernoulliProductMeasure_real_singleton,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ bernoulliMeasure_symm_mul_eq (p i) (q i) (ω i)
    rw [hmul, Real.sqrt_prod _ fun i _ ↦
      mul_nonneg (unitInterval.nonneg (pHat i)) (unitInterval.nonneg (qHat i))]
    calc
      ∏ i : ι, √((pHat i : ℝ) * (qHat i : ℝ))
          ≤ ∏ _i : ι, (1 / 2 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ ↦ Real.sqrt_nonneg _)
              fun i _ ↦ sqrt_symmetrized_mul_le_half (p i) (q i)
      _ = ((2 : ℝ) ^ (Fintype.card ι))⁻¹ := by
            simp [Finset.prod_const, one_div]
  have hsum_le :
      (∑ ω : ι → Fin 2, min (Phat.real {ω}) (Qhat.real {ω})) ≤
        ((2 : ℝ) ^ (Fintype.card ι))⁻¹ *
          ∑ ω : ι → Fin 2,
            Real.exp (-(1 / 2 : ℝ) * |Real.log (Phat.real {ω} / Qhat.real {ω})|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    obtain ⟨hPpos, hQpos⟩ := bernoulliProduct_symm_pos p q hne ω
    rw [min_eq_sqrt_mul_exp_abs_log_div hPpos hQpos]
    exact mul_le_mul_of_nonneg_right (hsqrt_le ω) (Real.exp_nonneg _)
  let e : (ι → ℤˣ) ≃ (ι → Fin 2) := Equiv.piCongrRight fun _ ↦ unitsIntEquivFin2
  have hlog_eq (ε : ι → ℤˣ) :
      Real.log (Phat.real {e ε} / Qhat.real {e ε}) =
        ∑ i : ι, (ε i : ℝ) * Real.log ((pHat i : ℝ) / (qHat i : ℝ)) := by
    dsimp [Phat, Qhat]
    rw [bernoulliProductMeasure_real_singleton, bernoulliProductMeasure_real_singleton,
      ← Finset.prod_div_distrib, Real.log_prod]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact log_bernoulliMeasure_symm_div (hne i) (ε i)
    · intro i _
      have hpos : 0 < (bernoulliMeasure (1 : Fin 2) 0 (pHat i)).real {e ε i} := by
        have hp_pos : 0 < (pHat i : ℝ) := by
          linarith [half_le_symmetrizedUpperParam (p i) (q i)]
        have hp_lt : (pHat i : ℝ) < 1 :=
          unitInterval.coe_lt_one.mpr ((symmetrizedUpperParam_lt_one_iff (p i) (q i)).mpr (hne i))
        rw [bernoulliMeasure_fin2_real_singleton]
        split_ifs
        · linarith
        · linarith
      have hqpos : 0 < (bernoulliMeasure (1 : Fin 2) 0 (qHat i)).real {e ε i} := by
        have hq_pos : 0 < (qHat i : ℝ) :=
          unitInterval.coe_pos.mpr ((symmetrizedLowerParam_pos_iff (p i) (q i)).mpr (hne i))
        have hq_lt : (qHat i : ℝ) < 1 := by
          linarith [symmetrizedLowerParam_le_half (p i) (q i)]
        rw [bernoulliMeasure_fin2_real_singleton]
        split_ifs
        · linarith
        · linarith
      exact (div_pos hpos hqpos).ne'
  have hsum_equiv :
      (∑ ω : ι → Fin 2, Real.exp (-(1 / 2 : ℝ) * |Real.log (Phat.real {ω} / Qhat.real {ω})|)) =
        ∑ ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) *
          |∑ i : ι, (ε i : ℝ) * Real.log ((pHat i : ℝ) / (qHat i : ℝ))|) := by
    rw [← Fintype.sum_equiv e (fun ε ↦ Real.exp (-(1 / 2 : ℝ) *
        |∑ i : ι, (ε i : ℝ) * Real.log ((pHat i : ℝ) / (qHat i : ℝ))|))
      (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * |Real.log (Phat.real {ω} / Qhat.real {ω})|))]
    intro ε
    rw [hlog_eq ε]
  have hcard : (Fintype.card (ι → ℤˣ) : ℝ) = (2 : ℝ) ^ (Fintype.card ι) := by
    have hc : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, hc]
    norm_cast
  calc
    (∑ ω : ι → Fin 2, min (Phat.real {ω}) (Qhat.real {ω}))
        ≤ ((2 : ℝ) ^ (Fintype.card ι))⁻¹ *
            ∑ ω : ι → Fin 2, Real.exp (-(1 / 2 : ℝ) * |Real.log (Phat.real {ω} / Qhat.real {ω})|) :=
          hsum_le
    _ = ((2 : ℝ) ^ (Fintype.card ι))⁻¹ *
          ∑ ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) *
            |∑ i : ι, (ε i : ℝ) * Real.log ((pHat i : ℝ) / (qHat i : ℝ))|) := by
          rw [hsum_equiv]
    _ = 𝔼 ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) *
          |∑ i : ι, (ε i : ℝ) * Real.log ((pHat i : ℝ) / (qHat i : ℝ))|) := by
          rw [Fintype.expect_eq_sum_div_card, hcard, inv_mul_eq_div]

private lemma two_mul_symmetrized_norm_le_sqrt_sum_sq_log {ι : Type*} [Fintype ι]
    (p q : ι → unitInterval) (hne : ∀ i, symmetrizedGamma (p i) (q i) ≠ 1) :
    2 * ‖WithLp.toLp 2 fun i ↦
        (symmetrizedUpperParam (p i) (q i) : ℝ) - (symmetrizedLowerParam (p i) (q i) : ℝ)‖ ≤
      √(∑ i : ι, Real.log ((symmetrizedUpperParam (p i) (q i) : ℝ) /
          (symmetrizedLowerParam (p i) (q i) : ℝ)) ^ 2) := by
  let rHat : ℝ := ‖WithLp.toLp 2 fun i ↦
    (symmetrizedUpperParam (p i) (q i) : ℝ) - (symmetrizedLowerParam (p i) (q i) : ℝ)‖
  have hcoord (i : ι) :
      2 * ((symmetrizedUpperParam (p i) (q i) : ℝ) - (symmetrizedLowerParam (p i) (q i) : ℝ)) ≤
        Real.log
          ((symmetrizedUpperParam (p i) (q i) : ℝ) / (symmetrizedLowerParam (p i) (q i) : ℝ)) := by
    have hg0 : 0 ≤ (symmetrizedGamma (p i) (q i) : ℝ) := unitInterval.nonneg _
    have hg1 : (symmetrizedGamma (p i) (q i) : ℝ) < 1 := by
      refine lt_of_le_of_ne (unitInterval.le_one _) ?_
      exact fun h ↦ hne i (Subtype.ext h)
    have hlog := two_mul_le_log_one_add_div_one_sub hg0 hg1
    have hdiv : (symmetrizedUpperParam (p i) (q i) : ℝ) /
        (symmetrizedLowerParam (p i) (q i) : ℝ) =
        (1 + (symmetrizedGamma (p i) (q i) : ℝ)) / (1 - (symmetrizedGamma (p i) (q i) : ℝ)) := by
      rw [symmetrizedUpperParam_coe, symmetrizedLowerParam_coe]
      field_simp
    rw [symmetrizedUpperParam_sub_symmetrizedLowerParam, hdiv]
    exact hlog
  have hsq_coord (i : ι) :
      4 * ((symmetrizedUpperParam (p i) (q i) : ℝ) - (symmetrizedLowerParam (p i) (q i) : ℝ)) ^ 2 ≤
        Real.log
          ((symmetrizedUpperParam (p i) (q i) : ℝ) /
            (symmetrizedLowerParam (p i) (q i) : ℝ)) ^ 2 := by
    have hnn : 0 ≤ 2 *
        ((symmetrizedUpperParam (p i) (q i) : ℝ) - (symmetrizedLowerParam (p i) (q i) : ℝ)) := by
      rw [symmetrizedUpperParam_sub_symmetrizedLowerParam]
      exact mul_nonneg (by norm_num) (unitInterval.nonneg _)
    have hsq := pow_le_pow_left₀ hnn (hcoord i) 2
    linarith [show (2 * ((symmetrizedUpperParam (p i) (q i) : ℝ) -
        (symmetrizedLowerParam (p i) (q i) : ℝ))) ^ 2 =
      4 * ((symmetrizedUpperParam (p i) (q i) : ℝ) -
        (symmetrizedLowerParam (p i) (q i) : ℝ)) ^ 2 by ring]
  have hsum_sq : 4 * rHat ^ 2 ≤ ∑ i : ι, Real.log
      ((symmetrizedUpperParam (p i) (q i) : ℝ) / (symmetrizedLowerParam (p i) (q i) : ℝ)) ^ 2 := by
    have hr : rHat ^ 2 = ∑ i : ι,
        ((symmetrizedUpperParam (p i) (q i) : ℝ) -
          (symmetrizedLowerParam (p i) (q i) : ℝ)) ^ 2 := by
      dsimp [rHat]
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hr, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hsq_coord i
  calc
    2 * rHat = √((2 * rHat) ^ 2) := (Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))).symm
    _ = √(4 * rHat ^ 2) := by ring_nf
    _ ≤ √(∑ i : ι, Real.log ((symmetrizedUpperParam (p i) (q i) : ℝ) /
          (symmetrizedLowerParam (p i) (q i) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_sq

/-- **Bernoulli specialization of the total-variation tensorization lower bound**: for any finite
index type `ι` and Bernoulli parameter families `p, q : ι → unitInterval`,
`kontorovichConst * min 1 ‖marginalTvSeq (Ber(p)) (Ber(q))‖ ≤
  probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q)`. -/
theorem probTvDist_bernoulliProduct_ge {ι : Type*} [Fintype ι] (p q : ι → unitInterval) :
    kontorovichConst *
        min 1 ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ ≤
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := by
  classical
  by_cases hbound : ∃ i, symmetrizedGamma (p i) (q i) = 1
  · obtain ⟨i, hi⟩ := hbound
    have hmarg : probTvDist (bernoulliMeasure (1 : Fin 2) 0 (p i))
        (bernoulliMeasure (1 : Fin 2) 0 (q i)) = 1 := by
      rw [probTvDist_bernoulliMeasure_fin2]
      rcases (symmetrizedGamma_eq_one_iff (p i) (q i)).mp hi with ⟨hp1, hq0⟩ | ⟨hp0, hq1⟩
      · rw [hp1, hq0]
        norm_num
      · rw [hp0, hq1]
        norm_num
    have hpi : 1 ≤ probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := by
      rw [← hmarg, bernoulliProductMeasure_def, bernoulliProductMeasure_def]
      exact probTvDist_le_probTvDist_pi (fun j ↦ bernoulliMeasure (1 : Fin 2) 0 (p j))
        (fun j ↦ bernoulliMeasure (1 : Fin 2) 0 (q j)) i
    have hmin_le : min 1 ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ ≤ 1 := min_le_left _ _
    have hmul_le : kontorovichConst * min 1 ‖marginalTvSeq
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ ≤ kontorovichConst := by
      simpa using mul_le_mul_of_nonneg_left hmin_le kontorovichConst_pos.le
    exact hmul_le.trans (kontorovichConst_lt_one.le.trans hpi)
  · have hne : ∀ i, symmetrizedGamma (p i) (q i) ≠ 1 := fun i hi ↦ hbound ⟨i, hi⟩
    let pHat : ι → unitInterval := fun i ↦ symmetrizedUpperParam (p i) (q i)
    let qHat : ι → unitInterval := fun i ↦ symmetrizedLowerParam (p i) (q i)
    let a : ι → ℝ := fun i ↦ Real.log ((pHat i : ℝ) / (qHat i : ℝ))
    let f : ℝ → ℝ := fun t ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)
    have hf0 : f 0 = 0 := by simp [f]
    have hlow := rademacher_concave_sqrt_sum_sq_le
      monotoneOn_one_sub_exp_neg_half_mul concaveOn_one_sub_exp_neg_half_mul hf0 a
    have hinv_low : lowtherConst⁻¹ * f √(∑ i : ι, a i ^ 2) ≤
        𝔼 ε : ι → ℤˣ, f |∑ i : ι, (ε i : ℝ) * a i| := by
      have hmul := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr lowtherConst_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ lowtherConst_pos.ne', one_mul] at hmul
    have hexp_eq :
        (𝔼 ε : ι → ℤˣ, f |∑ i : ι, (ε i : ℝ) * a i|) =
          1 - 𝔼 ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) * |∑ i : ι, (ε i : ℝ) * a i|) := by
      dsimp [f]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    have htv_hat :
        1 - 𝔼 ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) * |∑ i : ι, (ε i : ℝ) * a i|) ≤
          probTvDist (bernoulliProductMeasure pHat) (bernoulliProductMeasure qHat) := by
      rw [InformationTheory.probTvDist_eq_one_sub_sum_min
        (bernoulliProductMeasure pHat) (bernoulliProductMeasure qHat)]
      linarith [bernoulliProduct_symm_sum_min_le_expect p q hne]
    let rHat : ℝ := ‖WithLp.toLp 2 fun i ↦ (pHat i : ℝ) - (qHat i : ℝ)‖
    let mNorm : ℝ := ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
      (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖
    have hr_le : 2 * rHat ≤ √(∑ i : ι, a i ^ 2) :=
      two_mul_symmetrized_norm_le_sqrt_sum_sq_log p q hne
    have hmono : 1 - Real.exp (-rHat) ≤ f √(∑ i : ι, a i ^ 2) := by
      have hstep := monotoneOn_one_sub_exp_neg_half_mul
        (Set.mem_Ici.mpr (mul_nonneg (by norm_num) (norm_nonneg _)))
        (Set.mem_Ici.mpr (Real.sqrt_nonneg _)) hr_le
      simpa [f, show -(1 / 2 : ℝ) * (2 * rHat) = -rHat by ring] using hstep
    have hexpx : (2 - 2 * Real.exp (-1 / 2)) * min rHat (1 / 2) ≤ 1 - Real.exp (-rHat) :=
      one_sub_exp_neg_ge_min (norm_nonneg _)
    have hhalf_min : (1 / 2 : ℝ) * min 1 mNorm ≤ min rHat (1 / 2) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one, min_comm]
      exact min_le_min_right (1 / 2) (half_norm_marginalTvSeq_le_symmetrized p q)
    have hcoeff_nn : 0 ≤ 2 - 2 * Real.exp (-1 / 2) := by
      have hexp : Real.exp (-1 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hmin_bound : (1 - Real.exp (-1 / 2)) * min 1 mNorm ≤ f √(∑ i : ι, a i ^ 2) := by
      calc
        (1 - Real.exp (-1 / 2)) * min 1 mNorm
            = (2 - 2 * Real.exp (-1 / 2)) * ((1 / 2 : ℝ) * min 1 mNorm) := by ring
        _ ≤ (2 - 2 * Real.exp (-1 / 2)) * min rHat (1 / 2) :=
              mul_le_mul_of_nonneg_left hhalf_min hcoeff_nn
        _ ≤ 1 - Real.exp (-rHat) := hexpx
        _ ≤ f √(∑ i : ι, a i ^ 2) := hmono
    calc
      kontorovichConst * min 1 mNorm
          = lowtherConst⁻¹ * ((1 - Real.exp (-1 / 2)) * min 1 mNorm) := by
            rw [kontorovichConst_def, mul_assoc]
      _ ≤ lowtherConst⁻¹ * f √(∑ i : ι, a i ^ 2) :=
            mul_le_mul_of_nonneg_left hmin_bound (inv_nonneg.mpr lowtherConst_pos.le)
      _ ≤ 𝔼 ε : ι → ℤˣ, f |∑ i : ι, (ε i : ℝ) * a i| := hinv_low
      _ = 1 - 𝔼 ε : ι → ℤˣ, Real.exp (-(1 / 2 : ℝ) * |∑ i : ι, (ε i : ℝ) * a i|) := hexp_eq
      _ ≤ probTvDist (bernoulliProductMeasure pHat) (bernoulliProductMeasure qHat) := htv_hat
      _ ≤ probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) :=
            probTvDist_symmetrized_bernoulliProduct_le p q

/-- **Two-sided `ℓ²` approximation for symmetric Bernoulli products** (combining Theorem 1 and
Theorem 3, confirming the Abstract lines 334–337 and Section 1 lines 628–629): for conjugate
parameters `q_i = 1 - p_i`, `probTvDist (Ber(p)) (Ber(1 - p))` is sandwiched between
`kontorovichConst * min 1 ‖marginalTvSeq‖₂` and `min 1 ‖marginalTvSeq‖₂`. -/
theorem probTvDist_bernoulliProduct_symm_bounds {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    kontorovichConst *
        min 1 ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm (p i)))‖ ≤
      probTvDist (bernoulliProductMeasure p)
        (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ∧
    probTvDist (bernoulliProductMeasure p)
        (bernoulliProductMeasure fun i ↦ unitInterval.symm (p i)) ≤
      min 1 ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm (p i)))‖ :=
  ⟨probTvDist_bernoulliProduct_ge p fun i ↦ unitInterval.symm (p i),
    le_min (probTvDist_le_one _ _) (probTvDist_bernoulliProduct_symm_le_norm_marginalTvSeq p)⟩

end BernoulliLowerBound

/-! ### General heterogeneous product lower bound -/

section ProductLowerBound

/-- **Main product total-variation tensorization lower bound**: for any finite family of probability
measures `P, Q` on arbitrary measurable spaces `Ω i`,
`kontorovichConst * min 1 ‖marginalTvSeq P Q‖ ≤ probTvDist (Measure.pi P) (Measure.pi Q)`. -/
theorem probTvDist_pi_ge_kontorovich {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P Q : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    kontorovichConst * min 1 ‖marginalTvSeq P Q‖ ≤
      probTvDist (Measure.pi P) (Measure.pi Q) :=
  probTvDist_pi_lower_of_bernoulli (fun x ↦ kontorovichConst * min 1 x)
    (fun _ p q ↦ probTvDist_bernoulliProduct_ge p q) P Q

end ProductLowerBound

section Universal

universe u v

/-- **Main product total-variation tensorization lower bound** (existential universal-constant
form): there exists a universal constant `c > 1798 / 10000` (independent of index type, sample
spaces, and coordinate distributions) such that `c * min 1 ‖marginalTvSeq P Q‖ ≤ probTvDist
(Measure.pi P) (Measure.pi Q)` for all finite families of probability measures `P, Q`. -/
theorem exists_const_probTvDist_pi_ge :
    ∃ c : ℝ, (1798 / 10000 : ℝ) < c ∧
      ∀ {ι : Type u} [Fintype ι] {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)]
        (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
        [∀ i, IsProbabilityMeasure (Q i)],
        c * min 1 ‖marginalTvSeq P Q‖ ≤ probTvDist (Measure.pi P) (Measure.pi Q) :=
  ⟨kontorovichConst, kontorovichConst_gt, fun P Q ↦ probTvDist_pi_ge_kontorovich P Q⟩

end Universal

/-! ### Non-vacuity heterogeneous product witness -/

section Witnesses

private noncomputable def witnessP0 : Measure (Fin 2) :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 4 : ℝ≥0∞) • Measure.dirac 0

private noncomputable def witnessQ0 : Measure (Fin 2) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac 1 + (3 / 4 : ℝ≥0∞) • Measure.dirac 0

private noncomputable def witnessP1 : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private noncomputable def witnessQ1 : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private lemma isProbabilityMeasure_witnessP0 : IsProbabilityMeasure witnessP0 := ⟨by
  simp only [witnessP0, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]⟩

private lemma isProbabilityMeasure_witnessQ0 : IsProbabilityMeasure witnessQ0 := ⟨by
  simp only [witnessQ0, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]⟩

private lemma isProbabilityMeasure_witnessP1 : IsProbabilityMeasure witnessP1 := ⟨by
  simp only [witnessP1, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1⟩

private lemma isProbabilityMeasure_witnessQ1 : IsProbabilityMeasure witnessQ1 := ⟨by
  simp only [witnessQ1, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1⟩

attribute [local instance] isProbabilityMeasure_witnessP0 isProbabilityMeasure_witnessQ0
  isProbabilityMeasure_witnessP1 isProbabilityMeasure_witnessQ1

private lemma probTvDist_witness0 : probTvDist witnessP0 witnessQ0 = 1 / 2 := by
  rw [InformationTheory.probTvDist_eq_one_sub_sum_min, Fin.sum_univ_two]
  simp only [witnessP0, witnessQ0, measureReal_def, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div]

private lemma probTvDist_witness1 : probTvDist witnessP1 witnessQ1 = 1 / 2 := by
  rw [InformationTheory.probTvDist_eq_one_sub_sum_min, Fin.sum_univ_three]
  simp only [witnessP1, witnessQ1, measureReal_def, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div]

/-- **Non-vacuity heterogeneous product witness** on `∀ i : Fin 2, Fin (i.val + 2)` (with
coordinate `0` on `Fin 2` and coordinate `1` on `Fin 3`): exhibits overlapping non-degenerate
product probability measures satisfying all joint hypotheses with
`0 < min 1 ‖marginalTvSeq P Q‖`, `0 < kontorovichConst * min 1 ‖marginalTvSeq P Q‖`,
`kontorovichConst * min 1 ‖marginalTvSeq P Q‖ ≤ probTvDist (Measure.pi P) (Measure.pi Q)`,
and `probTvDist (Measure.pi P) (Measure.pi Q) < 1`. -/
theorem exists_nontrivial_kontorovich_witness :
    Nontrivial (∀ i : Fin 2, Fin (i.val + 2)) ∧
      ∃ P Q : ∀ i : Fin 2, Measure (Fin (i.val + 2)),
        (∀ i, IsProbabilityMeasure (P i)) ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
        (∀ i, P i ≠ Q i) ∧
        0 < min 1 ‖marginalTvSeq P Q‖ ∧
        0 < kontorovichConst * min 1 ‖marginalTvSeq P Q‖ ∧
        kontorovichConst * min 1 ‖marginalTvSeq P Q‖ ≤
          probTvDist (Measure.pi P) (Measure.pi Q) ∧
        probTvDist (Measure.pi P) (Measure.pi Q) < 1 := by
  have hnt : Nontrivial (∀ i : Fin 2, Fin (i.val + 2)) :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩
  let P : ∀ i : Fin 2, Measure (Fin (i.val + 2)) := fun
    | 0 => witnessP0
    | 1 => witnessP1
  let Q : ∀ i : Fin 2, Measure (Fin (i.val + 2)) := fun
    | 0 => witnessQ0
    | 1 => witnessQ1
  have hP : ∀ i : Fin 2, IsProbabilityMeasure (P i) := fun
    | 0 => isProbabilityMeasure_witnessP0
    | 1 => isProbabilityMeasure_witnessP1
  have hQ : ∀ i : Fin 2, IsProbabilityMeasure (Q i) := fun
    | 0 => isProbabilityMeasure_witnessQ0
    | 1 => isProbabilityMeasure_witnessQ1
  have htv0 : probTvDist (P 0) (Q 0) = 1 / 2 := probTvDist_witness0
  have htv1 : probTvDist (P 1) (Q 1) = 1 / 2 := probTvDist_witness1
  have hne : ∀ i : Fin 2, P i ≠ Q i := fun i h ↦ by
    fin_cases i
    · rw [h, probTvDist_self] at htv0
      norm_num at htv0
    · rw [h, probTvDist_self] at htv1
      norm_num at htv1
  have hnorm : ‖marginalTvSeq P Q‖ = √(1 / 2) := by
    rw [norm_marginalTvSeq_eq, Fin.sum_univ_two, htv0, htv1]
    norm_num
  have hmin_pos : 0 < min 1 ‖marginalTvSeq P Q‖ := by
    rw [hnorm]
    exact lt_min one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hlow_pos : 0 < kontorovichConst * min 1 ‖marginalTvSeq P Q‖ :=
    mul_pos kontorovichConst_pos hmin_pos
  have hpi_lt : probTvDist (Measure.pi P) (Measure.pi Q) < 1 := by
    have hle := probTvDist_pi_le_one_sub_prod P Q
    rw [Fin.prod_univ_two, htv0, htv1] at hle
    linarith
  exact ⟨hnt, P, Q, hP, hQ, hne, hmin_pos, hlow_pos,
    probTvDist_pi_ge_kontorovich P Q, hpi_lt⟩

end Witnesses

end Papers.arxiv_2409_10368
