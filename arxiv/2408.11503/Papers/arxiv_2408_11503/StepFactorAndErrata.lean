module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Eleutério, R. Vilela Mendes,
   "Brownian and fractional polymers with self-repulsion", arXiv:2408.11503 (v1),
   https://arxiv.org/abs/2408.11503v1, DOI: https://doi.org/10.1063/5.0234625. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11503.GibbsComparison
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Step Gibbs Factor, Separation Density, and Source Discrepancies (`arXiv:2408.11503v1`)

Formalizes step-factor positivity and well-definedness (Section 4.2, Eqs. `(SF1)`–`(SF2)`), the
repaired fractional separation density law (Section 3, Eq. `(2.9)`), and compiling counterexamples
for the source discrepancies in `arXiv:2408.11503v1`.

All results are proved strictly under standard Lean axioms.

## Main declarations

- `stepPartition_pos_of_exists_separated`, `stepPartition_half_pos`, `stepAvgSqLength_nonneg` —
  integrability and positivity of the step-factor partition function and expected squared length
  (Eqs. `(SF1)`–`(SF2)`).
- `separationDensity`, `map_smul_stdGaussian_eq_withDensity_separationDensity`,
  `integral_norm_sq_mul_separationDensity` — repaired fractional separation density as the
  pushforward of `stdGaussian`.
- `printed_separationDensity_integral_ne_one`, `printed_separationDensity_variance_ne`,
  `printed_midpoint_diff_neg` — counterexamples for the Eq. `(2.9)` exponent/variance errors and
  the midpoint kernel sign error (`Poly_repul_F.tex:486,488`).

## Source correspondence

- `Poly_repul_F.tex`: Section 3 Eq. `(2.9)`, Section 4.1
  Eq. `(486)`/`(488)`, and Section 4.2 Eqs. `(SF1)`–`(SF2)`.

## Formalization Notes

- In `Poly_repul_F.tex:335-345` (Eq. `(2.9)`), the printed exponent omits the square on `|z|`
  (so `ρ` does not integrate to `1`) and scales the per-coordinate variance by `n` (multiplying
  `𝔼[‖z‖^2]` by `n`).
- In `Poly_repul_F.tex:486,488`, `α - i - 1/2` and `u - i - 1/2` drop parentheses around
  `i - 1/2`, making the base negative for `α = i = 1` and on `[i - 1/2, i + 1/2)`.
-/

namespace Papers.arxiv_2408_11503

open scoped InnerProductSpace Real
open MeasureTheory

public section

/-! ### Section 4.2: Step Gibbs Factor Positivity & Well-Definedness (Eqs. (SF1)–(SF2)) -/

lemma stepGibbsWeight_nonneg (H ε : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    0 ≤ stepGibbsWeight H ε L n y := by
  rw [stepGibbsWeight_def]
  exact Finset.prod_nonneg fun e _ ↦ stepGibbsFactor_nonneg ε _

lemma stepGibbsWeight_le_one (H ε : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    stepGibbsWeight H ε L n y ≤ 1 := by
  rw [stepGibbsWeight_def]
  exact Finset.prod_le_one₀ (fun e _ ↦ stepGibbsFactor_nonneg ε _)
    (fun e _ ↦ stepGibbsFactor_le_one ε _)

/-- Equivalence between the step Gibbs weight `stepGibbsWeight` being `1` and the minimal
separation constraint `|ε| < ‖⟨y|M_α⟩ - ⟨y|M_{α'}⟩‖` for all pairs
(`Poly_repul_F.tex:676-680`). -/
theorem stepGibbsWeight_eq_one_iff (H ε : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    stepGibbsWeight H ε L n y = 1 ↔
      ∀ e : InteractionPair L, |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖ := by
  rw [stepGibbsWeight_def]
  have hfactor : ∀ e : InteractionPair L,
      stepGibbsFactor ε (monomerPos H y e.1.1 - monomerPos H y e.1.2) = 1 ↔
        |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖ := by
    intro e
    rw [stepGibbsFactor_def]
    split_ifs with h
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rw [← sq_lt_sq₀ (abs_nonneg ε) (norm_nonneg _), sq_abs]
      exact h
    · refine ⟨fun h10 ↦ by norm_num at h10, fun hlt ↦ ?_⟩
      exfalso
      apply h
      rw [← sq_abs ε, sq_lt_sq₀ (abs_nonneg ε) (norm_nonneg _)]
      exact hlt
  constructor
  · intro hprod e
    rw [← hfactor e]
    by_contra hne
    have hzero : stepGibbsFactor ε (monomerPos H y e.1.1 - monomerPos H y e.1.2) = 0 := by
      rw [stepGibbsFactor_def] at hne ⊢
      split_ifs at hne ⊢
      · exact absurd rfl hne
      · rfl
    have hprod0 : (∏ e' : InteractionPair L,
        stepGibbsFactor ε (monomerPos H y e'.1.1 - monomerPos H y e'.1.2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) hzero
    linarith
  · intro hall
    exact Finset.prod_eq_one fun e _ ↦ (hfactor e).mpr (hall e)

/-- The step Gibbs weight `stepGibbsWeight H ε L n` is the indicator of the open self-avoiding
configuration set `{y | ∀ e, |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖}`
(`Poly_repul_F.tex:657, 676-680`). -/
theorem stepGibbsWeight_eq_indicator (H ε : ℝ) (L n : ℕ) :
    stepGibbsWeight H ε L n =
      ({y : PolymerConfig L n |
        ∀ e : InteractionPair L, |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖}).indicator
        (fun _ ↦ (1 : ℝ)) := by
  ext y
  by_cases hy : ∀ e : InteractionPair L, |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖
  · rw [Set.indicator_of_mem hy, (stepGibbsWeight_eq_one_iff H ε L n y).mpr hy]
  · rw [Set.indicator_of_notMem hy]
    push Not at hy
    rcases hy with ⟨e, he⟩
    rw [stepGibbsWeight_def]
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    rw [stepGibbsFactor_def]
    have hnot : ¬ (ε ^ 2 < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖ ^ 2) := by
      rw [← sq_abs ε, sq_lt_sq₀ (abs_nonneg ε) (norm_nonneg _)]
      exact not_lt.mpr he
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma isOpen_separatedConfig (H ε : ℝ) (L n : ℕ) :
    IsOpen {y : PolymerConfig L n |
      ∀ e : InteractionPair L, |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖} := by
  have heq : {y : PolymerConfig L n |
      ∀ e : InteractionPair L, |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖} =
      ⋂ e : InteractionPair L,
        {y : PolymerConfig L n | |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖} := by
    ext y; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const ?_
  exact ((continuous_monomerPos H L n e.1.1).sub (continuous_monomerPos H L n e.1.2)).norm

lemma measurable_stepGibbsWeight (H ε : ℝ) (L n : ℕ) :
    Measurable (stepGibbsWeight H ε L n) := by
  rw [stepGibbsWeight_eq_indicator]
  exact measurable_const.indicator (isOpen_separatedConfig H ε L n).measurableSet

/-- Integrability of the step-factor partition integrand in Eq. `(SF2)`. -/
theorem integrable_gaussian_mul_stepGibbsWeight (H ε : ℝ) (L n : ℕ) :
    Integrable (fun y : PolymerConfig L n ↦
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * stepGibbsWeight H ε L n y) := by
  have hgauss : Integrable (fun y : PolymerConfig L n ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm (by norm_num)
  refine hgauss.mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_stepGibbsWeight H ε L n).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (stepGibbsWeight_nonneg H ε L n y))]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (stepGibbsWeight_le_one H ε L n y)

/-- Integrability of the end-to-end squared length numerator in Eq. `(SF2)`. -/
theorem integrable_gaussian_mul_norm_sq_mul_stepGibbsWeight (H ε : ℝ) {L n : ℕ} (hL : 0 < L) :
    Integrable (fun y : PolymerConfig L n ↦
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
        stepGibbsWeight H ε L n y) := by
  let α : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  let C : ℝ := ∑ i : Fin L, discreteMolchanKernel H (α.1 + 1) i.1 ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgauss4 : Integrable (fun y : PolymerConfig L n ↦
      (4 * C) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm (by norm_num)).const_mul (4 * C)
  refine hgauss4.mono' ?_ ?_
  · refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul ?_).mul
      (measurable_stepGibbsWeight H ε L n).aestronglyMeasurable
    exact (Continuous.aestronglyMeasurable
      (((continuous_monomerPos H L n α).norm).pow 2))
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have hnn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ‖monomerPos H y α‖ ^ 2 * stepGibbsWeight H ε L n y :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (stepGibbsWeight_nonneg H ε L n y)
    rw [Real.norm_of_nonneg hnn]
    have hmono_le : ‖monomerPos H y α‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Real.norm_eq_abs, sq_abs, monomerPos_apply]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ discreteMolchanKernel H (α.1 + 1) i.1) (fun i ↦ y (i, j))
    have hquad_exp : ‖y‖ ^ 2 ≤ 4 * Real.exp ((1 / 4 : ℝ) * ‖y‖ ^ 2) := by
      have hexp := Real.add_one_le_exp ((1 / 4 : ℝ) * ‖y‖ ^ 2)
      linarith
    have hstep1 : Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ‖monomerPos H y α‖ ^ 2 * stepGibbsWeight H ε L n y ≤
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * (C * ‖y‖ ^ 2) * 1 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hmono_le (Real.exp_nonneg _))
        (stepGibbsWeight_le_one H ε L n y) (stepGibbsWeight_nonneg H ε L n y)
        (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hC (sq_nonneg _)))
    refine hstep1.trans ?_
    have hstep2 : Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * (C * ‖y‖ ^ 2) * 1 ≤
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * (C * (4 * Real.exp ((1 / 4 : ℝ) * ‖y‖ ^ 2))) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad_exp hC) (Real.exp_nonneg _)
    refine hstep2.trans_eq ?_
    have hexp_mul : Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * ‖y‖ ^ 2) =
        Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * (C * (4 * Real.exp ((1 / 4 : ℝ) * ‖y‖ ^ 2)))
        = (4 * C) * (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
            Real.exp ((1 / 4 : ℝ) * ‖y‖ ^ 2)) := by ring
      _ = (4 * C) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by rw [hexp_mul]

lemma stepPartition_nonneg (H ε : ℝ) (L n : ℕ) :
    0 ≤ stepPartition H ε L n := by
  rw [stepPartition_def]
  exact integral_nonneg fun y ↦ mul_nonneg (Real.exp_nonneg _) (stepGibbsWeight_nonneg H ε L n y)

lemma stepAvgSqLength_nonneg (H ε : ℝ) (L n : ℕ) :
    0 ≤ stepAvgSqLength H ε L n := by
  rw [stepAvgSqLength_def]
  split_ifs with hL
  · refine div_nonneg (integral_nonneg fun y ↦ ?_) (stepPartition_nonneg H ε L n)
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (stepGibbsWeight_nonneg H ε L n y)
  · exact le_rfl

/-- Positivity of `stepPartition H ε L n` whenever a strictly `|ε|`-separated configuration
exists (`Poly_repul_F.tex:647-654`). -/
theorem stepPartition_pos_of_exists_separated {H ε : ℝ} {L n : ℕ}
    (hsep : ∃ y₀ : PolymerConfig L n,
      ∀ e : InteractionPair L, |ε| < ‖monomerPos H y₀ e.1.1 - monomerPos H y₀ e.1.2‖) :
    0 < stepPartition H ε L n := by
  rcases hsep with ⟨y₀, hy₀⟩
  let U : Set (PolymerConfig L n) :=
    {y | ∀ e : InteractionPair L, |ε| < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖}
  have hU_open : IsOpen U := isOpen_separatedConfig H ε L n
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y₀, hy₀⟩
  let f : PolymerConfig L n → ℝ :=
    fun y ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * stepGibbsWeight H ε L n y
  have hf_int : Integrable f := integrable_gaussian_mul_stepGibbsWeight H ε L n
  have hset_le : ∫ y in U, f y ≤ ∫ y, f y :=
    MeasureTheory.setIntegral_le_integral hf_int (Filter.Eventually.of_forall fun y ↦
      mul_nonneg (Real.exp_nonneg _) (stepGibbsWeight_nonneg H ε L n y))
  have hU_eq : ∫ y in U, f y = ∫ y in U, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun hU_open.measurableSet fun y hy ↦ ?_
    change Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * stepGibbsWeight H ε L n y = _
    rw [(stepGibbsWeight_eq_one_iff H ε L n y).mpr hy, mul_one]
  have hgauss_pos : 0 < ∫ y in U, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ Real.exp_nonneg _)
      (hf_int.integrableOn.congr_fun (fun y hy ↦ by
        change Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * stepGibbsWeight H ε L n y = _
        rw [(stepGibbsWeight_eq_one_iff H ε L n y).mpr hy, mul_one]) hU_open.measurableSet)]
    have hsupp : Function.support (fun y : PolymerConfig L n ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) =
        Set.univ := by
      ext y
      simp [(Real.exp_pos _).ne']
    rw [hsupp, Set.univ_inter]
    exact hU_pos
  rw [stepPartition_def]
  exact lt_of_lt_of_le (hU_eq ▸ hgauss_pos) hset_le

/-- Unconditional positivity of the Brownian (`H = 1/2`) step-factor partition function in every
dimension `n ≥ 1` (`Poly_repul_F.tex:660-674`). -/
theorem stepPartition_half_pos (ε : ℝ) (L : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < stepPartition (1 / 2) ε L n := by
  refine stepPartition_pos_of_exists_separated ?_
  let j₀ : Fin n := ⟨0, hn⟩
  let y₀ : PolymerConfig L n :=
    (WithLp.equiv 2 (Fin L × Fin n → ℝ)).symm fun p ↦ if p.2 = j₀ then |ε| + 1 else 0
  refine ⟨y₀, fun e ↦ ?_⟩
  have hcoord : ∀ α : Fin L,
      monomerPos (1 / 2) y₀ α j₀ = ((α.1 + 1 : ℕ) : ℝ) * (|ε| + 1) := by
    intro α
    rw [monomerPos_apply]
    have hsum : ∑ i : Fin L, discreteMolchanKernel (1 / 2) (α.1 + 1) i.1 * y₀ (i, j₀) =
        ∑ i : Fin L, if i.1 < α.1 + 1 then |ε| + 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [discreteMolchanKernel_half, brownianDiscreteKernel_def]
      have hy0 : y₀ (i, j₀) = |ε| + 1 := by simp [y₀]
      rw [hy0]
      split_ifs <;> ring
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin L ↦ i.1 < α.1 + 1).card = α.1 + 1 := by
      have hbij : (Finset.univ.filter fun i : Fin L ↦ i.1 < α.1 + 1).card =
          (Finset.range (α.1 + 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) α.2⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hk⟩
      rw [hbij, Finset.card_range]
    rw [hcard]
  have hdiff_j0 : |ε| < |monomerPos (1 / 2) y₀ e.1.1 j₀ - monomerPos (1 / 2) y₀ e.1.2 j₀| := by
    rw [hcoord e.1.1, hcoord e.1.2]
    have hlt : e.1.1.1 + 1 ≤ e.1.2.1 := e.2
    have hcast : ((e.1.1.1 + 1 : ℕ) : ℝ) + 1 ≤ ((e.1.2.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hlt
    have hval : |((e.1.1.1 + 1 : ℕ) : ℝ) * (|ε| + 1) -
        ((e.1.2.1 + 1 : ℕ) : ℝ) * (|ε| + 1)| =
        (((e.1.2.1 + 1 : ℕ) : ℝ) - ((e.1.1.1 + 1 : ℕ) : ℝ)) * (|ε| + 1) := by
      rw [← sub_mul, abs_mul, abs_of_neg (by linarith), neg_sub,
        abs_of_pos (by positivity : 0 < |ε| + 1)]
    rw [hval]
    have hge1 : 1 ≤ ((e.1.2.1 + 1 : ℕ) : ℝ) - ((e.1.1.1 + 1 : ℕ) : ℝ) := by linarith
    nlinarith [abs_nonneg ε]
  have hle_norm : |monomerPos (1 / 2) y₀ e.1.1 j₀ - monomerPos (1 / 2) y₀ e.1.2 j₀| ≤
      ‖monomerPos (1 / 2) y₀ e.1.1 - monomerPos (1 / 2) y₀ e.1.2‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (monomerPos (1 / 2) y₀ e.1.1 - monomerPos (1 / 2) y₀ e.1.2) j₀
  exact hdiff_j0.trans_le hle_norm

/-- For `L ≤ 1` (no interaction pairs), `stepPartition H ε L n > 0` unconditionally. -/
theorem stepPartition_pos_of_le_one (H ε : ℝ) {L : ℕ} (hL : L ≤ 1) (n : ℕ) :
    0 < stepPartition H ε L n := by
  refine stepPartition_pos_of_exists_separated ⟨0, fun e ↦ ?_⟩
  exfalso
  have h1 : e.1.1.1 < e.1.2.1 := e.2
  have h2 : e.1.2.1 < L := e.1.2.2
  omega

/-! ### Section 3 & Errata: Separation Density and Compiling Counterexamples -/

/-- Repaired fractional separation density `(2 π σ^2)^{-n/2} exp(-‖z‖^2 / (2 σ^2))` on `ℝ^n`
for scale `σ > 0` (e.g. `σ = |α - α'|^H`), correcting Eq. `(2.9)`. -/
noncomputable def separationDensity (n : ℕ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2))

theorem separationDensity_def (n : ℕ) (σ : ℝ) :
    separationDensity n σ = fun z : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

@[simp]
theorem separationDensity_apply (n : ℕ) (σ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    separationDensity n σ z =
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

lemma separationDensity_eq_edwardsGaussianApprox (n : ℕ) (σ : ℝ) :
    separationDensity n σ = edwardsGaussianApprox n (σ ^ 2) := by
  ext z
  rw [separationDensity_apply, edwardsGaussianApprox_apply]

lemma separationDensity_nonneg (n : ℕ) (σ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ separationDensity n σ z := by
  rw [separationDensity_eq_edwardsGaussianApprox]
  exact edwardsGaussianApprox_nonneg n (sq_nonneg σ) z

lemma integrable_separationDensity (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (separationDensity n σ) := by
  rw [separationDensity_eq_edwardsGaussianApprox]
  exact integrable_edwardsGaussianApprox n (sq_pos_of_pos hσ)

/-- The repaired separation density integrates to `1` over `ℝ^n` for every `σ > 0`. -/
theorem integral_separationDensity_eq_one (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin n), separationDensity n σ z = 1 := by
  rw [separationDensity_eq_edwardsGaussianApprox]
  exact integral_edwardsGaussianApprox_eq_one n (sq_pos_of_pos hσ)

/-- Pushing forward the standard Gaussian `stdGaussian (EuclideanSpace ℝ (Fin n))` under
`y ↦ σ • y` (`σ > 0`) yields the Lebesgue measure with density `separationDensity n σ`. -/
theorem map_smul_stdGaussian_eq_withDensity_separationDensity (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun y ↦ σ • y) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (separationDensity n σ z)) := by
  let μ₁ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun y ↦ σ • y)
  let μ₂ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.withDensity (fun z ↦ ENNReal.ofReal (separationDensity n σ z))
  have hmeas_smul : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ σ • y) :=
    (continuous_const_smul σ).measurable
  have hprob1 : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_smul.aemeasurable).mpr inferInstance
  have hmeas_dens : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (separationDensity n σ z)) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    change Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)))
    exact (Continuous.measurable (by fun_prop))
  have hprob2 : IsProbabilityMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_separationDensity n hσ)
        (Filter.Eventually.of_forall (separationDensity_nonneg n σ)),
      integral_separationDensity_eq_one n hσ, ENNReal.ofReal_one]
  refine Measure.ext_of_charFun ?_
  ext t
  have hcf1 : charFun μ₁ t = Complex.exp (-(σ : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply]
    change ∫ z, Complex.exp (↑⟪z, t⟫_ℝ * Complex.I) ∂((ProbabilityTheory.stdGaussian _).map
      (fun y ↦ σ • y)) = _
    rw [integral_map hmeas_smul.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have hinner : (fun y : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (↑⟪σ • y, t⟫_ℝ * Complex.I)) =
        fun y ↦ Complex.exp (↑⟪y, σ • t⟫_ℝ * Complex.I) := by
      ext y
      rw [real_inner_smul_left, real_inner_smul_right]
    have hcf_std : ∫ y : EuclideanSpace ℝ (Fin n),
        Complex.exp (↑⟪y, σ • t⟫_ℝ * Complex.I) ∂(ProbabilityTheory.stdGaussian _) =
        charFun (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) (σ • t) := by
      rw [charFun_apply]
    rw [hinner, hcf_std, ProbabilityTheory.charFun_stdGaussian, norm_smul,
      Real.norm_of_nonneg hσ.le]
    congr 1
    push_cast
    ring
  have hcf2 : charFun μ₂ t = Complex.exp (-(σ : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply]
    change ∫ z, Complex.exp (↑⟪z, t⟫_ℝ * Complex.I)
      ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (separationDensity n σ z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (ENNReal.ofReal (separationDensity n σ z)).toReal •
          Complex.exp (↑⟪z, t⟫_ℝ * Complex.I)) =
        fun z ↦ (((2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-((1 / (2 * σ ^ 2) : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
            Complex.I * ↑⟪t, z⟫_ℝ) := by
      ext z
      rw [ENNReal.toReal_ofReal (separationDensity_nonneg n σ z), Complex.real_smul,
        separationDensity_apply, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
        ← Complex.exp_add]
      congr 2
      rw [real_inner_comm t z]
      push_cast
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
    have hb_re : (0 : ℝ) < ((1 / (2 * σ ^ 2) : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      positivity
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb_re Complex.I t,
      Fintype.card_fin]
    have hpref : (((2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (Real.pi / ((1 / (2 * σ ^ 2) : ℝ) : ℂ)) ^ ((n : ℂ) / 2) = 1 := by
      have h1 : (Real.pi / ((1 / (2 * σ ^ 2) : ℝ) : ℂ)) =
          ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) := by
        push_cast
        field_simp
      have h2 : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * σ ^ 2)]
      have hexp0 : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
      rw [hexp0, Real.rpow_zero, Complex.ofReal_one]
    have hexp_c : Complex.I ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * ((1 / (2 * σ ^ 2) : ℝ) : ℂ)) =
        -(σ : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2 := by
      rw [Complex.I_sq]
      push_cast
      field_simp
      ring
    rw [← mul_assoc, hpref, one_mul, hexp_c]
  rw [hcf1, hcf2]

/-- Expected squared norm under `σ • stdGaussian`: `𝔼[‖σ • y‖^2] = n σ^2`. -/
theorem integral_norm_sq_smul_stdGaussian (n : ℕ) (σ : ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖σ • y‖ ^ 2
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) = (n : ℝ) * σ ^ 2 := by
  have hcoord : ∀ j : Fin n,
      (∫ y : EuclideanSpace ℝ (Fin n), (y j) ^ 2
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) = 1) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (y j) ^ 2)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro j
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ y j)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
        (ProbabilityTheory.gaussianReal 0 1) := by
      have h0 := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := (1 : Matrix (Fin n) (Fin n) ℝ))
        Matrix.PosSemidef.one (i := j)
      simpa [ProbabilityTheory.multivariateGaussian_zero_one] using h0
    have hint_g : Integrable (fun t : ℝ ↦ t ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (y j) ^ 2)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      have hcomp := (integrable_map_measure
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Continuous.aemeasurable (by fun_prop))).mp (hmp.map_eq.symm ▸ hint_g)
      exact hcomp
    have heq_int : ∫ y : EuclideanSpace ℝ (Fin n), (y j) ^ 2
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
        ∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) := by
      have hmap := integral_map (Continuous.aemeasurable (by fun_prop))
        (Continuous.aestronglyMeasurable (by fun_prop) :
          AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2)
            ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun y ↦ y j)))
      rw [hmp.map_eq] at hmap
      exact hmap.symm
    have hvar := ProbabilityTheory.variance_eq_sub
      (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    simp only [Pi.pow_apply, id_eq] at hvar
    rw [ProbabilityTheory.variance_id_gaussianReal, ProbabilityTheory.integral_id_gaussianReal]
      at hvar
    have h1 : ∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
      simpa using hvar.symm
    exact ⟨heq_int.trans h1, hint_y⟩
  have hnorm_sq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖σ • y‖ ^ 2) =
      fun y ↦ σ ^ 2 * ∑ j : Fin n, (y j) ^ 2 := by
    ext y
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ (hcoord j).2)]
  simp_rw [fun j ↦ (hcoord j).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_comm (σ ^ 2)]

/-- Expected squared norm under `separationDensity n σ` (`σ > 0`):
`∫ ‖z‖^2 separationDensity n σ z dz = n σ^2`. -/
theorem integral_norm_sq_mul_separationDensity (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2 * separationDensity n σ z = (n : ℝ) * σ ^ 2 := by
  have hmeas_smul : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ σ • y) :=
    (continuous_const_smul σ).measurable
  have hmeas_dens : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (separationDensity n σ z)) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    change Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)))
    exact (Continuous.measurable (by fun_prop))
  have h1 : ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2 * separationDensity n σ z =
      ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2
        ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (separationDensity n σ z))) := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (separationDensity_nonneg n σ z), smul_eq_mul, mul_comm]
  rw [h1, ← map_smul_stdGaussian_eq_withDensity_separationDensity n hσ,
    integral_map hmeas_smul.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_norm_sq_smul_stdGaussian]

/-- Fractional Brownian motion separation density normalization at `σ = |α - α'|^H` (`α ≠ α'`). -/
theorem integral_separationDensity_fbm_eq_one (n : ℕ) {α α' : ℕ} (hα : α ≠ α') (H : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n),
      separationDensity n (|(α : ℝ) - α'| ^ H) z = 1 := by
  have hpos : 0 < |(α : ℝ) - α'| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hα))
  exact integral_separationDensity_eq_one n (Real.rpow_pos_of_pos hpos H)

/-- Expected squared monomer separation `n |α - α'|^{2H}` under the repaired separation
density at `σ = |α - α'|^H` (`α ≠ α'`). -/
theorem integral_norm_sq_mul_separationDensity_fbm (n : ℕ) {α α' : ℕ} (hα : α ≠ α') (H : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n),
      ‖z‖ ^ 2 * separationDensity n (|(α : ℝ) - α'| ^ H) z =
      (n : ℝ) * |(α : ℝ) - α'| ^ (2 * H) := by
  have hpos : 0 < |(α : ℝ) - α'| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hα))
  rw [integral_norm_sq_mul_separationDensity n (Real.rpow_pos_of_pos hpos H)]
  congr 1
  rw [← Real.rpow_natCast (|(α : ℝ) - α'| ^ H) 2, ← Real.rpow_mul hpos.le]
  congr 1
  push_cast
  ring

/-- Exact integral of the printed Eq. `(2.9)` separation density in dimension `n = 1` with
`|α - α'| = 1` (`Poly_repul_F.tex:335-338`): omitting the square on `|z|` yields `2 √(2/π)`. -/
theorem integral_printed_separationDensity_one_dim :
    ∫ z : ℝ, (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * |z|) =
      2 * Real.sqrt (2 / Real.pi) := by
  let g : ℝ → ℝ := fun z ↦ Real.exp (-(1 / 2 : ℝ) * |z|)
  have hg_Ioi : ∫ z in Set.Ioi (0 : ℝ), g z = 2 := by
    have hcongr : ∫ z in Set.Ioi (0 : ℝ), g z =
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * z ^ (1 : ℝ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      change Real.exp (-(1 / 2 : ℝ) * |z|) = _
      rw [abs_of_pos (Set.mem_Ioi.mp hz), Real.rpow_one]
    rw [hcongr, integral_exp_neg_mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hg_Iic : ∫ z in Set.Iic (0 : ℝ), g z = 2 := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) g
    have heven : (fun x : ℝ ↦ g (-x)) = g := by
      ext x
      simp only [g, abs_neg]
    rw [heven, neg_zero] at hcomp
    exact hcomp.trans hg_Ioi
  have hint_g : Integrable g := by
    have hIoi_int : IntegrableOn g (Set.Ioi 0) := by
      have h0 : IntegrableOn (fun z : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * z)) (Set.Ioi 0) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num)
      refine h0.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
      change Real.exp (-(1 / 2 : ℝ) * z) = Real.exp (-(1 / 2 : ℝ) * |z|)
      rw [abs_of_pos (Set.mem_Ioi.mp hz)]
    have hIio_int : IntegrableOn g (Set.Iio 0) := by
      have heq : (fun z : ℝ ↦ g (-z)) = g := by ext z; simp only [g, abs_neg]
      have hcomp_int : IntegrableOn (fun z ↦ g (-z)) (Set.Iio 0) := by
        have hmp := (Measure.measurePreserving_neg
          (volume : Measure ℝ)).integrableOn_comp_preimage (f := g)
          (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
        have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
          ext x; simp
        rw [hpre] at hmp
        exact hmp.mpr hIoi_int
      simpa [heq] using hcomp_int
    have hIic_eq : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq]
    have hIic_int : IntegrableOn g (Set.Iic 0) :=
      hIic_eq ▸ hIio_int.union (MeasureTheory.integrableOn_singleton (hx := by simp))
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic_int.union hIoi_int
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint_g.integrableOn
    hint_g.integrableOn
  have hg_univ : ∫ z : ℝ, g z = 4 := by
    linarith [hsplit, hg_Iic, hg_Ioi]
  rw [MeasureTheory.integral_const_mul]
  change (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (∫ z : ℝ, g z) = 2 * Real.sqrt (2 / Real.pi)
  rw [hg_univ, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity)]
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [Real.sqrt_mul (by positivity)]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  calc
    (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * 4
      = 2 * (2 / (Real.sqrt 2 * Real.sqrt Real.pi)) := by ring
    _ = 2 * ((Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt Real.pi)) := by
        rw [Real.mul_self_sqrt (by norm_num)]
    _ = 2 * (Real.sqrt 2 / Real.sqrt Real.pi) := by field_simp

/-- Counterexample for Eq. `(2.9)` (`Poly_repul_F.tex:335-338`): in dimension `n = 1` with
`|α - α'| = 1`, the printed formula does not integrate to `1` (its integral is `2 √(2/π) > 1`). -/
theorem printed_separationDensity_integral_ne_one :
    ∫ z : ℝ, (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * |z|) ≠ 1 := by
  rw [integral_printed_separationDensity_one_dim]
  intro h
  have hsq : (2 * Real.sqrt (2 / Real.pi)) ^ 2 = 1 ^ 2 := by rw [h]
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
  have hpi : Real.pi = 8 := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hsq
    linarith
  linarith [Real.pi_lt_four]

/-- Counterexample for Eq. `(2.9)` variance scaling (`Poly_repul_F.tex:335-345`): in dimension
`n = 2` with `|α - α'| = 1`, using the printed covariance `σ_printed^2 = n |α - α'|^{2H} = 2`
inflates `𝔼[‖z‖^2]` to `n^2 = 4 ≠ 2`. -/
theorem printed_separationDensity_variance_ne :
    ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 * separationDensity 2 (Real.sqrt 2) z = 4 ∧
      (4 : ℝ) ≠ 2 := by
  refine ⟨?_, by norm_num⟩
  rw [integral_norm_sq_mul_separationDensity 2 (Real.sqrt_pos.mpr (by norm_num)),
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Counterexample for the midpoint kernel sign error (`Poly_repul_F.tex:486, 488`): for 1-indexed
`α = 1`, `i = 1`, the printed difference `α - i - 1/2 = -1/2 < 0` (admitting no real fourth root
at `H = 3/4`), whereas the true midpoint difference `α - (i - 1/2) = 1/2 > 0`, and on the entire
integration interval `[1/2, 1]` the printed integrand factor `u - 1 - 1/2 ≤ -1/2 < 0` while the
corrected `u - (1 - 1/2) ≥ 0`. -/
theorem printed_midpoint_diff_neg :
    ((1 : ℝ) - 1 - 1 / 2 = -(1 / 2) ∧ (1 : ℝ) - 1 - 1 / 2 < 0) ∧
      (¬ ∃ r : ℝ, r ^ 4 = (1 : ℝ) - 1 - 1 / 2) ∧
      ((1 : ℝ) - ((1 : ℝ) - 1 / 2) = 1 / 2 ∧ 0 < (1 : ℝ) - ((1 : ℝ) - 1 / 2)) ∧
      (∀ u ∈ Set.Icc ((1 : ℝ) - 1 / 2) 1,
        u - 1 - 1 / 2 ≤ -(1 / 2) ∧ 0 ≤ u - ((1 : ℝ) - 1 / 2)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ⟨by norm_num, by norm_num⟩, fun u hu ↦ ?_⟩
  · rintro ⟨r, hr⟩
    have h4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
    have hnn : 0 ≤ r ^ 4 := h4 ▸ sq_nonneg (r ^ 2)
    linarith
  · rcases hu with ⟨hu1, hu2⟩
    constructor <;> linarith

/-- The corrected 0-indexed midpoint kernel at `α = 1`, `i = 0` (1-indexed `α = 1, i = 1`)
evaluates `molchanKernel H 1 (1 / 2)` at `s = 1 / 2 < 1 = t` (`1 - 1/2 = 1/2 > 0`). -/
lemma discreteMolchanKernel_one_zero (H : ℝ) :
    discreteMolchanKernel H 1 0 = molchanKernel H 1 (1 / 2) := by
  rw [discreteMolchanKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℕ) < 1) h)]
  norm_num

end

end Papers.arxiv_2408_11503
