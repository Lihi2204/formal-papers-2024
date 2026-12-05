module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.FiniteHorizonProjection
public import Papers.arxiv_2401_08642.MinimaxClassesDEpsDVU

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Joint-Satisfiability Minimax Witness on `HVec (Fin 2)` for `D_ε^1 × D_V^{U1}`

Constructs an explicit non-degenerate (`HVec (Fin 2)`, `d = 1`, `τ = 1`, prediction MSE `24`)
joint-satisfiability witness for `classDEps_1 ×ˢ classDVU_1`, proving saddle-point optimality,
minimax robustness, and genuine least favorability via an `L²`-projection minimizer selection.

## Main declarations

- `exClassP`, `exClassV`, `exClassU`, `exClassQ`, `exOptH0`
- `witness_DEps_DVU_saddlePoint_minimaxRobust`

## Source correspondence

Supports Section 5.2 (`\label{set2_e_n_c}`, `main.tex`
L1805–2037) of `arXiv:2401.08642v1` by exhibiting concrete non-degenerate spectral densities and
optimal spectral characteristic satisfying all minimax-robust and least-favorability conditions
jointly.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate Topology

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma isPositive_ofReal_smul {ι : Type*} {r : ℝ} (hr : 0 ≤ r) {M : HOp ι}
    (hM : M.IsPositive) : ((r : ℂ) • M).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex] at hM ⊢; intro x; obtain ⟨hre, hnn⟩ := hM x
  simp only [smul_apply, inner_smul_left, conj_ofReal, RCLike.re_to_complex]
  have hre' : ((inner ℂ (M x) x).re : ℂ) = inner ℂ (M x) x := by simpa using hre
  rw [← hre', ← ofReal_mul, ofReal_re]; exact ⟨rfl, mul_nonneg hr hnn⟩

/-- Signal operator moment `P = 23 I` for the `HVec (Fin 2)` minimax witness. -/
def exClassP : HOp (Fin 2) := (23 : ℂ) • 1

theorem exClassP_def : exClassP = (23 : ℂ) • 1 := by rfl

/-- Lower noise spectral bound `V(ω) = (1 / 2) I` for the `HVec (Fin 2)` minimax witness. -/
def exClassV (_ : ℝ) : HOp (Fin 2) := ((1 / 2 : ℝ) : ℂ) • 1

theorem exClassV_def (ω : ℝ) : exClassV ω = ((1 / 2 : ℝ) : ℂ) • 1 := by rfl

/-- Upper noise spectral bound `U(ω) = 2 I` for the `HVec (Fin 2)` minimax witness. -/
def exClassU (_ : ℝ) : HOp (Fin 2) := (2 : ℂ) • 1

theorem exClassU_def (ω : ℝ) : exClassU ω = (2 : ℂ) • 1 := by rfl

/-- Noise operator moment `Q = I` for the `HVec (Fin 2)` minimax witness. -/
def exClassQ : HOp (Fin 2) := 1

theorem exClassQ_def : exClassQ = 1 := by rfl

/-- Minimax-robust optimal spectral characteristic `h₀` on `HVec (Fin 2)`. -/
def exOptH0 : ℝ → HVec (Fin 2) :=
  optimalSpectralChar 1 1 exG exPInv (fun _ ↦ exE0) (fun ω ↦ (1 - cexp (I * ω)) • exE0)
    (trigSeries fun j ↦ if j = 0 then (24 : ℂ) • exE0 else if j = 1 then exE0 else 0)

theorem exOptH0_def :
    exOptH0 = optimalSpectralChar 1 1 exG exPInv (fun _ ↦ exE0)
      (fun ω ↦ (1 - cexp (I * ω)) • exE0)
      (trigSeries fun j ↦ if j = 0 then (24 : ℂ) • exE0 else if j = 1 then exE0 else 0) := by
  rfl

private abbrev exB : ℝ → HVec (Fin 2) := fun _ ↦ exE0
private abbrev exMSE (f g : ℝ → HOp (Fin 2)) (h : ℝ → HVec (Fin 2)) (ω : ℝ) : ℝ :=
  mseIntegrand 1 1 f g exB exB h ω
private abbrev exDelta (f g : ℝ → HOp (Fin 2)) (h : ℝ → HVec (Fin 2)) : ℝ :=
  predictionMSE 1 1 f g exB exB h
private lemma ii_iff_int {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} :
    IntervalIntegrable φ volume (-Real.pi) Real.pi ↔ Integrable φ Iocπ :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi

private def exC0Seq : ℕ → HVec (Fin 2) := fun j ↦
  if j = 0 then (24 : ℂ) • exE0 else if j = 1 then exE0 else 0

private lemma ex_incFactor_ne_zero {ω : ℝ} (hω : ω ≠ 0) (hexp : cexp (I * ω) ≠ 1) :
    incFactor 1 1 ω ≠ 0 := by
  rw [incFactor_def]; simp only [Nat.cast_one, mul_one, pow_one]
  refine div_ne_zero ?_ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hω))
  rw [show (1 : ℂ) - cexp (-I * ω) = starRingEnd ℂ ((1 : ℂ) - cexp (I * ω)) by
    simp [← exp_conj]]
  exact star_ne_zero.mpr (sub_ne_zero.mpr hexp.symm)

private lemma exF_pos_ae : ∀ᵐ ω ∂Iocπ, (exF ω).IsPositive := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨_, hexp⟩
  have hpos : 0 < ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hexp : cexp (I * ω) ≠ 1).symm))
  have hle2 : ‖(1 : ℂ) - cexp (I * ω)‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_one, mul_comm, norm_exp_ofReal_mul_I]; norm_num)
  have hdiv : (1 : ℝ) ≤ 25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 := by
    rw [one_le_div hpos]; nlinarith [norm_nonneg ((1 : ℂ) - cexp (I * ω))]
  rw [exF_def]; exact isPositive_ofReal_smul (mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr hdiv))
    ContinuousLinearMap.isPositive_one

private lemma exF_w_ae :
    (fun ω : ℝ ↦ (incWeight 1 1 ω : ℂ) • exF ω) =ᵐ[volume.restrict (Set.uIoc (-Real.pi)
      Real.pi)] fun ω ↦ (23 + cexp (I * ω * (1 : ℤ)) + cexp (I * ω * (-1 : ℤ))) •
      (1 : HOp (Fin 2)) := by
  rw [Set.uIoc_of_le neg_pi_le_pi]
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
  have hnorm : ‖(1 : ℂ) - cexp (I * ω)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa using hexp : cexp (I * ω) ≠ 1).symm)
  rw [exF_def, smul_smul, ← ofReal_mul]
  have hsc : incWeight 1 1 ω * (ω ^ 2 * (25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1)) =
      25 - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 := by
    rw [incWeight_def]; simp only [Nat.cast_one, mul_one, pow_two]; field_simp [hω, hnorm]
  have hm := mul_sub_cexp_conj 1 ω; simp only [Nat.cast_one, mul_one] at hm
  rw [hsc]; push_cast; rw [← hm]; congr 1
  simp only [mul_one, mul_neg]
  have hprod : cexp (I * ω) * cexp (-(I * ω)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [show -I * (ω : ℂ) = -(I * ω) by ring]; linear_combination -hprod

private lemma exF_mem_DEps_1 : exF ∈ classDEps_1 1 1 (1 / 2) exF exClassP := by
  have hf_pos : ∀ᵐ ω ∂Iocπ, (exF ω).IsPositive ∧ HasFiniteTrace (exF ω) :=
    exF_pos_ae.mono fun _ h ↦ ⟨h, hasFiniteTrace_of_finite _⟩
  have hc : IntervalIntegrable (fun ω : ℝ ↦ (23 + cexp (I * ω * (1 : ℤ)) +
      cexp (I * ω * (-1 : ℤ))) • (1 : HOp (Fin 2))) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi : ∫ ω in (-Real.pi)..Real.pi, (23 + cexp (I * ω * (1 : ℤ)) +
      cexp (I * ω * (-1 : ℤ))) = (23 : ℂ) * (2 * Real.pi) := by
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (23 : ℂ)) volume (-Real.pi) Real.pi :=
      intervalIntegrable_const
    have hc2 : IntervalIntegrable (fun ω : ℝ ↦ cexp (I * ω * (1 : ℤ))) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun ω : ℝ ↦ cexp (I * ω * (-1 : ℤ))) volume (-Real.pi)
        Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const, integral_cexp_int_mul 1, integral_cexp_int_mul (-1)]
    simp [sub_neg_eq_add, two_mul, real_smul]; ring
  refine mem_classDEps_1_iff.mpr ⟨hf_pos, hc.congr_ae exF_w_ae.symm, ?_, exF, hf_pos,
    Eventually.of_forall fun ω ↦ by rw [← add_smul]; norm_num⟩
  rw [intervalIntegral.integral_congr_ae_restrict exF_w_ae,
    intervalIntegral.integral_smul_const, hi, smul_smul, exClassP_def]
  congr 1; field_simp [Real.pi_ne_zero]

private lemma exG_mem_DVU_1 : exG ∈ classDVU_1 exClassV exClassU exClassQ := by
  refine mem_classDVU_1_iff.mpr ⟨Eventually.of_forall fun ω ↦ ⟨?_, hasFiniteTrace_of_finite _,
    ?_, ?_⟩, ?_, ?_⟩
  · rw [exG_def]; exact ContinuousLinearMap.isPositive_one
  · rw [loewnerLe_iff, exG_def, exClassV_def, show (1 : HOp (Fin 2)) - ((1 / 2 : ℝ) : ℂ) • 1 =
      ((1 / 2 : ℝ) : ℂ) • 1 by ext1 x; simp; module]
    exact isPositive_ofReal_smul (by norm_num) ContinuousLinearMap.isPositive_one
  · rw [loewnerLe_iff, exG_def, exClassU_def, show (2 : ℂ) • (1 : HOp (Fin 2)) - 1 =
      ((1 : ℝ) : ℂ) • 1 by ext1 x; simp; module]
    exact isPositive_ofReal_smul zero_le_one ContinuousLinearMap.isPositive_one
  · rw [show exG = fun _ ↦ (1 : HOp (Fin 2)) from funext exG_def]
    exact intervalIntegrable_const
  · rw [show exG = fun _ ↦ (1 : HOp (Fin 2)) from funext exG_def,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, exClassQ_def]
    ext1 v; simp only [smul_apply, one_apply_eq_self]
    ext i; change (2 * (Real.pi : ℂ))⁻¹ * ((2 * Real.pi : ℝ) • v i) = v i
    rw [Complex.real_smul]; push_cast; field_simp [Real.pi_ne_zero]

private lemma exC0_val (ω : ℝ) : trigSeries exC0Seq ω = (24 + cexp (I * ω)) • exE0 := by
  rw [trigSeries_def, tsum_eq_sum (s := Finset.range 2) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    have h0 : exC0Seq j = 0 := by dsimp [exC0Seq]; split_ifs <;> first | omega | rfl
    simp [h0]]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [exC0Seq, ↓reduceIte, Nat.cast_zero, mul_zero, exp_zero, one_ne_zero, Nat.cast_one,
    mul_one, add_smul, smul_smul]; ring_nf

private lemma exOptH0_eq_hStar :
    exOptH0 = optimalSpectralCharN 1 1 0 exG exPInv (truncSeq 0 fun _ ↦ exE0)
      (trigSeries exC0Seq) := by
  let a : ℕ → HVec (Fin 2) := truncSeq 0 (fun _ ↦ exE0)
  have hB : trigPoly 0 (finiteTransformN 1 1 0 a) = fun _ ↦ exE0 := by
    funext ω; simp [trigPoly_def, finiteTransformN_def, dTau_def, a, truncSeq_def]
  have hA : trigPoly (0 + 1 * 1) (finiteDiffSeqN 1 1 0 a) =
      fun ω : ℝ ↦ (1 - cexp (I * ω)) • exE0 := by
    funext ω; rw [finitePoly_finiteDiffSeqN_eq]; simp [trigPoly_def, a, truncSeq_def]
  funext ω; rw [exOptH0_def, optimalSpectralCharN_def, hB, hA]; rfl

private lemma exCombR_ae : ∀ᵐ ω ∂Iocπ, combinedDensity 1 exF exG ω ∘L exPInv ω = 1 := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
  have hexp1 : cexp (I * ω) ≠ 1 := by simpa using hexp
  have hpos : ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hexp1.symm))
  have hcomb : combinedDensity 1 exF exG ω = ((25 * (incWeight 1 1 ω)⁻¹ : ℝ) : ℂ) • 1 := by
    rw [combinedDensity_def, exF_def, exG_def,
      show (ω : ℂ) ^ (2 * 1) • (1 : HOp (Fin 2)) = ((ω ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) by
        push_cast; ring_nf, ← add_smul]
    congr 1; rw [← ofReal_add,
      show (incWeight 1 1 ω)⁻¹ = ω ^ 2 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 by simp [incWeight_def]]
    congr 1; field_simp [hpos]; ring
  have hw := incWeight_ne_zero (d := 1) hω hexp
  have h11 : (1 : HOp (Fin 2)) ∘L (1 : HOp (Fin 2)) = 1 := by ext1 v; simp
  rw [hcomb, exPInv_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h11,
    smul_smul, ← ofReal_mul, show ((25 : ℝ)⁻¹ * incWeight 1 1 ω) * (25 * (incWeight 1 1 ω)⁻¹) =
      1 by field_simp [hw], ofReal_one, one_smul]

private lemma exUF_ae :
    ∀ᵐ ω ∂Iocπ, unfactoredUF 1 1 exG exPInv (fun ω ↦ (1 - cexp (I * ω)) • exE0)
      (trigSeries exC0Seq) ω = exE0 := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
  have hw := incWeight_ne_zero (d := 1) hω hexp
  rw [unfactoredUF_def, cFRes_def, exG_def, transposeOp_one, one_apply_eq_self, exC0_val,
    ← add_smul, show (1 - cexp (I * ω)) + (24 + cexp (I * ω)) = (25 : ℂ) by ring, exPInv_def,
    transposeOp_smul, transposeOp_one, smul_apply, one_apply_eq_self, smul_smul, smul_smul,
    show ((incWeight 1 1 ω)⁻¹ : ℂ) * (((25 : ℝ)⁻¹ * incWeight 1 1 ω : ℝ) : ℂ) * (25 : ℂ) = 1 by
      push_cast; field_simp [hw], one_smul]

private lemma exUG_ae :
    ∀ᵐ ω ∂Iocπ, unfactoredUG 1 1 exF exPInv exB (trigSeries exC0Seq) ω =
      cexp (-I * ω) • exE0 := by
  have hfw : ∀ᵐ ω ∂Iocπ, (incWeight 1 1 ω : ℂ) • exF ω =
      (23 + cexp (I * ω * (1 : ℤ)) + cexp (I * ω * (-1 : ℤ))) • (1 : HOp (Fin 2)) := by
    have h := exF_w_ae; rwa [Set.uIoc_of_le neg_pi_le_pi] at h
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos, hfw] with ω ⟨hω, hexp⟩ hfwω
  have hw := incWeight_ne_zero (d := 1) hω hexp
  have hprod : cexp (-I * ω) * cexp (I * ω) = 1 := by rw [← exp_add]; simp
  rw [unfactoredUG_def, cGRes_def, pow_one,
    show (incWeight 1 1 ω : ℂ) • transposeOp (exF ω) (exB ω) =
      transposeOp ((incWeight 1 1 ω : ℂ) • exF ω) (exB ω) by rw [transposeOp_smul, smul_apply],
    hfwω, transposeOp_smul, transposeOp_one, smul_apply, one_apply_eq_self, exC0_val, smul_smul,
    ← sub_smul]
  have hcoeff : (23 + cexp (I * ω) + cexp (-(I * ω))) -
      (1 - cexp (-(I * ω))) * (24 + cexp (I * ω)) = 25 * cexp (-(I * ω)) := by
    have hprod' : cexp (-(I * ω)) * cexp (I * ω) = 1 := by simpa only [neg_mul] using hprod
    linear_combination hprod'
  simp only [Nat.cast_one, Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_mul]
  rw [hcoeff, exPInv_def, transposeOp_smul, transposeOp_one, smul_apply, one_apply_eq_self,
    smul_smul, smul_smul]
  rw [show ((incWeight 1 1 ω : ℝ) : ℂ)⁻¹ * (((25 : ℝ)⁻¹ * incWeight 1 1 ω : ℝ) : ℂ) *
      (25 * cexp (-(I * ω))) = cexp (-(I * ω)) by push_cast; field_simp [hw]]

private lemma exRg_ae :
    ∀ᵐ ω ∂Iocπ, rankOne ℂ (conjVec (unfactoredUG 1 1 exF exPInv exB (trigSeries exC0Seq) ω))
      (conjVec (unfactoredUG 1 1 exF exPInv exB (trigSeries exC0Seq) ω)) =
      rankOne ℂ (conjVec exE0) (conjVec exE0) := by
  filter_upwards [exUG_ae] with ω hω
  rw [hω, conjVec_smul]; ext1 x
  have h1 : star (cexp (-I * ω)) = cexp (I * ω) := by
    rw [RCLike.star_def]; simp [← exp_conj]
  have h2 : starRingEnd ℂ (cexp (I * ω)) * cexp (I * ω) = 1 := by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add]; simp
  rw [rankOne_apply, rankOne_apply, h1, inner_smul_left, smul_smul, mul_assoc,
    mul_comm ⟪conjVec exE0, x⟫_ℂ, ← mul_assoc, h2, one_mul]

private lemma ex_cont_sp :
    Continuous (fun p : HOp (Fin 2) × HVec (Fin 2) ↦ (spectralPairing p.1 p.2 p.2).re) := by
  simp_rw [spectralPairing_def]
  exact Complex.continuous_re.comp ((continuous_conjVec.comp continuous_snd).inner
    (continuous_fst.clm_apply (continuous_conjVec.comp continuous_snd)))

private lemma ex_incFactor_meas : Measurable (fun ω ↦ incFactor 1 1 ω) := by
  simp_rw [incFactor_def]; fun_prop

private lemma ex_mse_aes {f g : ℝ → HOp (Fin 2)} (hf : AEStronglyMeasurable f Iocπ)
    (hg : AEStronglyMeasurable g Iocπ) {h : ℝ → HVec (Fin 2)} (hh : AEStronglyMeasurable h Iocπ) :
    AEStronglyMeasurable (fun ω ↦ exMSE f g h ω) Iocπ := by
  have hu₁ : AEStronglyMeasurable (fun ω ↦ incFactor 1 1 ω • exE0 - h ω) Iocπ :=
    (ex_incFactor_meas.aestronglyMeasurable.smul aestronglyMeasurable_const).sub hh
  have hu₂ : AEStronglyMeasurable (fun ω : ℝ ↦ (I * (ω : ℂ)) ^ 1 •
      (incFactor 1 1 ω • exE0 - h ω) - exE0) Iocπ :=
    ((by fun_prop : Continuous fun ω : ℝ ↦ (I * (ω : ℂ)) ^ 1).aestronglyMeasurable.smul hu₁).sub
      aestronglyMeasurable_const
  dsimp only [exMSE]; simp_rw [mseIntegrand_def, add_re]
  exact (ex_cont_sp.comp_aestronglyMeasurable (hf.prodMk hu₁)).add
    (ex_cont_sp.comp_aestronglyMeasurable (hg.prodMk hu₂))

private lemma ex_coercive_pt {f : HOp (Fin 2)} {ω : ℝ} (hω : ω ≠ 0) (hexp : cexp (I * ω) ≠ 1)
    (hle : LoewnerLe ((1 / 2 : ℂ) • exF ω) f) (v : HVec (Fin 2)) :
    (21 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      (spectralPairing f (incFactor 1 1 ω • v) (incFactor 1 1 ω • v)).re := by
  have hpos := (loewnerLe_iff.mp hle).re_inner_nonneg_right (conjVec (incFactor 1 1 ω • v))
  rw [sub_apply, inner_sub_right] at hpos
  simp only [RCLike.re_to_complex, sub_re] at hpos
  rw [← spectralPairing_def, ← spectralPairing_def] at hpos
  have hex : (spectralPairing ((1 / 2 : ℂ) • exF ω) (incFactor 1 1 ω • v)
      (incFactor 1 1 ω • v)).re = (1 / 2 : ℝ) * (25 - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, spectralPairing_op_smul, exF_def,
      spectralPairing_op_smul, spectralPairing_smul_left,
      spectralPairing_smul_right, spectralPairing_one, inner_self_eq_norm_sq_to_K]
    simp only [← mul_assoc]
    have hmul : (((1 / 2 : ℝ) : ℂ) * ((ω ^ 2 * (25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1) : ℝ) : ℂ) *
        (incFactor 1 1 ω * star (incFactor 1 1 ω)) * (‖v‖ : ℂ) ^ 2).re =
        (1 / 2 : ℝ) * (ω ^ 2 * (25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1)) *
          ‖incFactor 1 1 ω‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [RCLike.star_def, mul_conj, normSq_eq_norm_sq, ← ofReal_pow, ← ofReal_mul, ← ofReal_mul,
        ← ofReal_mul, ofReal_re]
    rw [mul_assoc _ (incFactor 1 1 ω) (star (incFactor 1 1 ω))]
    trans (1 / 2 : ℝ) * (ω ^ 2 * (25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1)) *
      ‖incFactor 1 1 ω‖ ^ 2 * ‖v‖ ^ 2
    · exact hmul
    · rw [norm_sq_incFactor_eq, incWeight_def]; simp only [Nat.cast_one, mul_one, pow_two]
      have hnorm : ‖(1 : ℂ) - cexp (I * ω)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr hexp.symm)
      field_simp [hω, hnorm]
  have hle2 : ‖(1 : ℂ) - cexp (I * ω)‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_one, mul_comm, norm_exp_ofReal_mul_I]; norm_num)
  have h25 : 21 ≤ 25 - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 := by
    nlinarith [norm_nonneg ((1 : ℂ) - cexp (I * ω))]
  have hv2 := mul_le_mul_of_nonneg_right h25 (sq_nonneg ‖v‖)
  linarith

private lemma ex_para_pairing (M : HOp (Fin 2)) (a b : HVec (Fin 2)) :
    (spectralPairing M ((1 / 2 : ℂ) • (a + b)) ((1 / 2 : ℂ) • (a + b))).re +
      (spectralPairing M ((1 / 2 : ℂ) • (a - b)) ((1 / 2 : ℂ) • (a - b))).re =
      (1 / 2 : ℝ) * (spectralPairing M a a).re + (1 / 2 : ℝ) * (spectralPairing M b b).re := by
  have hsum : spectralPairing M (a + b) (a + b) + spectralPairing M (a - b) (a - b) =
      2 * spectralPairing M a a + 2 * spectralPairing M b b := by
    simp only [spectralPairing_add_left, spectralPairing_add_right, spectralPairing_sub_left,
      spectralPairing_sub_right]; ring
  have h12 : ∀ x : HVec (Fin 2), (spectralPairing M ((1 / 2 : ℂ) • x) ((1 / 2 : ℂ) • x)).re =
      (1 / 4 : ℝ) * (spectralPairing M x x).re := fun x ↦ by
    rw [spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc,
      show (1 / 2 : ℂ) * star (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
  rw [h12, h12, ← mul_add, ← add_re, hsum, add_re,
    show ((2 : ℂ) * spectralPairing M a a).re = 2 * (spectralPairing M a a).re by simp,
    show ((2 : ℂ) * spectralPairing M b b).re = 2 * (spectralPairing M b b).re by simp]
  ring

private lemma ex_para_mse (f g : ℝ → HOp (Fin 2)) (h₁ h₂ : ℝ → HVec (Fin 2)) (ω : ℝ) :
    exMSE f g (fun ω ↦ (1 / 2 : ℂ) • (h₁ ω + h₂ ω)) ω +
      (spectralPairing (f ω) ((1 / 2 : ℂ) • (h₁ ω - h₂ ω)) ((1 / 2 : ℂ) • (h₁ ω - h₂ ω)) +
        spectralPairing (g ω) ((I * ω) ^ 1 • ((1 / 2 : ℂ) • (h₁ ω - h₂ ω)))
          ((I * ω) ^ 1 • ((1 / 2 : ℂ) • (h₁ ω - h₂ ω)))).re =
      (1 / 2 : ℝ) * exMSE f g h₁ ω + (1 / 2 : ℝ) * exMSE f g h₂ ω := by
  let u₁ := incFactor 1 1 ω • exE0 - h₁ ω
  let u₂ := incFactor 1 1 ω • exE0 - h₂ ω
  let v₁ := (I * ω) ^ 1 • u₁ - exE0
  let v₂ := (I * ω) ^ 1 • u₂ - exE0
  have hu_add : incFactor 1 1 ω • exE0 - (1 / 2 : ℂ) • (h₁ ω + h₂ ω) = (1 / 2 : ℂ) • (u₁ + u₂) := by
    dsimp [u₁, u₂]; module
  have hu_sub : (1 / 2 : ℂ) • (u₁ - u₂) = -((1 / 2 : ℂ) • (h₁ ω - h₂ ω)) := by
    dsimp [u₁, u₂]; module
  have hv_add : (I * ω) ^ 1 • (incFactor 1 1 ω • exE0 - (1 / 2 : ℂ) • (h₁ ω + h₂ ω)) - exE0 =
      (1 / 2 : ℂ) • (v₁ + v₂) := by
    dsimp [v₁, v₂, u₁, u₂]; module
  have hv_sub : (1 / 2 : ℂ) • (v₁ - v₂) =
      -((I * ω) ^ 1 • ((1 / 2 : ℂ) • (h₁ ω - h₂ ω))) := by
    dsimp [v₁, v₂, u₁, u₂]; module
  have hneg : ∀ (M : HOp (Fin 2)) (x : HVec (Fin 2)),
      spectralPairing M (-x) (-x) = spectralPairing M x x := fun M x ↦ by
    rw [← neg_one_smul ℂ x, spectralPairing_smul_left, spectralPairing_smul_right]; simp
  have hf_p := ex_para_pairing (f ω) u₁ u₂; have hg_p := ex_para_pairing (g ω) v₁ v₂
  rw [hu_sub, hneg] at hf_p; rw [hv_sub, hneg] at hg_p
  dsimp only [exMSE]; simp only [mseIntegrand_def, add_re] at *; rw [hv_add, hu_add]; linarith

private lemma lp_norm_sq_eq (Y : Lp (HVec (Fin 2)) 2 Iocπ) :
    ‖Y‖ ^ 2 = ∫ ω, ‖Y ω‖ ^ 2 ∂Iocπ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) Y, L2.inner_def, ← integral_re (L2.integrable_inner Y Y)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [RCLike.re_to_complex, norm_sq_eq_re_inner (𝕜 := ℂ) (Y ω), RCLike.re_to_complex]

private lemma ex_int_cexp_smul {y : ℝ → HVec (Fin 2)} (hy : Integrable y Iocπ) (l : ℕ) :
    Integrable (fun ω : ℝ ↦ cexp (-I * (ω : ℂ) * l) • y ω) Iocπ := by
  refine hy.norm.mono' ((by fun_prop : Continuous fun ω : ℝ ↦
      cexp (-I * (ω : ℂ) * l)).aestronglyMeasurable.smul hy.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, show -I * (ω : ℂ) * l = ((-(ω * l) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

private lemma ex_minimizer_exists {f g : ℝ → HOp (Fin 2)}
    (hf : f ∈ classDEps_1 1 1 (1 / 2) exF exClassP) (hg : g ∈ classDVU_1 exClassV exClassU exClassQ)
    (hh0_adm : IsPastAdmissible 1 1 exOptH0)
    (hh0_int : IntervalIntegrable (exMSE f g exOptH0) volume (-Real.pi) Real.pi) :
    ∃ hStar : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 hStar ∧
      IntervalIntegrable (exMSE f g hStar) volume (-Real.pi) Real.pi ∧
      ∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
        IntervalIntegrable (exMSE f g h) volume (-Real.pi) Real.pi →
        exDelta f g hStar ≤ exDelta f g h := by
  have : IsFiniteMeasure Iocπ := Real.isFiniteMeasure_restrict_Ioc (-Real.pi) Real.pi
  obtain ⟨hf_pos, hf_wint, _⟩ := mem_classDEps_1_iff.mp hf
  obtain ⟨hg_pos, hg_int, _⟩ := mem_classDVU_1_iff.mp hg
  have hf_aes : AEStronglyMeasurable f Iocπ := by
    have hw_meas : Measurable (fun ω : ℝ ↦ ((incWeight 1 1 ω)⁻¹ : ℂ)) := by
      simp_rw [incWeight_def]; fun_prop
    refine (hw_meas.aestronglyMeasurable.smul (ii_iff_int.mp hf_wint).aestronglyMeasurable).congr
      ?_
    filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
    change (incWeight 1 1 ω : ℂ)⁻¹ • (incWeight 1 1 ω : ℂ) • f ω = f ω
    rw [smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr (incWeight_ne_zero hω hexp)), one_smul]
  have hg_aes : AEStronglyMeasurable g Iocπ := (ii_iff_int.mp hg_int).aestronglyMeasurable
  have hf_lw := loewnerLe_of_mem_classDEps_1 (by norm_num) hf
  have hgood : ∀ᵐ ω ∂Iocπ, (f ω).IsPositive ∧ (g ω).IsPositive ∧
      LoewnerLe ((1 / 2 : ℂ) • exF ω) (f ω) ∧ ω ≠ 0 ∧ cexp (I * ω) ≠ 1 := by
    filter_upwards [hf_pos, hg_pos, hf_lw, ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos]
      with ω hfω hgω hlw ⟨hω, hexp⟩
    exact ⟨hfω.1, hgω.1, by norm_num at hlw; exact hlw, hω, by simpa using hexp⟩
  have h_mse_nn : ∀ h, ∀ᵐ ω ∂Iocπ, 0 ≤ exMSE f g h ω := fun h ↦ hgood.mono fun _ hω ↦ by
    dsimp only [exMSE]; rw [mseIntegrand_def, add_re]
    exact add_nonneg (spectralPairing_nonneg_of_isPositive hω.1 _)
      (spectralPairing_nonneg_of_isPositive hω.2.1 _)
  have h_delta_nn : ∀ h, 0 ≤ exDelta f g h := fun h ↦ by
    dsimp only [exDelta]; rw [predictionMSE_def, intervalIntegral.integral_of_le neg_pi_le_pi]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg_of_ae (h_mse_nn h))
  let Hfg : (ℝ → HVec (Fin 2)) → Prop := fun h ↦
    IsPastAdmissible 1 1 h ∧ IntervalIntegrable (exMSE f g h) volume (-Real.pi) Real.pi
  let S : Set ℝ := (fun h ↦ exDelta f g h) '' {h | Hfg h}
  have hS_ne : S.Nonempty := ⟨_, exOptH0, ⟨hh0_adm, hh0_int⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨h, _, rfl⟩; exact h_delta_nn h⟩
  let m : ℝ := sInf S
  have hm_nn : 0 ≤ m := le_csInf hS_ne (by rintro _ ⟨h, _, rfl⟩; exact h_delta_nn h)
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  let hseq : ℕ → ℝ → HVec (Fin 2) := fun n ↦ Classical.choose (hu_mem n)
  have hh_mem : ∀ n, Hfg (hseq n) := fun n ↦ (Classical.choose_spec (hu_mem n)).1
  have hh_eq : ∀ n, exDelta f g (hseq n) = u n := fun n ↦ (Classical.choose_spec (hu_mem n)).2
  have h_aes_of_ii : ∀ h : ℝ → HVec (Fin 2),
      IntervalIntegrable (fun ω ↦ (incFactor 1 1 ω)⁻¹ • h ω) volume (-Real.pi) Real.pi →
      AEStronglyMeasurable h Iocπ := fun h hii ↦ by
    refine (ex_incFactor_meas.aestronglyMeasurable.smul
      (ii_iff_int.mp hii).aestronglyMeasurable).congr ?_
    filter_upwards [hgood] with ω ⟨_, _, _, hω, hexp⟩
    simp [smul_smul, mul_inv_cancel₀ (ex_incFactor_ne_zero hω hexp)]
  have h_mid : ∀ h₁ h₂, Hfg h₁ → Hfg h₂ → Hfg (fun ω ↦ (1 / 2 : ℂ) • (h₁ ω + h₂ ω)) := by
    rintro h₁ h₂ ⟨h1_adm, h1_mse⟩ ⟨h2_adm, h2_mse⟩
    obtain ⟨h1_ii, h1_eq⟩ := (isPastAdmissible_iff 1 1 h₁).mp h1_adm
    obtain ⟨h2_ii, h2_eq⟩ := (isPastAdmissible_iff 1 1 h₂).mp h2_adm
    have h_avg_ii : IntervalIntegrable (fun ω ↦ (incFactor 1 1 ω)⁻¹ •
        ((1 / 2 : ℂ) • (h₁ ω + h₂ ω))) volume (-Real.pi) Real.pi := by
      have hrew : (fun ω ↦ (incFactor 1 1 ω)⁻¹ • ((1 / 2 : ℂ) • (h₁ ω + h₂ ω))) =
          fun ω ↦ (1 / 2 : ℂ) • ((incFactor 1 1 ω)⁻¹ • h₁ ω + (incFactor 1 1 ω)⁻¹ • h₂ ω) := by
        ext ω; simp only [smul_add, smul_smul]; ring_nf
      rw [hrew]; exact (h1_ii.add h2_ii).smul (1 / 2 : ℂ)
    have h_ci : ∀ (h : ℝ → HVec (Fin 2)) (l : ℕ), IntervalIntegrable
        (fun ω ↦ (incFactor 1 1 ω)⁻¹ • h ω) volume (-Real.pi) Real.pi → IntervalIntegrable
        (fun ω : ℝ ↦ (cexp (-I * (ω : ℂ) * l) * (incFactor 1 1 ω)⁻¹) • h ω)
        volume (-Real.pi) Real.pi := fun h l hii ↦ by
      rw [ii_iff_int]; refine (ex_int_cexp_smul (ii_iff_int.mp hii) l).congr ?_
      exact Eventually.of_forall fun ω ↦ by simp [mul_smul]
    have h_avg_eq : ∀ l : ℕ, ∫ ω in (-Real.pi)..Real.pi, (cexp (-I * (ω : ℂ) * l) *
        (incFactor 1 1 ω)⁻¹) • ((1 / 2 : ℂ) • (h₁ ω + h₂ ω)) = 0 := fun l ↦ by
      have hrew : (fun ω : ℝ ↦ (cexp (-I * (ω : ℂ) * l) * (incFactor 1 1 ω)⁻¹) •
            ((1 / 2 : ℂ) • (h₁ ω + h₂ ω))) = fun ω : ℝ ↦ (1 / 2 : ℂ) •
            ((cexp (-I * (ω : ℂ) * l) * (incFactor 1 1 ω)⁻¹) • h₁ ω +
              (cexp (-I * (ω : ℂ) * l) * (incFactor 1 1 ω)⁻¹) • h₂ ω) := by
        ext ω; simp only [smul_add, smul_smul]; ring_nf
      rw [hrew, intervalIntegral.integral_smul, intervalIntegral.integral_add
        (h_ci h₁ l h1_ii) (h_ci h₂ l h2_ii), h1_eq l, h2_eq l, add_zero, smul_zero]
    have hh_aes : AEStronglyMeasurable (fun ω ↦ (1 / 2 : ℂ) • (h₁ ω + h₂ ω)) Iocπ :=
      ((h_aes_of_ii h₁ h1_ii).add (h_aes_of_ii h₂ h2_ii)).const_smul (1 / 2 : ℂ)
    have h_avg_mse : IntervalIntegrable (exMSE f g fun ω ↦ (1 / 2 : ℂ) • (h₁ ω + h₂ ω))
        volume (-Real.pi) Real.pi := by
      rw [ii_iff_int]
      refine (((ii_iff_int.mp h1_mse).const_mul (1 / 2)).add
        ((ii_iff_int.mp h2_mse).const_mul (1 / 2))).mono' (ex_mse_aes hf_aes hg_aes hh_aes) ?_
      filter_upwards [hgood, h_mse_nn (fun ω ↦ (1 / 2 : ℂ) • (h₁ ω + h₂ ω))] with ω hω hnn
      have hp := ex_para_mse f g h₁ h₂ ω
      rw [add_re] at hp
      have hsp1 := spectralPairing_nonneg_of_isPositive hω.1 ((1 / 2 : ℂ) • (h₁ ω - h₂ ω))
      have hsp2 := spectralPairing_nonneg_of_isPositive hω.2.1
        ((I * ω) ^ 1 • ((1 / 2 : ℂ) • (h₁ ω - h₂ ω)))
      change ‖exMSE f g (fun ω ↦ (1 / 2 : ℂ) • (h₁ ω + h₂ ω)) ω‖ ≤
        (1 / 2 : ℝ) * exMSE f g h₁ ω + (1 / 2 : ℝ) * exMSE f g h₂ ω
      rw [Real.norm_of_nonneg hnn]; linarith
    exact ⟨(isPastAdmissible_iff 1 1 _).mpr ⟨h_avg_ii, h_avg_eq⟩, h_avg_mse⟩
  let yseq : ℕ → ℝ → HVec (Fin 2) := fun n ω ↦ (incFactor 1 1 ω)⁻¹ • hseq n ω
  have hy_aes : ∀ n, AEStronglyMeasurable (yseq n) Iocπ := fun n ↦
    (ii_iff_int.mp ((isPastAdmissible_iff 1 1 _).mp (hh_mem n).1).1).aestronglyMeasurable
  have hy_memLp : ∀ n, MemLp (yseq n) 2 Iocπ := fun n ↦ by
    have hz_aes : AEStronglyMeasurable (fun ω ↦ exE0 - yseq n ω) Iocπ :=
      aestronglyMeasurable_const.sub (hy_aes n)
    have hz_sq : Integrable (fun ω ↦ ‖exE0 - yseq n ω‖ ^ 2) Iocπ := by
      refine ((ii_iff_int.mp (hh_mem n).2).const_mul (2 / 21)).mono' (hz_aes.norm.pow 2) ?_
      filter_upwards [hgood] with ω hω
      have hfac : incFactor 1 1 ω • (exE0 - yseq n ω) = incFactor 1 1 ω • exE0 - hseq n ω := by
        simp [yseq, smul_sub, smul_smul,
          mul_inv_cancel₀ (ex_incFactor_ne_zero hω.2.2.2.1 hω.2.2.2.2)]
      have hcoe := ex_coercive_pt hω.2.2.2.1 hω.2.2.2.2 hω.2.2.1 (exE0 - yseq n ω)
      rw [hfac] at hcoe
      have hg_nn := spectralPairing_nonneg_of_isPositive hω.2.1
        ((I * ω) ^ 1 • (incFactor 1 1 ω • exE0 - hseq n ω) - exE0)
      dsimp only [exMSE]; rw [mseIntegrand_def, add_re, Real.norm_of_nonneg (sq_nonneg _)]; linarith
    have hz_mem := (memLp_two_iff_integrable_sq_norm hz_aes).mpr hz_sq
    exact ((memLp_const exE0).sub hz_mem).ae_eq (Eventually.of_forall fun ω ↦ sub_sub_cancel _ _)
  let Yseq : ℕ → Lp (HVec (Fin 2)) 2 Iocπ := fun n ↦ (hy_memLp n).toLp (yseq n)
  have h_mse_int_u : ∀ n, ∫ ω, exMSE f g (hseq n) ω ∂Iocπ = 2 * Real.pi * u n := fun n ↦ by
    have h := hh_eq n
    dsimp only [exDelta] at h
    rw [predictionMSE_def, intervalIntegral.integral_of_le neg_pi_le_pi] at h
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [← h]; field_simp [h2pi]
  have h_cauchy : CauchySeq Yseq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hdel : 0 < 21 / (16 * Real.pi) * ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend (21 / (16 * Real.pi) * ε ^ 2) hdel
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    let h_avg := fun ω ↦ (1 / 2 : ℂ) • (hseq n ω + hseq k ω)
    have havg_mem := h_mid (hseq n) (hseq k) (hh_mem n) (hh_mem k)
    have hm_le : 2 * Real.pi * m ≤ ∫ ω, exMSE f g h_avg ω ∂Iocπ := by
      have hm1 : m ≤ exDelta f g h_avg := csInf_le hS_bdd ⟨h_avg, havg_mem, rfl⟩
      dsimp only [exDelta] at hm1
      rw [predictionMSE_def, intervalIntegral.integral_of_le neg_pi_le_pi] at hm1
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      calc 2 * Real.pi * m ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ ω, exMSE f g h_avg ω ∂Iocπ) :=
          mul_le_mul_of_nonneg_left hm1 h2pi.le
        _ = ∫ ω, exMSE f g h_avg ω ∂Iocπ := by field_simp [h2pi.ne']
    have h_diff_sq : Integrable (fun ω ↦ ‖yseq n ω - yseq k ω‖ ^ 2) Iocπ :=
      (memLp_two_iff_integrable_sq_norm ((hy_aes n).sub (hy_aes k))).mp
        ((hy_memLp n).sub (hy_memLp k))
    have h_pt_ineq : (fun ω ↦ exMSE f g h_avg ω + (21 / 8 : ℝ) * ‖yseq n ω - yseq k ω‖ ^ 2) ≤ᵐ[Iocπ]
        fun ω ↦ (1 / 2 : ℝ) * exMSE f g (hseq n) ω + (1 / 2 : ℝ) * exMSE f g (hseq k) ω := by
      filter_upwards [hgood] with ω hω
      have hfac : (1 / 2 : ℂ) • (hseq n ω - hseq k ω) =
          incFactor 1 1 ω • ((1 / 2 : ℂ) • (yseq n ω - yseq k ω)) := by
        simp only [yseq, smul_sub, smul_smul]
        rw [mul_left_comm, mul_inv_cancel₀ (ex_incFactor_ne_zero hω.2.2.2.1 hω.2.2.2.2), mul_one]
      have hcoe := ex_coercive_pt hω.2.2.2.1 hω.2.2.2.2 hω.2.2.1
        ((1 / 2 : ℂ) • (yseq n ω - yseq k ω))
      rw [← hfac, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_pow] at hcoe
      have hg_nn := spectralPairing_nonneg_of_isPositive hω.2.1
        ((I * ω) ^ 1 • ((1 / 2 : ℂ) • (hseq n ω - hseq k ω)))
      have hp := ex_para_mse f g (hseq n) (hseq k) ω
      rw [add_re] at hp; linarith
    have h_int_ineq := integral_mono_ae ((ii_iff_int.mp havg_mem.2).add (h_diff_sq.const_mul _))
      (((ii_iff_int.mp (hh_mem n).2).const_mul _).add ((ii_iff_int.mp (hh_mem k).2).const_mul _))
      h_pt_ineq
    have h_lhs_eq : ∫ ω, (exMSE f g (fun ω ↦ (1 / 2 : ℂ) • (hseq n ω + hseq k ω)) +
          fun ω ↦ (21 / 8 : ℝ) * ‖yseq n ω - yseq k ω‖ ^ 2) ω ∂Iocπ =
        ∫ ω, exMSE f g h_avg ω ∂Iocπ + (21 / 8 : ℝ) * ∫ ω, ‖yseq n ω - yseq k ω‖ ^ 2 ∂Iocπ := by
      simpa [h_avg, integral_const_mul] using
        integral_add (ii_iff_int.mp havg_mem.2) (h_diff_sq.const_mul _)
    have h_rhs_eq : ∫ ω, ((fun ω ↦ (1 / 2 : ℝ) * exMSE f g (hseq n) ω) +
          fun ω ↦ (1 / 2 : ℝ) * exMSE f g (hseq k) ω) ω ∂Iocπ =
        (1 / 2 : ℝ) * ∫ ω, exMSE f g (hseq n) ω ∂Iocπ +
          (1 / 2 : ℝ) * ∫ ω, exMSE f g (hseq k) ω ∂Iocπ := by
      simpa [integral_const_mul] using integral_add
        ((ii_iff_int.mp (hh_mem n).2).const_mul _) ((ii_iff_int.mp (hh_mem k).2).const_mul _)
    rw [h_lhs_eq, h_rhs_eq, h_mse_int_u n, h_mse_int_u k] at h_int_ineq
    have hY_norm : ‖Yseq n - Yseq k‖ ^ 2 = ∫ ω, ‖yseq n ω - yseq k ω‖ ^ 2 ∂Iocπ := by
      rw [lp_norm_sq_eq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Yseq n) (Yseq k), (hy_memLp n).coeFn_toLp,
        (hy_memLp k).coeFn_toLp] with ω hsub hn' hk'
      rw [hsub, Pi.sub_apply, hn', hk']
    have hun := (Real.dist_eq _ _ ▸ hN n hn); have huk := (Real.dist_eq _ _ ▸ hN k hk)
    have h_lt_sq : ‖Yseq n - Yseq k‖ ^ 2 < ε ^ 2 := by
      rw [hY_norm]
      have h1 : (21 / 8 : ℝ) * ∫ ω, ‖yseq n ω - yseq k ω‖ ^ 2 ∂Iocπ ≤
          Real.pi * ((u n - m) + (u k - m)) := by linarith
      have h2 : Real.pi * ((u n - m) + (u k - m)) < Real.pi * (2 * (21 / (16 * Real.pi) *
          ε ^ 2)) :=
        mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hun).2, (abs_lt.mp huk).2]) Real.pi_pos
      have h3 : Real.pi * (2 * (21 / (16 * Real.pi) * ε ^ 2)) = (21 / 8 : ℝ) * ε ^ 2 := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
    rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp h_lt_sq
  obtain ⟨Ylim, hY_tend⟩ := cauchySeq_tendsto_of_complete h_cauchy
  let ylim : ℝ → HVec (Fin 2) := (Ylim : ℝ → HVec (Fin 2))
  let hlim : ℝ → HVec (Fin 2) := fun ω ↦ incFactor 1 1 ω • ylim ω
  have hlim_y : (fun ω ↦ (incFactor 1 1 ω)⁻¹ • hlim ω) =ᵐ[Iocπ] ylim := by
    filter_upwards [hgood] with ω ⟨_, _, _, hω, hexp⟩
    simp [hlim, smul_smul, inv_mul_cancel₀ (ex_incFactor_ne_zero hω hexp)]
  have hlim_int : Integrable ylim Iocπ := (Lp.memLp Ylim).integrable one_le_two
  have hlim_ii : IntervalIntegrable (fun ω ↦ (incFactor 1 1 ω)⁻¹ • hlim ω)
      volume (-Real.pi) Real.pi := ii_iff_int.mpr (hlim_int.congr hlim_y.symm)
  have hlim_eq : ∀ l : ℕ, ∫ ω in (-Real.pi)..Real.pi,
      (cexp (-I * ω * l) * (incFactor 1 1 ω)⁻¹) • hlim ω = 0 := fun l ↦ by
    have hcexp_int := ex_int_cexp_smul hlim_int l
    have hcongr_lim : ∫ ω in (-Real.pi)..Real.pi, (cexp (-I * (ω : ℂ) * l) *
        (incFactor 1 1 ω)⁻¹) • hlim ω = ∫ ω, cexp (-I * (ω : ℂ) * l) • ylim ω ∂Iocπ := by
      rw [intervalIntegral.integral_of_le neg_pi_le_pi]; refine integral_congr_ae ?_
      filter_upwards [hlim_y] with ω hω
      rw [mul_smul, hω]
    rw [hcongr_lim]; refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]; let r : ℝ := ε / (2 * Real.pi); have hr : 0 < r := div_pos hε (by positivity)
    have hY_sq : Tendsto (fun n ↦ ‖Yseq n - Ylim‖ ^ 2 / (2 * r)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ‖Yseq n - Ylim‖) atTop (𝓝 0) := by
        simpa [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hY_tend
      simpa using (h0.pow 2).div_const (2 * r)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hY_sq (ε / 2) (half_pos hε)
    have hn_lt : ‖Yseq n - Ylim‖ ^ 2 / (2 * r) < ε / 2 := by
      have := hn n le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))] at this
    have hyn_int :=
      ex_int_cexp_smul (ii_iff_int.mp ((isPastAdmissible_iff 1 1 _).mp (hh_mem n).1).1) l
    have hyn_0 : ∫ ω, cexp (-I * (ω : ℂ) * l) • yseq n ω ∂Iocπ = 0 := by
      have h := ((isPastAdmissible_iff 1 1 _).mp (hh_mem n).1).2 l
      rw [intervalIntegral.integral_of_le neg_pi_le_pi] at h; simpa [mul_smul, yseq] using h
    have hdiff_int : Integrable (fun ω ↦ ‖yseq n ω - ylim ω‖) Iocπ :=
      ((ii_iff_int.mp ((isPastAdmissible_iff 1 1 _).mp (hh_mem n).1).1).sub hlim_int).norm
    have h_l1 : ∫ ω, ‖yseq n ω - ylim ω‖ ∂Iocπ ≤
        (2 * Real.pi) * (r / 2) + ‖Yseq n - Ylim‖ ^ 2 / (2 * r) := by
      have h2_int : Integrable (fun ω ↦ ‖yseq n ω - ylim ω‖ ^ 2) Iocπ :=
        (memLp_two_iff_integrable_sq_norm ((hy_aes n).sub
          (Lp.memLp Ylim).aestronglyMeasurable)).mp ((hy_memLp n).sub (Lp.memLp Ylim))
      have h_le : ∫ ω, ‖yseq n ω - ylim ω‖ ∂Iocπ ≤
          ∫ ω, (r / 2 + ‖yseq n ω - ylim ω‖ ^ 2 / (2 * r)) ∂Iocπ := by
        refine integral_mono hdiff_int ((integrable_const _).add (h2_int.div_const _)) fun ω ↦ ?_
        have h0 := sq_nonneg (‖yseq n ω - ylim ω‖ - r)
        have hr0 : (0 : ℝ) < 2 * r := by positivity
        have h1 : (2 * r) * ‖yseq n ω - ylim ω‖ ≤
            (2 * r) * (r / 2 + ‖yseq n ω - ylim ω‖ ^ 2 / (2 * r)) := by
          rw [mul_add, show 2 * r * (r / 2) = r ^ 2 by ring, mul_div_cancel₀ _ hr0.ne']
          nlinarith
        exact le_of_mul_le_mul_left h1 hr0
      have h_norm_sub : ∫ ω, ‖yseq n ω - ylim ω‖ ^ 2 ∂Iocπ = ‖Yseq n - Ylim‖ ^ 2 := by
        rw [lp_norm_sq_eq]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Yseq n) Ylim, (hy_memLp n).coeFn_toLp] with ω hsub hn'
        rw [hsub, Pi.sub_apply, hn']
      have h_const : ∫ _ : ℝ, r / 2 ∂Iocπ = (2 * Real.pi) * (r / 2) := by
        rw [← intervalIntegral.integral_of_le neg_pi_le_pi, intervalIntegral.integral_const,
          sub_neg_eq_add, two_mul, smul_eq_mul]
      rw [integral_add (integrable_const _) (h2_int.div_const _), h_const, integral_div,
        h_norm_sub] at h_le
      exact h_le
    calc ‖∫ ω, cexp (-I * (ω : ℂ) * l) • ylim ω ∂Iocπ‖
        = ‖∫ ω, (cexp (-I * (ω : ℂ) * l) • yseq n ω - cexp (-I * (ω : ℂ) * l) • ylim ω)
            ∂Iocπ‖ := by rw [integral_sub hyn_int hcexp_int, hyn_0, zero_sub, norm_neg]
      _ ≤ ∫ ω, ‖cexp (-I * (ω : ℂ) * l) • yseq n ω - cexp (-I * (ω : ℂ) * l) • ylim ω‖ ∂Iocπ :=
          norm_integral_le_integral_norm _
      _ = ∫ ω, ‖yseq n ω - ylim ω‖ ∂Iocπ := integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [← smul_sub, norm_smul,
            show -I * (ω : ℂ) * l = ((-(ω * l) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, one_mul])
      _ ≤ (2 * Real.pi) * (r / 2) + ‖Yseq n - Ylim‖ ^ 2 / (2 * r) := h_l1
      _ ≤ ε := by
          have hr_eq : (2 * Real.pi) * (r / 2) = ε / 2 := by
            dsimp [r]; field_simp [Real.pi_ne_zero]
          linarith
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hY_tend).exists_seq_tendsto_ae
  have h_ae_sub : ∀ᵐ ω ∂Iocπ, Tendsto (fun i ↦ hseq (ns i) ω) atTop (𝓝 (hlim ω)) := by
    have hall_eq : ∀ᵐ ω ∂Iocπ, ∀ i, (Yseq (ns i) : ℝ → HVec (Fin 2)) ω = yseq (ns i) ω :=
      ae_all_iff.mpr fun i ↦ (hy_memLp (ns i)).coeFn_toLp
    filter_upwards [hns_ae, hall_eq, hgood] with ω hω heq ⟨_, _, _, hω0, hexp⟩
    exact (tendsto_const_nhds.smul (hω.congr fun i ↦ heq i)).congr fun i ↦ by
      simp [yseq, smul_smul, mul_inv_cancel₀ (ex_incFactor_ne_zero hω0 hexp)]
  have h_mse_tend : ∀ᵐ ω ∂Iocπ, Tendsto (fun i ↦ exMSE f g (hseq (ns i)) ω) atTop
      (𝓝 (exMSE f g hlim ω)) := by
    filter_upwards [h_ae_sub] with ω hω
    let Φ : HVec (Fin 2) → ℝ := fun x ↦
      (spectralPairing (f ω) (incFactor 1 1 ω • exB ω - x) (incFactor 1 1 ω • exB ω - x)).re +
      (spectralPairing (g ω) ((I * (ω : ℂ)) ^ 1 • (incFactor 1 1 ω • exB ω - x) - exB ω)
        ((I * (ω : ℂ)) ^ 1 • (incFactor 1 1 ω • exB ω - x) - exB ω)).re
    have hΦ : Continuous Φ :=
      (ex_cont_sp.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).add
        (ex_cont_sp.comp (continuous_const.prodMk (((continuous_const.sub continuous_id).const_smul
          ((I * (ω : ℂ)) ^ 1)).sub continuous_const)))
    have hcomp : Tendsto (fun i ↦ Φ (hseq (ns i) ω)) atTop (𝓝 (Φ (hlim ω))) :=
      hΦ.continuousAt.tendsto.comp hω
    simpa only [Φ, exMSE, mseIntegrand_def, add_re] using hcomp
  have hmse_lim_aes : AEStronglyMeasurable (exMSE f g hlim) Iocπ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun i ↦
      (ii_iff_int.mp (hh_mem (ns i)).2).aestronglyMeasurable) h_mse_tend
  let F : ℕ → ℝ → ENNReal := fun i ω ↦ ENNReal.ofReal (exMSE f g (hseq (ns i)) ω)
  have hF_meas : ∀ i, AEMeasurable (F i) Iocπ := fun i ↦
    (ii_iff_int.mp (hh_mem (ns i)).2).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF_liminf : (fun ω ↦ ENNReal.ofReal (exMSE f g hlim ω)) =ᵐ[Iocπ]
      fun ω ↦ Filter.liminf (fun i ↦ F i ω) atTop :=
    h_mse_tend.mono fun _ hω ↦ (ENNReal.tendsto_ofReal hω).liminf_eq.symm
  have hF_lint : ∀ i, ∫⁻ ω, F i ω ∂Iocπ = ENNReal.ofReal (2 * Real.pi * u (ns i)) := fun i ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (ii_iff_int.mp (hh_mem (ns i)).2) (h_mse_nn _),
      h_mse_int_u (ns i)]
  have h_liminf_rhs : Filter.liminf (fun i ↦ ∫⁻ ω, F i ω ∂Iocπ) atTop =
      ENNReal.ofReal (2 * Real.pi * m) := by
    simp_rw [hF_lint]
    exact (ENNReal.tendsto_ofReal
      (tendsto_const_nhds.mul (hu_tend.comp hns_mono.tendsto_atTop))).liminf_eq
  have h_fatou : ∫⁻ ω, ENNReal.ofReal (exMSE f g hlim ω) ∂Iocπ ≤
      ENNReal.ofReal (2 * Real.pi * m) := by
    rw [lintegral_congr_ae hF_liminf, ← h_liminf_rhs]; exact lintegral_liminf_le' hF_meas
  have hlim_mse_ii : IntervalIntegrable (exMSE f g hlim) volume (-Real.pi) Real.pi := by
    rw [ii_iff_int]; refine ⟨hmse_lim_aes, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [lintegral_congr_ae ((h_mse_nn hlim).mono fun _ h ↦ by rw [Real.norm_of_nonneg h])]
    exact h_fatou.trans_lt ENNReal.ofReal_lt_top
  have hlim_le : exDelta f g hlim ≤ m := by
    dsimp only [exDelta]
    rw [predictionMSE_def, intervalIntegral.integral_of_le neg_pi_le_pi,
      integral_eq_lintegral_of_nonneg_ae (h_mse_nn hlim) hmse_lim_aes]
    have hto := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hm_nn) h_fatou
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc (2 * Real.pi)⁻¹ * (∫⁻ ω, ENNReal.ofReal (exMSE f g hlim ω) ∂Iocπ).toReal ≤
          (2 * Real.pi)⁻¹ * (2 * Real.pi * m) :=
        mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr (by positivity))
      _ = m := by field_simp [h2pi]
  exact ⟨hlim, (isPastAdmissible_iff 1 1 hlim).mpr ⟨hlim_ii, hlim_eq⟩, hlim_mse_ii,
    fun h hh_adm hh_ii ↦ hlim_le.trans (csInf_le hS_bdd ⟨h, ⟨hh_adm, hh_ii⟩, rfl⟩)⟩

/-- Non-degenerate joint-satisfiability minimax witness on `HVec (Fin 2)` (`d = 1`, `τ = 1`)
for `classDEps_1 ×ˢ classDVU_1`, certifying saddle-point optimality, minimax robustness,
positive prediction error `24`, and genuine least favorability via a pointwise MSE-minimizing
assignment `hOpt`. -/
theorem witness_DEps_DVU_saddlePoint_minimaxRobust :
    let B : ℝ → HVec (Fin 2) := fun _ ↦ exE0
    let A : ℝ → HVec (Fin 2) := fun _ ↦ exE0
    let Dset := classDEps_1 1 1 (1 / 2) exF exClassP ×ˢ classDVU_1 exClassV exClassU exClassQ
    let Hset := admissibleCharSet 1 1 B A Dset
    let Δ := fun (h : ℝ → HVec (Fin 2)) (fg : (ℝ → HOp (Fin 2)) × (ℝ → HOp (Fin 2))) ↦
      predictionMSE 1 1 fg.1 fg.2 B A h
    (exF, exG) ∈ Dset ∧ exOptH0 ∈ Hset ∧ IsSaddlePointOn Hset Dset Δ exOptH0 (exF, exG) ∧
      IsMinimaxRobust Δ Hset Dset exOptH0 ∧ Δ exOptH0 (exF, exG) = 24 ∧
      ∃ hOpt : (ℝ → HOp (Fin 2)) × (ℝ → HOp (Fin 2)) → ℝ → HVec (Fin 2),
        hOpt (exF, exG) = exOptH0 ∧
        (∀ fg ∈ Dset, IsPastAdmissible 1 1 (hOpt fg) ∧
          IntervalIntegrable (mseIntegrand 1 1 fg.1 fg.2 B A (hOpt fg)) volume (-Real.pi) Real.pi ∧
          ∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
            IntervalIntegrable (mseIntegrand 1 1 fg.1 fg.2 B A h) volume (-Real.pi) Real.pi →
            Δ (hOpt fg) fg ≤ Δ h fg) ∧
        IsLeastFavorable Δ hOpt Dset (exF, exG) := by
  classical
  intro B A Dset Hset Δ
  have hfg0 : (exF, exG) ∈ Dset := ⟨exF_mem_DEps_1, exG_mem_DVU_1⟩
  obtain ⟨_, hh0_adm_star, hmin_star, hmse_24_star⟩ := witness_optimality_and_mse
  have hh0_adm : IsPastAdmissible 1 1 exOptH0 := by rwa [exOptH0_eq_hStar]
  have hmin_ex : ∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
      IntervalIntegrable (exMSE exF exG h) volume (-Real.pi) Real.pi →
      Δ exOptH0 (exF, exG) ≤ Δ h (exF, exG) := by
    intro h hh hii; rw [exOptH0_eq_hStar]; exact hmin_star h hh hii
  have hmse_24 : Δ exOptH0 (exF, exG) = 24 := by rw [exOptH0_eq_hStar]; exact hmse_24_star
  have hh0_eq : exOptH0 = optimalSpectralChar 1 1 exG exPInv exB
      (fun ω ↦ (1 - cexp (I * ω)) • exE0) (trigSeries exC0Seq) := by
    rw [exOptH0_def]; rfl
  have hf_int : ∀ f ∈ classDEps_1 1 1 (1 / 2) exF exClassP,
      IntervalIntegrable (fun ω ↦ incWeight 1 1 ω *
        (spectralPairing (f ω) (unfactoredUF 1 1 exG exPInv (fun ω ↦ (1 - cexp (I * ω)) • exE0)
          (trigSeries exC0Seq) ω) (unfactoredUF 1 1 exG exPInv (fun ω ↦ (1 - cexp (I * ω)) •
          exE0) (trigSeries exC0Seq) ω)).re) volume (-Real.pi) Real.pi := fun f hf ↦ by
    have hf_pos := (mem_classDEps_1_iff.mp hf).1
    refine (linearErrorF_const_of_mem_classDEps_1 exE0 hf).1.congr_ae ?_
    rw [Set.uIoc_of_le neg_pi_le_pi]
    filter_upwards [hf_pos, exUF_ae] with ω hfp huf
    rw [huf, spectralPairing_eq_opInner_rankOne_conjVec exE0 hfp.1.isSelfAdjoint]
  have hg_int : ∀ g ∈ classDVU_1 exClassV exClassU exClassQ,
      IntervalIntegrable (fun ω ↦
        (spectralPairing (g ω) (unfactoredUG 1 1 exF exPInv exB (trigSeries exC0Seq) ω)
          (unfactoredUG 1 1 exF exPInv exB (trigSeries exC0Seq) ω)).re)
        volume (-Real.pi) Real.pi := fun g hg ↦ by
    have hg_pos := (mem_classDVU_1_iff.mp hg).1
    refine (linearErrorG_const_of_mem_classDVU_1 exE0 hg).1.congr_ae ?_
    rw [Set.uIoc_of_le neg_pi_le_pi]
    filter_upwards [hg_pos, exRg_ae] with ω hgp hrg
    rw [spectralPairing_eq_opInner_rankOne_conjVec _ hgp.1.isSelfAdjoint, hrg]
  have hf_int' : ∀ f ∈ classDEps_1 1 1 (1 / 2) exF exClassP,
      IntervalIntegrable (fun ω ↦ incWeight 1 1 ω * (spectralPairing (f ω)
        (((incWeight 1 1 ω)⁻¹ : ℂ) • transposeOp (exPInv ω)
          (cFRes exG (fun ω ↦ (1 - cexp (I * ω)) • exE0) (trigSeries exC0Seq) ω))
        (((incWeight 1 1 ω)⁻¹ : ℂ) • transposeOp (exPInv ω)
          (cFRes exG (fun ω ↦ (1 - cexp (I * ω)) • exE0) (trigSeries exC0Seq) ω))).re)
        volume (-Real.pi) Real.pi := fun f hf ↦ by
    simpa only [← unfactoredUF_def] using hf_int f hf
  have hg_int' : ∀ g ∈ classDVU_1 exClassV exClassU exClassQ,
      IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
        (((incWeight 1 1 ω)⁻¹ : ℂ) • transposeOp (exPInv ω)
          (cGRes 1 1 exF A (trigSeries exC0Seq) ω))
        (((incWeight 1 1 ω)⁻¹ : ℂ) • transposeOp (exPInv ω)
          (cGRes 1 1 exF A (trigSeries exC0Seq) ω))).re)
        volume (-Real.pi) Real.pi := fun g hg ↦ by
    simpa only [← unfactoredUG_def] using hg_int g hg
  have hA_ae : ∀ᵐ ω : ℝ ∂Iocπ,
      (1 - cexp (I * (ω : ℂ))) • exE0 = (1 - cexp (I * (ω : ℂ) * (1 : ℕ))) ^ 1 • A ω :=
    Eventually.of_forall fun ω ↦ by simp [A]
  have hh0_mse : ∀ fg ∈ Dset,
      IntervalIntegrable (exMSE fg.1 fg.2 exOptH0) volume (-Real.pi) Real.pi :=
    fun ⟨f, g⟩ ⟨hf, hg⟩ ↦ by
      rw [hh0_eq]
      exact intervalIntegrable_mseIntegrand_optimal_of_linearError Nat.one_pos exCombR_ae hA_ae
        (hf_int' f hf) (hg_int' g hg)
  have hh0_Hset : exOptH0 ∈ Hset := (mem_admissibleCharSet_iff).mpr ⟨hh0_adm, hh0_mse⟩
  have hmin_Hset : ∀ h ∈ Hset, Δ exOptH0 (exF, exG) ≤ Δ h (exF, exG) := fun h hh ↦ by
    rw [mem_admissibleCharSet_iff] at hh; exact hmin_ex h hh.1 (hh.2 (exF, exG) hfg0)
  have hmax : ∀ fg ∈ Dset, Δ exOptH0 fg ≤ Δ exOptH0 (exF, exG) := by
    rintro ⟨f, g⟩ ⟨hf, hg⟩; dsimp only [Δ]
    rw [hh0_eq,
      predictionMSE_optimal_eq_linearError_add Nat.one_pos exCombR_ae hA_ae (hf_int' f hf)
        (hg_int' g hg),
      predictionMSE_optimal_eq_linearError_add Nat.one_pos exCombR_ae hA_ae
        (hf_int' exF exF_mem_DEps_1) (hg_int' exG exG_mem_DVU_1)]
    simp only [← unfactoredUF_def, ← unfactoredUG_def]
    have hf_le := optimality_DEps_1 (d := 1) (τ := 1) (ε := 1 / 2) (by norm_num)
      exF_mem_DEps_1 hf (hf_int exF exF_mem_DEps_1) (hf_int f hf)
      (exUF_ae.mono fun ω hω ↦ by rw [hω, add_zero])
      (Eventually.of_forall fun _ ↦ by rw [neg_zero]; exact ContinuousLinearMap.isPositive_zero)
      (Eventually.of_forall fun _ ↦ by simp)
    have hTr_V : ∀ᵐ ω ∂Iocπ, HasFiniteTrace (exClassV ω) :=
      Eventually.of_forall fun _ ↦ hasFiniteTrace_of_finite _
    have hTr_U : ∀ᵐ ω ∂Iocπ, HasFiniteTrace (exClassU ω) :=
      Eventually.of_forall fun _ ↦ hasFiniteTrace_of_finite _
    have hg_le := optimality_DVU_1 (V := exClassV) (U := exClassU) (Q := exClassQ)
      exG_mem_DVU_1 hg hTr_V hTr_U (hg_int exG exG_mem_DVU_1) (hg_int g hg)
      (exRg_ae.mono fun ω hω ↦ by rw [hω, add_zero, add_zero])
      (Eventually.of_forall fun _ ↦ by rw [neg_zero]; exact ContinuousLinearMap.isPositive_zero)
      (Eventually.of_forall fun _ ↦ ContinuousLinearMap.isPositive_zero)
      (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
    exact add_le_add hf_le hg_le
  have hsaddle : IsSaddlePointOn Hset Dset Δ exOptH0 (exF, exG) :=
    (isSaddlePointOn_iff_min_max hh0_Hset hfg0).mpr ⟨hmin_Hset, hmax⟩
  have hrob : IsMinimaxRobust Δ Hset Dset exOptH0 :=
    (isLeastFavorable_and_isMinimaxRobust_of_isSaddlePointOn hh0_Hset hfg0 hsaddle rfl
      fun _ _ ↦ le_rfl).2
  let hOpt : (ℝ → HOp (Fin 2)) × (ℝ → HOp (Fin 2)) → ℝ → HVec (Fin 2) := fun fg ↦
    if h : fg ∈ Dset then
      if fg = (exF, exG) then exOptH0
      else Classical.choose (ex_minimizer_exists h.1 h.2 hh0_adm (hh0_mse fg h))
    else 0
  have hopt_at : hOpt (exF, exG) = exOptH0 := by simp [hOpt, hfg0]
  have hopt_min : ∀ fg ∈ Dset, IsPastAdmissible 1 1 (hOpt fg) ∧
      IntervalIntegrable (exMSE fg.1 fg.2 (hOpt fg)) volume (-Real.pi) Real.pi ∧
      ∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
        IntervalIntegrable (exMSE fg.1 fg.2 h) volume (-Real.pi) Real.pi →
        Δ (hOpt fg) fg ≤ Δ h fg := fun fg hfg ↦ by
    dsimp only [hOpt]; rw [dite_eq_left_of_eq_true (eq_true hfg)]; split_ifs with heq
    · subst heq; exact ⟨hh0_adm, hh0_mse _ hfg, hmin_ex⟩
    · exact Classical.choose_spec (ex_minimizer_exists hfg.1 hfg.2 hh0_adm (hh0_mse fg hfg))
  have hlf : IsLeastFavorable Δ hOpt Dset (exF, exG) :=
    (isLeastFavorable_iff _ _ _ _).mpr
      ⟨hfg0, fun fg hfg ↦ ((hopt_min fg hfg).2.2 exOptH0 hh0_adm (hh0_mse fg hfg)).trans
        ((hmax fg hfg).trans_eq (by rw [hopt_at]))⟩
  exact ⟨hfg0, hh0_Hset, hsaddle, hrob, hmse_24, hOpt, hopt_at, hopt_min, hlf⟩

end Papers.arxiv_2401_08642
