module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Papers.arxiv_2405_06123.Characteristics
public import Papers.arxiv_2405_06123.GeneratingFunction
public import Papers.arxiv_2405_06123.PGFBranching
public import Papers.arxiv_2405_06123.MixedPGF
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecificLimits.Catalan

/-!
# Constant-Intensity PGF, Absorption, Outbreak Limits, and Example 5.1 (`arXiv:2405.06123v1`)

This module formalizes Section 5 (`\label{Section7}`) of Di Crescenzo and Paraggio
(`arXiv:2405.06123v1`) under standard Lean axioms:

* Eqs. `\label{pgf-const-expression}`, `\label{G-cost}`: `bivariatePGF_const`.
* Eqs. `\label{probPAcost}`, `\label{limite-PAj}`: `absorptionProb_const`,
  `absorptionProb_const_of_ne`, `absorptionProb_const_of_eq`,
  `tendsto_absorptionProb_const_atTop`.
* Eq. `\label{p_0kinf}`: `ballotDiff`, `outbreakLimitCoeff`, `ballotDiff_generating_eq`,
  `charRoot1_pow_eq_tsum_outbreakLimitCoeff`, `tendsto_stateProb_zero_const_atTop`,
  `summable_outbreakLimitCoeff`, `tsum_outbreakLimitCoeff_eq_tendsto_absorptionProb`,
  `tendsto_tsum_stateProb_zero_const_atTop`.
* Example 5.1 (`\label{fig:Figure9}`): `stateProb_zero_one_const`,
  `strictMonoOn_stateProb_zero_one_const_time`, `stateProb_zero_one_const_lt_of_mu_lt`,
  `strictMonoOn_stateProb_zero_one_const_mu`, `stateProb_zero_one_const_lt_of_lam_lt`,
  `strictAntiOn_stateProb_zero_one_const_lam`, `tendsto_stateProb_zero_one_const_atTop`.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123

/-! ### 1. Closed-Form Constant-Rate Bivariate PGF -/

section ConstantPGFSolution

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma abs_pow_mul_abs_pow_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (m n : ℕ) :
    |a| ^ m * |b| ^ n ≤ 1 :=
  (mul_le_mul (pow_le_one₀ (abs_nonneg _) ha) (pow_le_one₀ (abs_nonneg _) hb)
    (pow_nonneg (abs_nonneg _) _) zero_le_one).trans_eq (mul_one _)

private lemma summable_bivariatePGF_prod (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) (lam mu : ℝ → ℝ) (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {w z₂ s : ℝ} (hs : 0 ≤ s) (hw : |w| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦ stateProb P X Y s p.1 p.2 * w ^ p.1 * z₂ ^ p.2) := by
  simpa only [stateProb_def] using (ProbabilityTheory.hasSum_jointPgf_prod (μ := P)
    (IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y) (lam := lam) (mu := mu)
      (j := j) s hs).aemeasurable
    (IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y) (lam := lam) (mu := mu)
      (j := j) s hs).aemeasurable hw hz₂).summable

private noncomputable def kolmogorovRHSConst (P : Measure Ω) (X Y : ℝ → Ω → ℕ)
    (lam mu s : ℝ) (n k : ℕ) : ℝ :=
  (if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam * stateProb P X Y s (n - 1) k else 0) +
    (if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu * stateProb P X Y s (n + 1) (k - 1) else 0) -
    (n : ℝ) * (lam + mu) * stateProb P X Y s n k

private lemma kolmogorovRHSConst_bound_on_Icc (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] {T : ℝ} (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ s ∈ Set.Icc 0 T, ∀ p : ℕ × ℕ,
      |kolmogorovRHSConst P X Y lam mu s p.1 p.2| ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  obtain ⟨M, hM, hdom⟩ := stateProb_mul_dom P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j 1 hT
  refine ⟨(10 * lam + 2 * mu) * M, by positivity, fun s hs p ↦ ?_⟩
  let inv3 : ℝ := (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹
  have hcast_le : ∀ a b : ℕ, (a : ℝ) * stateProb P X Y s a b ≤
      M * (((a + b + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun a b ↦
    (mul_le_mul_of_nonneg_right ((pow_one ((a + b + 1 : ℕ) : ℝ)).symm ▸
      (Nat.cast_le.mpr (by omega) : (a : ℝ) ≤ (a + b + 1 : ℕ)))
      (stateProb_nonneg P X Y s a b)).trans (hdom s hs (a, b))
  have h1 : |(if 1 ≤ p.1 then ((p.1 - 1 : ℕ) : ℝ) * lam * stateProb P X Y s (p.1 - 1) p.2
      else 0)| ≤ (8 * lam * M) * inv3 := by
    split_ifs with hn
    · rw [abs_of_nonneg (by positivity [stateProb_nonneg P X Y s (p.1 - 1) p.2])]
      have h2 : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((p.1 + p.2 : ℕ) : ℝ) ^ 3 :=
        (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2)) :
            ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 2 * ((p.1 + p.2 : ℕ) : ℝ)) 3).trans_eq (by ring)
      have hinv : (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ 8 * inv3 := by
        rw [show p.1 - 1 + p.2 + 1 = p.1 + p.2 by omega]
        exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (by norm_num)).trans_eq'
          (by ring)
      exact (mul_le_mul_of_nonneg_left ((hcast_le (p.1 - 1) p.2).trans
        (mul_le_mul_of_nonneg_left hinv hM)) hlam.le).trans_eq' (by ring) |>.trans_eq (by ring)
    · rw [abs_zero]; positivity
  have h2 : |(if 1 ≤ p.2 then ((p.1 + 1 : ℕ) : ℝ) * mu * stateProb P X Y s (p.1 + 1) (p.2 - 1)
      else 0)| ≤ (mu * M) * inv3 := by
    split_ifs with hk
    · rw [abs_of_nonneg (by positivity [stateProb_nonneg P X Y s (p.1 + 1) (p.2 - 1)])]
      have hmid := hcast_le (p.1 + 1) (p.2 - 1)
      rw [show p.1 + 1 + (p.2 - 1) + 1 = p.1 + p.2 + 1 by omega] at hmid
      exact (mul_le_mul_of_nonneg_left hmid hmu.le).trans_eq' (by ring) |>.trans_eq (by ring)
    · rw [abs_zero]; positivity
  have h3 : |(p.1 : ℝ) * (lam + mu) * stateProb P X Y s p.1 p.2| ≤ ((lam + mu) * M) * inv3 := by
    rw [abs_of_nonneg (by positivity [stateProb_nonneg P X Y s p.1 p.2])]
    exact (mul_le_mul_of_nonneg_left (hcast_le p.1 p.2)
      (by positivity : 0 ≤ lam + mu)).trans_eq' (by ring) |>.trans_eq (by ring)
  dsimp only [kolmogorovRHSConst]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 9 * lam + 2 * mu ≤ 10 * lam + 2 * mu) hM)
      (by positivity))))

private lemma tsum_kolmogorovRHSConst_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {w z₂ s : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) (hs : 0 ≤ s) :
    (∑' p : ℕ × ℕ, kolmogorovRHSConst P X Y lam mu s p.1 p.2 * w ^ p.1 * z₂ ^ p.2) =
      (-w * lam * (1 - w) + mu * (z₂ - w)) *
        (∑' p : ℕ × ℕ, stateProb P X Y s p.1 p.2 * ((p.1 : ℝ) * w ^ (p.1 - 1)) * z₂ ^ p.2) := by
  have hw' : |w| ≤ 1 := abs_le.mpr hw; have hz₂' : |z₂| ≤ 1 := abs_le.mpr hz₂
  obtain ⟨K, _, hbd⟩ := kolmogorovRHSConst_bound_on_Icc P X Y hlam hmu j (by linarith : 0 ≤ s + 1)
  have hd_term : ∀ p : ℕ × ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) (s + 1),
      HasDerivWithinAt (fun u ↦ stateProb P X Y u p.1 p.2 * w ^ p.1 * z₂ ^ p.2)
        (kolmogorovRHSConst P X Y lam mu τ p.1 p.2 * w ^ p.1 * z₂ ^ p.2)
        (Set.Icc 0 (s + 1)) τ := fun p τ hτ ↦
    (((IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
      (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) (j := j) τ hτ.1 p.1 p.2).mono
      (Set.Icc_subset_Ici_self (a := s + 1))).mul_const (w ^ p.1)).mul_const (z₂ ^ p.2)
  have hd_tsum := (hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left K) hd_term
    (fun p τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
      exact (mul_le_mul (hbd τ hτ p) (abs_pow_mul_abs_pow_le_one hw' hz₂' p.1 p.2)
        (by positivity) (by positivity)).trans_eq (mul_one _))
    (fun τ hτ ↦ summable_bivariatePGF_prod P X Y (fun _ ↦ lam) (fun _ ↦ mu) j hτ.1 hw' hz₂')
    ⟨hs, by linarith⟩).congr
    (fun τ hτ ↦ bivariatePGF_eq_tsum (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y j hτ.1 hw'
      hz₂') (bivariatePGF_eq_tsum (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y j hs hw' hz₂')
  have hd_pde := (hasDerivWithinAt_bivariatePGF_pde P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j hw hz₂ hs).mono
    (Set.Icc_subset_Ici_self (a := s + 1))
  have hud := uniqueDiffOn_Icc (by linarith : (0 : ℝ) < s + 1) s ⟨hs, by linarith⟩
  rw [(hd_tsum.derivWithin hud).symm.trans (hd_pde.derivWithin hud),
    derivWithin_bivariatePGF_z1 P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j hs hw hz₂]

private lemma abs_charPoly_le {lam mu z₂ w : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hw : |w| ≤ 1) (hz₂ : |z₂| ≤ 1) : |charPoly lam mu z₂ w| ≤ 2 * (lam + mu) := by
  rw [charPoly_apply]
  have h1 : |w * (lam + mu)| ≤ lam + mu := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < lam + mu)]; nlinarith
  have h2 : |z₂ * mu| ≤ mu := by rw [abs_mul, abs_of_pos hmu]; nlinarith
  have h3 : |w ^ 2 * lam| ≤ lam := by
    rw [abs_mul, abs_pow, abs_of_pos hlam]; nlinarith [pow_le_one₀ (abs_nonneg w) hw (n := 2)]
  linarith [abs_sub (w * (lam + mu)) (z₂ * mu), abs_sub (w * (lam + mu) - z₂ * mu) (w ^ 2 * lam)]

private lemma bivariatePGF_const_one_Ioo (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    bivariatePGF P X Y z₁ z₂ t = constUnitPGF lam mu z₁ z₂ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bivariatePGF_zero_time (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y 1 z₁ z₂,
      constUnitPGF_zero_time hlam hmu hz₁.2.le (Set.Ioo_subset_Icc_self hz₂), pow_one]
  let u : ℝ → ℝ := fun s ↦ constUnitPGF lam mu z₁ z₂ (t - s)
  let F : ℝ → ℝ := fun s ↦ bivariatePGF P X Y (u s) z₂ s
  have hz₂' : |z₂| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self hz₂)
  obtain ⟨K, _, hbd_rhs⟩ := kolmogorovRHSConst_bound_on_Icc P X Y hlam hmu 1 ht
  obtain ⟨M, _, hdom⟩ := stateProb_mul_dom P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) 1 1 ht
  have hu_mem : ∀ τ ∈ Set.Icc (0 : ℝ) t, u τ ∈ Set.Ioo (-1 : ℝ) 1 := fun _ hτ ↦
    constUnitPGF_backward_mem_Ioo hlam hmu hz₁ hz₂ hτ
  have hu_ic : ∀ τ ∈ Set.Icc (0 : ℝ) t, |u τ| ≤ 1 := fun τ hτ ↦
    abs_le.mpr (Set.Ioo_subset_Icc_self (hu_mem τ hτ))
  have hterm1 : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ p : ℕ × ℕ,
      |kolmogorovRHSConst P X Y lam mu τ p.1 p.2 * (u τ) ^ p.1 * z₂ ^ p.2| ≤
        K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun τ hτ p ↦ by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
    exact (mul_le_mul (hbd_rhs τ hτ p) (abs_pow_mul_abs_pow_le_one (hu_ic τ hτ) hz₂' p.1 p.2)
      (by positivity) (by positivity)).trans_eq (mul_one _)
  let U : ℝ := K + 2 * (lam + mu) * M
  have hd_F : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt F 0 (Set.Icc 0 t) s := fun s hs ↦ by
    have hd_term : ∀ p : ℕ × ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt (fun τ' ↦ stateProb P X Y τ' p.1 p.2 * (u τ') ^ p.1 * z₂ ^ p.2)
          (kolmogorovRHSConst P X Y lam mu τ p.1 p.2 * (u τ) ^ p.1 * z₂ ^ p.2 +
            charPoly lam mu z₂ (u τ) *
              (stateProb P X Y τ p.1 p.2 * ((p.1 : ℝ) * (u τ) ^ (p.1 - 1)) * z₂ ^ p.2))
          (Set.Icc 0 t) τ := fun p τ hτ ↦
      (((IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
        (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) (j := 1) τ hτ.1 p.1 p.2).mono
        (Set.Icc_subset_Ici_self (a := t))).mul (((hasDerivAt_pow p.1 (u τ)).comp τ
        (hasDerivAt_constUnitPGF_backward hlam hmu hz₁ hz₂ hτ)).hasDerivWithinAt)).mul_const
        (z₂ ^ p.2) |>.congr_deriv (by dsimp only [Function.comp_def, u, kolmogorovRHSConst]; ring)
    have hbd_term : ∀ p : ℕ × ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) t,
        ‖kolmogorovRHSConst P X Y lam mu τ p.1 p.2 * (u τ) ^ p.1 * z₂ ^ p.2 +
          charPoly lam mu z₂ (u τ) *
            (stateProb P X Y τ p.1 p.2 * ((p.1 : ℝ) * (u τ) ^ (p.1 - 1)) * z₂ ^ p.2)‖ ≤
          U * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun p τ hτ ↦ by
      have hterm2_core : |stateProb P X Y τ p.1 p.2 * ((p.1 : ℝ) * (u τ) ^ (p.1 - 1)) *
          z₂ ^ p.2| ≤ M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (stateProb_nonneg P X Y τ p.1 p.2),
          Nat.abs_cast, abs_pow, abs_pow]
        exact ((mul_le_mul ((mul_le_mul_of_nonneg_right ((pow_one ((p.1 + p.2 + 1 : ℕ) : ℝ)).symm
          ▸ (Nat.cast_le.mpr (by omega) : (p.1 : ℝ) ≤ (p.1 + p.2 + 1 : ℕ)))
          (stateProb_nonneg P X Y τ p.1 p.2)).trans (hdom τ hτ p))
          (abs_pow_mul_abs_pow_le_one (hu_ic τ hτ) hz₂' (p.1 - 1) p.2)
          (by positivity) (by positivity)).trans_eq (mul_one _)).trans_eq' (by ring)
      have hterm2 : |charPoly lam mu z₂ (u τ) *
          (stateProb P X Y τ p.1 p.2 * ((p.1 : ℝ) * (u τ) ^ (p.1 - 1)) * z₂ ^ p.2)| ≤
          2 * (lam + mu) * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
        (abs_mul _ _).trans_le ((mul_le_mul (abs_charPoly_le hlam hmu (hu_ic τ hτ) hz₂')
          hterm2_core (abs_nonneg _) (by positivity)).trans_eq (by ring))
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by dsimp only [U]; linarith [hterm1 τ hτ p])
    have hd_tsum := (hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left U) hd_term
      hbd_term (fun τ hτ ↦ summable_bivariatePGF_prod P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1 hτ.1
        (hu_ic τ hτ) hz₂') hs).congr
      (fun τ hτ ↦ bivariatePGF_eq_tsum (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y 1 hτ.1
        (hu_ic τ hτ) hz₂')
      (bivariatePGF_eq_tsum (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y 1 hs.1
        (hu_ic s hs) hz₂')
    have hsum_zero : (∑' p : ℕ × ℕ,
        (kolmogorovRHSConst P X Y lam mu s p.1 p.2 * (u s) ^ p.1 * z₂ ^ p.2 +
          charPoly lam mu z₂ (u s) *
            (stateProb P X Y s p.1 p.2 * ((p.1 : ℝ) * (u s) ^ (p.1 - 1)) * z₂ ^ p.2))) = 0 := by
      rw [(Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ by
            rw [Real.norm_eq_abs]; exact hterm1 s hs p).tsum_add
          ((summable_deriv_z1_term P X Y continuousOn_const continuousOn_const
            (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) 1 hs.1 (hu_ic s hs) hz₂').mul_left _),
        tsum_mul_left, tsum_kolmogorovRHSConst_eq P X Y hlam hmu 1
          (Set.Ioo_subset_Icc_self (hu_mem s hs)) (Set.Ioo_subset_Icc_self hz₂) hs.1, ← add_mul,
        show (-u s * lam * (1 - u s) + mu * (z₂ - u s)) + charPoly lam mu z₂ (u s) = 0 from by
          rw [charPoly_apply]; ring, zero_mul]
    simpa only [F, hsum_zero] using hd_tsum
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun s hs ↦ (hd_F s hs).continuousWithinAt)
    (fun s hs ↦ (hd_F s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (fun s hs ↦ (hd_F s hs).continuousWithinAt)
    (fun s hs ↦ (hd_F s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  simpa only [F, u, sub_self, sub_zero,
    constUnitPGF_zero_time hlam hmu hz₁.2.le (Set.Ioo_subset_Icc_self hz₂),
    bivariatePGF_zero_time (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y 1 _ z₂, pow_one]
    using le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

private lemma bivariatePGF_const_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y z₁ z₂ t = constUnitPGF lam mu z₁ z₂ t := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hr_mem : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      s * z₁ ∈ Set.Ioo (-1 : ℝ) 1 ∧ s * z₂ ∈ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦
    let hlt {z : ℝ} (hz : |z| ≤ 1) : s * z ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp <| by
      rw [abs_mul, abs_of_pos hs.1]; exact (mul_le_of_le_one_right hs.1.le hz).trans_lt hs.2
    ⟨hlt hz₁, hlt hz₂⟩
  have hr_within : Tendsto (fun s : ℝ ↦ (s * z₁, s * z₂)) (𝓝[<] 1) (𝓝[S] (z₁, z₂)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa only [id_eq, one_mul] using (((continuousAt_id (x := (1 : ℝ))).mul_const z₁).prodMk
        ((continuousAt_id (x := (1 : ℝ))).mul_const z₂)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))))
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
        ⟨Set.Ioo_subset_Icc_self (hr_mem s hs).1, Set.Ioo_subset_Icc_self (hr_mem s hs).2⟩)
  have hz_mem : (z₁, z₂) ∈ S := ⟨abs_le.mp hz₁, abs_le.mp hz₂⟩
  exact tendsto_nhds_unique (((continuousOn_bivariatePGF P X Y continuousOn_const
    continuousOn_const (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) 1 ht (z₁, z₂)
    hz_mem).tendsto.comp hr_within).congr'
    (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
      bivariatePGF_const_one_Ioo P X Y hlam hmu ht (hr_mem s hs).1 (hr_mem s hs).2))
    (((continuousOn_constUnitPGF hlam hmu ht) (z₁, z₂) hz_mem).tendsto.comp hr_within)

/-- **Closed-form constant-rate bivariate PGF (`\label{pgf-const-expression}`,
`\label{G-cost}`)**: for `λ, μ > 0`, `G_j(z₁, z₂, t) = G̃(z₁, z₂, t)^j` on `[-1, 1]²` and
`t ≥ 0`. -/
theorem bivariatePGF_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y z₁ z₂ t = (constUnitPGF lam mu z₁ z₂ t) ^ j := by
  let P₁ := canonicalMeasure (fun _ ↦ lam) (fun _ ↦ mu) continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) 1
  rw [bivariatePGF_eq_pow_one P X Y P₁ canonicalSpreaders canonicalInactives continuousOn_const
    continuousOn_const (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht hz₁ hz₂,
    bivariatePGF_const_one P₁ canonicalSpreaders canonicalInactives hlam hmu ht hz₁ hz₂]

end ConstantPGFSolution

/-! ### 2. Absorption Probability and Large-Time Limit -/

private lemma charRoot1_one_pow {lam mu : ℝ} (hlam : 0 < lam) (j : ℕ) :
    (charRoot1 lam mu 1) ^ j = if lam > mu then (mu / lam) ^ j else 1 := by
  rw [charRoot1_one hlam]; split_ifs with hgt
  · rw [min_eq_right ((div_le_one hlam).mpr hgt.le)]
  · push Not at hgt; rw [min_eq_left ((one_le_div hlam).mpr hgt), one_pow]

section ConstantAbsorption

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Absorption probability (`\label{probPAcost}`)**: closed form for `p_{A_j}(t)`. -/
theorem absorptionProb_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    absorptionProb P X Y j t =
      if lam ≠ mu then
        ((mu * Real.exp ((lam - mu) * t) - mu) / (lam * Real.exp ((lam - mu) * t) - mu)) ^ j
      else (mu * t / (1 + mu * t)) ^ j := by
  rw [absorptionProb_eq_bivariatePGF_zero_one (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y j ht,
    bivariatePGF_const P X Y hlam hmu j ht (by norm_num) (by norm_num),
    constUnitPGF_zero_one hlam t]
  split_ifs <;> rfl

/-- Unequal-rate branch `λ ≠ μ` of `\label{probPAcost}`. -/
theorem absorptionProb_const_of_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    absorptionProb P X Y j t =
      ((mu * Real.exp ((lam - mu) * t) - mu) / (lam * Real.exp ((lam - mu) * t) - mu)) ^ j := by
  rw [absorptionProb_const P X Y hlam hmu j ht, ite_eq_left_iff.mpr (fun h ↦ (h hne).elim)]

/-- Equal-rate branch `λ = μ` of `\label{probPAcost}`. -/
theorem absorptionProb_const_of_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ} (hmu : 0 < mu) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ mu) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    absorptionProb P X Y j t = (mu * t / (1 + mu * t)) ^ j := by
  rw [absorptionProb_const P X Y hmu hmu j ht]; simp

/-- **Large-time absorption probability (`\label{limite-PAj}`)**:
`lim_{t → ∞} p_{A_j}(t) = (μ / λ)^j` if `λ > μ`, and `1` if `λ ≤ μ`. -/
theorem tendsto_absorptionProb_const_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (fun t ↦ absorptionProb P X Y j t) atTop
      (𝓝 (if lam > mu then (mu / lam) ^ j else 1)) := by
  have hlim := tendsto_constUnitPGF_zero_atTop hlam hmu le_rfl j
  rw [charRoot1_one_pow hlam j] at hlim
  refine hlim.congr' (Filter.Eventually.mono (Filter.eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_)
  dsimp only
  rw [absorptionProb_eq_bivariatePGF_zero_one (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y j ht,
    bivariatePGF_const P X Y hlam hmu j ht (by norm_num) (by norm_num)]

end ConstantAbsorption

/-! ### 3. Catalan / Ballot Outbreak Size Distribution (`\label{p_0kinf}`) -/

section OutbreakLimit

/-- Ballot-number binomial difference `C(2k - j - 1, k - 1) - C(2k - j - 1, k)` appearing in
the limiting outbreak size distribution (`\label{p_0kinf}`). -/
def ballotDiff (k j : ℕ) : ℕ :=
  Nat.choose (2 * k - j - 1) (k - 1) - Nat.choose (2 * k - j - 1) k

/-- Unapplied definitional unfolding of `ballotDiff`. -/
theorem ballotDiff_def : ballotDiff =
    fun k j ↦ Nat.choose (2 * k - j - 1) (k - 1) - Nat.choose (2 * k - j - 1) k := by rfl

/-- Pointwise evaluation of `ballotDiff`. -/
theorem ballotDiff_apply (k j : ℕ) : ballotDiff k j =
    Nat.choose (2 * k - j - 1) (k - 1) - Nat.choose (2 * k - j - 1) k := by rfl

/-- Base diagonal value `ballotDiff j j = 1` for `j ≥ 1`. -/
@[simp]
theorem ballotDiff_self {j : ℕ} (hj : 1 ≤ j) : ballotDiff j j = 1 := by
  rw [ballotDiff_apply, show 2 * j - j - 1 = j - 1 by omega, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (by omega)]

/-- For `j = 1`, `ballotDiff (m + 1) 1` equals the `m`-th Catalan number `catalan m`. -/
@[simp]
theorem ballotDiff_one (m : ℕ) : ballotDiff (m + 1) 1 = catalan m := by
  rw [ballotDiff_apply, show 2 * (m + 1) - 1 - 1 = 2 * m by omega, show m + 1 - 1 = m by omega]
  have hc : Nat.choose (2 * m) m = (m + 1) * catalan m := by
    rw [← Nat.centralBinom_eq_two_mul_choose, succ_mul_catalan_eq_centralBinom]
  have hnext : Nat.choose (2 * m) (m + 1) = m * catalan m := Nat.eq_of_mul_eq_mul_right
    (Nat.succ_pos m) (by have h1 := Nat.choose_succ_right_eq (2 * m) m
                         rw [show 2 * m - m = m by omega, hc] at h1; linarith)
  rw [hc, hnext, add_mul, one_mul, add_comm, Nat.add_sub_cancel]

private lemma choose_add_one_le_of_half {N r : ℕ} (h : N - r ≤ r + 1) :
    Nat.choose N (r + 1) ≤ Nat.choose N r := by
  have hr := Nat.choose_succ_right_eq N r; nlinarith

/-- Pascal ballot recurrence `ballotDiff (j + k + 2) (j + 1) = ballotDiff (j + k + 1) j +
ballotDiff (j + k + 2) (j + 2)`. -/
theorem ballotDiff_recurrence (j k : ℕ) :
    ballotDiff (j + k + 2) (j + 1) =
      ballotDiff (j + k + 1) j + ballotDiff (j + k + 2) (j + 2) := by
  rw [ballotDiff_apply, ballotDiff_apply, ballotDiff_apply,
    show 2 * (j + k + 2) - (j + 1) - 1 = (j + 2 * k + 1) + 1 by omega,
    show 2 * (j + k + 1) - j - 1 = j + 2 * k + 1 by omega,
    show 2 * (j + k + 2) - (j + 2) - 1 = j + 2 * k + 1 by omega,
    show j + k + 2 - 1 = j + k + 1 by omega, show j + k + 1 - 1 = j + k by omega]
  have hp1 := Nat.choose_succ_succ' (j + 2 * k + 1) (j + k)
  have hp2 := Nat.choose_succ_succ' (j + 2 * k + 1) (j + k + 1)
  have hle1 := choose_add_one_le_of_half (N := j + 2 * k + 1) (r := j + k) (by omega)
  have hle2 := choose_add_one_le_of_half (N := j + 2 * k + 1) (r := j + k + 1) (by omega)
  rw [show j + k + 1 + 1 = j + k + 2 by omega] at hp2 hle2; omega

/-- For `j = 2`, `ballotDiff (m + 2) 2` equals `catalan (m + 1)`. -/
@[simp]
theorem ballotDiff_two (m : ℕ) : ballotDiff (m + 2) 2 = catalan (m + 1) := by
  have hr := ballotDiff_recurrence 0 m
  have h0 : ballotDiff (m + 1) 0 = 0 := by
    rw [ballotDiff_apply, show 2 * (m + 1) - 0 - 1 = 2 * m + 1 by omega,
      show m + 1 - 1 = m by omega, ← Nat.choose_symm (by omega : m ≤ 2 * m + 1),
      show 2 * m + 1 - m = m + 1 by omega, Nat.sub_self]
  rw [zero_add] at hr
  rw [← ballotDiff_one (m + 1), show m + 1 + 1 = m + 2 by omega, hr, h0, zero_add]

/-- Limiting outbreak-size coefficient `lim_{t → ∞} p_{0, k}(t)` (`\label{p_0kinf}`). -/
noncomputable def outbreakLimitCoeff (lam mu : ℝ) (j k : ℕ) : ℝ :=
  (lam * mu / (lam + mu) ^ 2) ^ k * ((lam + mu) / lam) ^ j * (ballotDiff k j : ℝ)

/-- Unapplied definitional unfolding of `outbreakLimitCoeff`. -/
theorem outbreakLimitCoeff_def :
    outbreakLimitCoeff = fun lam mu j k ↦
      (lam * mu / (lam + mu) ^ 2) ^ k * ((lam + mu) / lam) ^ j * (ballotDiff k j : ℝ) := by rfl

/-- Pointwise evaluation of `outbreakLimitCoeff`. -/
theorem outbreakLimitCoeff_apply (lam mu : ℝ) (j k : ℕ) :
    outbreakLimitCoeff lam mu j k =
      (lam * mu / (lam + mu) ^ 2) ^ k * ((lam + mu) / lam) ^ j * (ballotDiff k j : ℝ) := by rfl

/-- Nonnegativity of `outbreakLimitCoeff` for `λ > 0` and `μ ≥ 0`. -/
theorem outbreakLimitCoeff_nonneg {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (j k : ℕ) :
    0 ≤ outbreakLimitCoeff lam mu j k := by
  rw [outbreakLimitCoeff_apply]; positivity

private lemma ballotDiff_le_two_pow_add (j m : ℕ) :
    (ballotDiff (j + m) j : ℝ) ≤ 2 ^ j * 4 ^ m := by
  have hle : ballotDiff (j + m) j ≤ 2 ^ (j + 2 * m) := by
    rw [ballotDiff_apply]; refine (Nat.sub_le _ _).trans ?_
    by_cases hkn : j + m - 1 ≤ 2 * (j + m) - j - 1
    · exact ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose _)).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]; exact Nat.zero_le _
  exact (by exact_mod_cast hle : (ballotDiff (j + m) j : ℝ) ≤ 2 ^ (j + 2 * m)).trans_eq
    (by rw [pow_add, pow_mul]; norm_num)

/-- Absolute summability of the ballot generating series `∑' m, ballotDiff (j + m) j * x^m` for
`|x| < 1 / 4`. -/
theorem summable_ballotDiff_mul_pow (j : ℕ) {x : ℝ} (hx : |x| < 4⁻¹) :
    Summable (fun m : ℕ ↦ (ballotDiff (j + m) j : ℝ) * x ^ m) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity)
    (by linarith : 4 * |x| < 1)).mul_left (2 ^ j : ℝ)) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  exact (mul_le_mul_of_nonneg_right (ballotDiff_le_two_pow_add j m)
    (pow_nonneg (abs_nonneg _) m)).trans_eq (by rw [mul_pow]; ring)

/-- Generating-function identity for ballot differences: for `j ≥ 1` and `|x| < 1 / 4`,
`∑' m, ballotDiff (j + m) j * x^m = (∑' m, catalan m * x^m)^j`. -/
theorem ballotDiff_generating_eq {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : |x| < 4⁻¹) :
    (∑' m : ℕ, (ballotDiff (j + m) j : ℝ) * x ^ m) =
      (∑' m : ℕ, (catalan m : ℝ) * x ^ m) ^ j := by
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : ∀ g : ℕ → ℝ, g 0 = 1 → (∑' m : ℕ, g m * (0 : ℝ) ^ m) = 1 := fun g hg ↦ by
      rw [tsum_eq_single 0 (fun m hm ↦ by simp [hm]), pow_zero, mul_one, hg]
    rw [h0 _ (by simp [hj]), h0 _ (by simp), one_pow]
  let C : ℝ := ∑' m : ℕ, (catalan m : ℝ) * x ^ m
  have hC_sum := (TauCeti.summable_norm_catalan_mul_pow (R := ℝ)
    (by simpa [Real.norm_eq_abs] using hx)).of_norm
  have hC_quad : C ^ 2 * x + 1 = C :=
    TauCeti.tsum_catalan_mul_pow_sq_mul_add_one (R := ℝ) (by simpa [Real.norm_eq_abs] using hx)
  have hmain : ∀ n : ℕ,
      (∑' m : ℕ, (ballotDiff (n + 1 + m) (n + 1) : ℝ) * x ^ m) = C ^ (n + 1) := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => simpa only [Nat.zero_add, pow_one, C] using
        tsum_congr fun m ↦ by rw [add_comm 1 m, ballotDiff_one]
    | one =>
      have hsplit : C = 1 + x * (∑' m : ℕ, (ballotDiff (2 + m) 2 : ℝ) * x ^ m) := by
        dsimp only [C]; rw [hC_sum.tsum_eq_zero_add]
        simp only [pow_zero, catalan_zero, Nat.cast_one, mul_one, pow_succ']
        rw [← (summable_ballotDiff_mul_pow 2 hx).tsum_mul_left]
        congr 1; exact tsum_congr fun m ↦ by rw [← ballotDiff_two m, add_comm 2 m]; ring
      exact mul_left_cancel₀ hx0 (by rw [show (1 + 1 : ℕ) = 2 by rfl]; linarith [hC_quad, hsplit])
    | more k ih0 ih1 =>
      have hsum_k1 : Summable (fun m : ℕ ↦
          (ballotDiff (k + 1 + (m + 1)) (k + 1) : ℝ) * x ^ (m + 1)) := by
        simpa only [Function.comp_def, Nat.add_assoc] using
          (summable_ballotDiff_mul_pow (k + 1) hx).comp_injective Nat.succ_injective
      have hrec_eq : (∑' m : ℕ, (ballotDiff (k + 2 + m) (k + 2) : ℝ) * x ^ m) =
          (∑' m : ℕ, (ballotDiff (k + 1 + m) (k + 1) : ℝ) * x ^ m) +
            x * (∑' m : ℕ, (ballotDiff (k + 3 + m) (k + 3) : ℝ) * x ^ m) := by
        rw [(summable_ballotDiff_mul_pow (k + 2) hx).tsum_eq_zero_add,
          (summable_ballotDiff_mul_pow (k + 1) hx).tsum_eq_zero_add]
        simp only [pow_zero, mul_one, ballotDiff_self (by omega : 1 ≤ k + 2),
          ballotDiff_self (by omega : 1 ≤ k + 1), Nat.cast_one]
        have hterm : (fun m : ℕ ↦ (ballotDiff (k + 2 + (m + 1)) (k + 2) : ℝ) * x ^ (m + 1)) =
            fun m : ℕ ↦ (ballotDiff (k + 1 + (m + 1)) (k + 1) : ℝ) * x ^ (m + 1) +
              x * ((ballotDiff (k + 3 + m) (k + 3) : ℝ) * x ^ m) := by
          ext m; have hr := ballotDiff_recurrence (k + 1) m
          rw [show k + 2 + (m + 1) = k + 1 + m + 2 by omega,
            show k + 1 + (m + 1) = k + 1 + m + 1 by omega,
            show k + 3 + m = k + 1 + m + 2 by omega, hr, Nat.cast_add, add_mul, pow_succ']; ring
        rw [hterm, hsum_k1.tsum_add ((summable_ballotDiff_mul_pow (k + 3) hx).mul_left x),
          tsum_mul_left]; ring
      rw [show k + 1 + 1 = k + 2 by omega] at ih1; rw [ih0, ih1] at hrec_eq
      rw [show k + 2 + 1 = k + 3 by omega,
        show C ^ (k + 3) = C ^ (k + 1) * C ^ 2 by rw [← pow_add]]
      exact mul_left_cancel₀ hx0 (by linear_combination -hrec_eq - C ^ (k + 1) * hC_quad)
  rcases Nat.exists_eq_add_of_le' hj with ⟨n, rfl⟩; exact hmain n

private lemma continuousOn_catalanSeries :
    ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, (catalan m : ℝ) * x ^ m) (Set.Ioo (-4⁻¹) 4⁻¹) := by
  rw [isOpen_Ioo.continuousOn_iff]; intro x hx
  let r : ℝ := (|x| + 4⁻¹) / 2
  have hxr : |x| < r := by have := abs_lt.mpr hx; dsimp only [r]; linarith
  have hr_lt : r < 4⁻¹ := by have := abs_lt.mpr hx; dsimp only [r]; linarith
  refine (continuousOn_tsum (f := fun m (y : ℝ) ↦ (catalan m : ℝ) * y ^ m)
    (u := fun m ↦ (4 * r) ^ m)
    (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
    (summable_geometric_of_lt_one (by positivity) (by linarith)) fun m y hy ↦ ?_).continuousAt
    (Icc_mem_nhds (abs_lt.mp hxr).1 (abs_lt.mp hxr).2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  have hcat : (catalan m : ℝ) ≤ 4 ^ m := by exact_mod_cast Nat.catalan_le_four_pow m
  exact (mul_le_mul hcat (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) m)
    (pow_nonneg (abs_nonneg _) m) (by positivity)).trans_eq (by rw [mul_pow])

private lemma catalanSeries_linear_eq {x : ℝ} (hx : |x| < 4⁻¹) :
    1 - 2 * x * (∑' m : ℕ, (catalan m : ℝ) * x ^ m) = Real.sqrt (1 - 4 * x) := by
  let g : ℝ → ℝ := fun y ↦ 1 - 2 * y * ∑' m : ℕ, (catalan m : ℝ) * y ^ m
  have hg_sq : ∀ y : ℝ, |y| < 4⁻¹ → g y ^ 2 = 1 - 4 * y := fun y hy ↦ by
    have hq := TauCeti.tsum_catalan_mul_pow_sq_mul_add_one (R := ℝ)
      (by simpa [Real.norm_eq_abs] using hy)
    dsimp only [g] at *; linear_combination 4 * y * hq
  have hg_cont : ContinuousOn g (Set.Ioo (-4⁻¹) 4⁻¹) := continuousOn_const.sub
    ((continuousOn_const.mul continuousOn_id).mul continuousOn_catalanSeries)
  have hg_pos : ∀ y ∈ Set.Ioo (-4⁻¹ : ℝ) 4⁻¹, 0 < g y := fun y hy ↦ by
    by_contra hle; push Not at hle
    have hg0 : g 0 = 1 := by dsimp only [g]; simp
    rcases le_total 0 y with hy0 | hy0
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hy0
        (hg_cont.mono fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2, hy.2]⟩)
        ⟨hle, by linarith⟩
      have := hg_sq z (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2, hy.2]⟩)
      rw [hgz] at this; linarith [hz.2, hy.2]
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hy0
        (hg_cont.mono fun z hz ↦ ⟨by linarith [hz.1, hy.1], by linarith [hz.2]⟩)
        ⟨hle, by linarith⟩
      have := hg_sq z (abs_lt.mpr ⟨by linarith [hz.1, hy.1], by linarith [hz.2]⟩)
      rw [hgz] at this; linarith [hz.2]
  rw [← hg_sq x hx, Real.sqrt_sq (hg_pos x (abs_lt.mp hx)).le]

private lemma mul_div_add_sq_abs_lt {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    |z₂ * lam * mu / (lam + mu) ^ 2| < 4⁻¹ := by
  have hden_pos : 0 < (lam + mu) ^ 2 := by positivity
  rw [show z₂ * lam * mu / (lam + mu) ^ 2 = z₂ * (lam * mu / (lam + mu) ^ 2) by ring, abs_mul,
    abs_of_nonneg (div_nonneg (mul_pos hlam hmu).le hden_pos.le)]
  have hfac : lam * mu / (lam + mu) ^ 2 ≤ 4⁻¹ := by
    rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg (lam - mu)]
  exact (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right (abs_lt.mpr hz₂) (by norm_num)).trans_eq (one_mul _))

/-- Exact Catalan series formula for `charRoot1 lam mu z₂` on `(-1, 1)`. -/
theorem charRoot1_eq_mul_catalanSeries {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    charRoot1 lam mu z₂ =
      (z₂ * mu / (lam + mu)) *
        (∑' m : ℕ, (catalan m : ℝ) * (z₂ * lam * mu / (lam + mu) ^ 2) ^ m) := by
  let x : ℝ := z₂ * lam * mu / (lam + mu) ^ 2
  have hsum_pos : 0 < lam + mu := by positivity
  have hlin := catalanSeries_linear_eq (mul_div_add_sq_abs_lt hlam hmu hz₂)
  have hdisc : 1 - 4 * x = charDiscriminant lam mu z₂ / (lam + mu) ^ 2 := by
    rw [charDiscriminant_apply]; dsimp only [x]; field_simp
  rw [hdisc, Real.sqrt_div (charDiscriminant_pos_of_lt_one hlam hmu hz₂.2).le,
    Real.sqrt_sq hsum_pos.le] at hlin
  have hsqrt : Real.sqrt (charDiscriminant lam mu z₂) =
      (lam + mu) * (1 - 2 * x * ∑' m : ℕ, (catalan m : ℝ) * x ^ m) := by
    dsimp only [x]; rw [hlin, mul_div_cancel₀ _ hsum_pos.ne']
  rw [charRoot1_apply, hsqrt]; dsimp only [x]; field_simp; ring

/-- Power-series expansion `(charRoot1 lam mu z₂)^j = ∑' k, outbreakLimitCoeff lam mu j (j + k) *
z₂^(j + k)` (`HasSum` form) for `j ≥ 1` and `z₂ ∈ (-1, 1)` (`\label{p_0kinf}`). -/
theorem hasSum_outbreakLimitCoeff_z2 {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ outbreakLimitCoeff lam mu j (j + k) * z₂ ^ (j + k))
      ((charRoot1 lam mu z₂) ^ j) := by
  let x : ℝ := z₂ * lam * mu / (lam + mu) ^ 2
  have hx := mul_div_add_sq_abs_lt hlam hmu hz₂
  have hhas := ((summable_ballotDiff_mul_pow j hx).hasSum).mul_left ((z₂ * mu / (lam + mu)) ^ j)
  rw [ballotDiff_generating_eq hj hx, ← mul_pow,
    ← charRoot1_eq_mul_catalanSeries hlam hmu hz₂] at hhas
  rwa [show (fun m : ℕ ↦ (z₂ * mu / (lam + mu)) ^ j * ((ballotDiff (j + m) j : ℝ) * x ^ m)) =
      fun m : ℕ ↦ outbreakLimitCoeff lam mu j (j + m) * z₂ ^ (j + m) by
    ext m; have hlam0 := hlam.ne'; have hsum0 : lam + mu ≠ 0 := by positivity
    simp only [outbreakLimitCoeff_apply, x, div_pow, mul_pow, ← pow_mul, two_mul, pow_add]
    field_simp] at hhas

/-- `tsum` form of `hasSum_outbreakLimitCoeff_z2` (`\label{p_0kinf}`). -/
theorem charRoot1_pow_eq_tsum_outbreakLimitCoeff {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    (charRoot1 lam mu z₂) ^ j =
      ∑' k : ℕ, outbreakLimitCoeff lam mu j (j + k) * z₂ ^ (j + k) :=
  (hasSum_outbreakLimitCoeff_z2 hlam hmu hj hz₂).tsum_eq.symm

private lemma tendsto_stateProb_zero_exists {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {k : ℕ} (hk : j ≤ k) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧ Tendsto (fun t ↦ stateProb P X Y t 0 k) atTop (𝓝 L) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ stateProb P X Y s 0 k)
      (stateProb P X Y t 1 (k - 1) * mu) (Set.Ici 0) t := fun t ht ↦
    hasDerivWithinAt_stateProb_absorbing (fun _ ↦ lam) (mu := fun _ ↦ mu) ht hj hk
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t _ ↦ mul_nonneg (stateProb_nonneg P X Y t 1 (k - 1)) hmu.le)
  have hsp1 : ∀ t, stateProb P X Y t 0 k ≤ 1 := fun t ↦ by
    rw [stateProb_def]; exact measureReal_le_one
  have htend : Tendsto (fun t ↦ stateProb P X Y t 0 k) atTop
      (𝓝 (⨆ t, stateProb P X Y (max t 0) 0 k)) :=
    (tendsto_atTop_ciSup (fun t₁ t₂ h12 ↦
      hmono (le_max_right t₁ 0) (le_max_right t₂ 0) (max_le_max h12 le_rfl))
      ⟨1, by rintro _ ⟨t, rfl⟩; exact hsp1 _⟩).congr'
      (Filter.Eventually.mono (Filter.eventually_ge_atTop (0 : ℝ))
        fun t ht ↦ by simp [max_eq_left ht])
  exact ⟨_,
    ge_of_tendsto htend (Filter.Eventually.of_forall fun t ↦ stateProb_nonneg P X Y t 0 k),
    le_of_tendsto htend (Filter.Eventually.of_forall hsp1), htend⟩

private lemma bivariatePGF_zero_left_eq_tsum_shift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) (lam mu : ℝ → ℝ) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y lam mu j] {z₂ t : ℝ} (ht : 0 ≤ t) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y 0 z₂ t = ∑' k : ℕ, stateProb P X Y t 0 (j + k) * z₂ ^ (j + k) := by
  rw [bivariatePGF_def, ProbabilityTheory.jointPgf_zero_left_eq_tsum (μ := P)
    (IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y) (lam := lam) (mu := mu)
      (j := j) t ht).aemeasurable
    (IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y) (lam := lam) (mu := mu)
      (j := j) t ht).aemeasurable hz₂]
  simp_rw [← stateProb_def]; symm
  have hge : ∀ m, stateProb P X Y t 0 m ≠ 0 → j ≤ m := fun m hm ↦ by
    by_contra; exact hm (stateProb_eq_zero_of_lt lam mu j ht (by omega))
  refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ m.1 - j) ?_ (fun k hk ↦ ⟨⟨j + k, hk⟩, by simp⟩) ?_
  · rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h; dsimp only at h
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm₁ hm₂
    exact Subtype.ext (show m₁ = m₂ by have := hge m₁ hm₁.1; have := hge m₂ hm₂.1; omega)
  · rintro ⟨m, hm⟩; simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm
    simp [Nat.add_sub_of_le (hge m hm.1)]

private lemma outbreakLimitCoeff_le_two_pow {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j m : ℕ) : outbreakLimitCoeff lam mu j (j + m) ≤ 2 ^ j := by
  rw [outbreakLimitCoeff_apply]; have hsum_pos : 0 < lam + mu := by positivity
  have hratio : lam * mu / (lam + mu) ^ 2 ≤ 4⁻¹ := by
    rw [div_le_iff₀ (pow_pos hsum_pos 2)]; nlinarith [sq_nonneg (lam - mu)]
  have hlam0 := hlam.ne'; have hsum0 := hsum_pos.ne'
  rw [show (lam * mu / (lam + mu) ^ 2) ^ (j + m) * ((lam + mu) / lam) ^ j =
      (lam * mu / (lam + mu) ^ 2) ^ m * (mu / (lam + mu)) ^ j by
    simp only [div_pow, mul_pow, ← pow_mul, two_mul, pow_add]; field_simp]
  exact (mul_le_mul ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
    ((div_le_one hsum_pos).mpr (by linarith)))).trans (pow_le_pow_left₀ (by positivity) hratio m))
    (ballotDiff_le_two_pow_add j m) (Nat.cast_nonneg _) (by positivity)).trans_eq
    (by rw [← mul_assoc, mul_comm ((4⁻¹ : ℝ) ^ m), mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (by norm_num), one_pow, mul_one])

private lemma summable_shift_mul_pow {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ C)
    (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun m : ℕ ↦ f (k + m) * z ^ m) :=
  Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hf _).1 (pow_nonneg hz0 m))
    (fun m ↦ mul_le_mul_of_nonneg_right (hf _).2 (pow_nonneg hz0 m))
    ((summable_geometric_of_lt_one hz0 hz1).mul_left C)

private lemma tsum_mul_pow_eq_zero_add {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ C)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑' n : ℕ, f n * z ^ n) = f 0 + z * ∑' r : ℕ, f (r + 1) * z ^ r := by
  have h0 := summable_shift_mul_pow hf 0 hz0 hz1; simp only [zero_add] at h0
  have h1 : Summable (fun r : ℕ ↦ f (r + 1) * z ^ r) := by
    simpa only [add_comm 1] using summable_shift_mul_pow hf 1 hz0 hz1
  rw [h0.tsum_eq_zero_add, pow_zero, mul_one, ← h1.tsum_mul_left]
  congr 1; exact tsum_congr fun r ↦ by rw [pow_succ']; ring

private lemma tendsto_tsum_mul_pow_nhdsGT {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ C) :
    Tendsto (fun z : ℝ ↦ ∑' n : ℕ, f n * z ^ n) (𝓝[>] 0) (𝓝 (f 0)) := by
  rw [← tsum_ite_eq 0 (fun _ ↦ f 0)]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left C)
    (fun n ↦ by cases n with
      | zero => simp
      | succ n =>
        simpa [zero_pow (Nat.succ_ne_zero n)] using
          (((continuous_pow (n + 1)).continuousAt (x := (0 : ℝ))).tendsto.const_mul
            (f (n + 1))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2⁻¹)] with z hz n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf n).1 (pow_nonneg hz.1.le n))]
  exact mul_le_mul (hf n).2 (pow_le_pow_left₀ hz.1.le hz.2.le n) (pow_nonneg hz.1.le n)
    ((hf 0).1.trans (hf 0).2)

private lemma eq_of_tsum_mul_pow_eq {C : ℝ} (m : ℕ) :
    ∀ {a b : ℕ → ℝ}, (∀ n, 0 ≤ a n ∧ a n ≤ C) → (∀ n, 0 ≤ b n ∧ b n ≤ C) →
      (∀ z ∈ Set.Ioo (0 : ℝ) 2⁻¹, (∑' n : ℕ, a n * z ^ n) = ∑' n : ℕ, b n * z ^ n) →
      a m = b m := by
  have h0_fn : ∀ {a b : ℕ → ℝ}, (∀ n, 0 ≤ a n ∧ a n ≤ C) → (∀ n, 0 ≤ b n ∧ b n ≤ C) →
      (∀ z ∈ Set.Ioo (0 : ℝ) 2⁻¹, (∑' n : ℕ, a n * z ^ n) = ∑' n : ℕ, b n * z ^ n) →
      a 0 = b 0 := fun ha hb heq ↦
    tendsto_nhds_unique (tendsto_tsum_mul_pow_nhdsGT ha) ((tendsto_tsum_mul_pow_nhdsGT hb).congr'
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2⁻¹))
        fun z hz ↦ (heq z hz).symm))
  induction m with
  | zero => exact h0_fn
  | succ m ih =>
    intro a b ha hb heq
    refine ih (fun n ↦ ha (n + 1)) (fun n ↦ hb (n + 1)) fun z hz ↦ ?_
    have heqz := heq z hz
    rw [tsum_mul_pow_eq_zero_add ha hz.1.le (by linarith [hz.2]),
      tsum_mul_pow_eq_zero_add hb hz.1.le (by linarith [hz.2]), h0_fn ha hb heq] at heqz
    exact mul_left_cancel₀ hz.1.ne' (add_left_cancel heqz)

/-- **Outbreak size distribution limit (`\label{p_0kinf}`)**: for `λ, μ > 0` and `1 ≤ j ≤ k`,
`lim_{t → ∞} p_{0, k}(t) = (λ μ / (λ + μ)²)^k ((λ + μ) / λ)^j (C(2k - j - 1, k - 1) -
C(2k - j - 1, k))`. -/
theorem tendsto_stateProb_zero_const_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {k : ℕ} (hk : j ≤ k) :
    Tendsto (fun t ↦ stateProb P X Y t 0 k) atTop (𝓝 (outbreakLimitCoeff lam mu j k)) := by
  choose L hL_nn hL_le hL_tend using fun m : ℕ ↦
    tendsto_stateProb_zero_exists P X Y (lam := lam) hmu hj (Nat.le_add_right j m)
  have hL_bd : ∀ m, 0 ≤ L m ∧ L m ≤ 2 ^ j := fun m ↦
    ⟨hL_nn m, (hL_le m).trans (one_le_pow₀ (by norm_num))⟩
  have hO_bd : ∀ m, 0 ≤ outbreakLimitCoeff lam mu j (j + m) ∧
      outbreakLimitCoeff lam mu j (j + m) ≤ 2 ^ j := fun m ↦
    ⟨outbreakLimitCoeff_nonneg hlam hmu.le j (j + m), outbreakLimitCoeff_le_two_pow hlam hmu j m⟩
  have hpgf_lim : ∀ z₂ ∈ Set.Ioo (-1 : ℝ) 1,
      (∑' m : ℕ, L m * z₂ ^ (j + m)) = (charRoot1 lam mu z₂) ^ j := fun z₂ hz₂ ↦ by
    have hz_abs : |z₂| < 1 := abs_lt.mpr hz₂
    refine tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence
      (summable_geometric_of_lt_one (abs_nonneg _) hz_abs) (fun m ↦ (hL_tend m).mul_const _)
      (Filter.Eventually.mono (Filter.eventually_ge_atTop (0 : ℝ)) fun t _ m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stateProb_nonneg P X Y t 0 (j + m)),
          abs_pow]
        exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
          (by rw [stateProb_def]; exact measureReal_le_one)).trans
          (pow_le_pow_of_le_one (abs_nonneg _) hz_abs.le (Nat.le_add_left m j))))
      ((tendsto_constUnitPGF_zero_atTop hlam hmu hz₂.2.le j).congr'
        (Filter.Eventually.mono (Filter.eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
          rw [← bivariatePGF_const P X Y hlam hmu j ht (by norm_num) hz_abs.le,
            bivariatePGF_zero_left_eq_tsum_shift P X Y (fun _ ↦ lam) (fun _ ↦ mu) j ht
              hz_abs.le]))
  have hL_eq := eq_of_tsum_mul_pow_eq (k - j) hL_bd hO_bd fun z hz ↦ by
    have hz_Ioo : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h1 := hpgf_lim z hz_Ioo
    rw [charRoot1_pow_eq_tsum_outbreakLimitCoeff hlam hmu hj hz_Ioo] at h1
    have hpull : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ 2 ^ j) →
        (∑' m : ℕ, f m * z ^ (j + m)) = z ^ j * ∑' m : ℕ, f m * z ^ m := fun f hf ↦ by
      have hs := summable_shift_mul_pow hf 0 hz.1.le (by linarith [hz.2])
      simp only [zero_add] at hs; rw [← hs.tsum_mul_left]
      exact tsum_congr fun m ↦ by rw [pow_add]; ring
    rw [hpull _ hL_bd, hpull _ hO_bd] at h1
    exact mul_left_cancel₀ (pow_ne_zero j hz.1.ne') h1
  have htend := hL_tend (k - j); rwa [hL_eq, Nat.add_sub_of_le hk] at htend

private lemma tendsto_charRoot1_pow_nhdsLT (lam mu : ℝ) (j : ℕ) :
    Tendsto (fun z₂ : ℝ ↦ (charRoot1 lam mu z₂) ^ j) (𝓝[<] 1)
      (𝓝 ((charRoot1 lam mu 1) ^ j)) := by
  have hc : Continuous (fun z₂ : ℝ ↦ charRoot1 lam mu z₂) := by
    rw [charRoot1_def]; refine (continuous_const.sub (Real.continuous_sqrt.comp ?_)).div_const _
    simp only [charDiscriminant_def]
    exact continuous_const.sub
      (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const)
  exact ((hc.pow j).continuousAt.tendsto).mono_left nhdsWithin_le_nhds

private lemma tendsto_const_mul_pow_nhdsLT (c : ℝ) (n : ℕ) :
    Tendsto (fun z : ℝ ↦ c * z ^ n) (𝓝[<] 1) (𝓝 c) := by
  simpa only [one_pow, mul_one] using
    (((continuous_pow n).continuousAt (x := (1 : ℝ))).tendsto.const_mul c).mono_left
      nhdsWithin_le_nhds

/-- Summability of the limiting outbreak-size probabilities `∑' k, outbreakLimitCoeff lam mu j
(j + k)` for `λ, μ > 0` and `1 ≤ j`. -/
theorem summable_outbreakLimitCoeff {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) :
    Summable (fun k : ℕ ↦ outbreakLimitCoeff lam mu j (j + k)) := by
  refine summable_of_sum_range_le (c := (charRoot1 lam mu 1) ^ j)
    (fun k ↦ outbreakLimitCoeff_nonneg hlam hmu.le j (j + k)) fun N ↦ ?_
  have h_lhs : Tendsto (fun z₂ : ℝ ↦ ∑ k ∈ Finset.range N,
      outbreakLimitCoeff lam mu j (j + k) * z₂ ^ (j + k)) (𝓝[<] 1)
      (𝓝 (∑ k ∈ Finset.range N, outbreakLimitCoeff lam mu j (j + k))) := by
    induction N with
    | zero => simp
    | succ N ih =>
      simpa only [Finset.sum_range_succ] using ih.add (tendsto_const_mul_pow_nhdsLT _ (j + N))
  refine le_of_tendsto_of_tendsto h_lhs (tendsto_charRoot1_pow_nhdsLT lam mu j) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z₂ hz₂
  have hhas := hasSum_outbreakLimitCoeff_z2 hlam hmu hj ⟨by linarith [hz₂.1], hz₂.2⟩
  rw [← hhas.tsum_eq]
  exact hhas.summable.sum_le_tsum (Finset.range N) fun k _ ↦
    mul_nonneg (outbreakLimitCoeff_nonneg hlam hmu.le j (j + k)) (pow_nonneg hz₂.1.le _)

/-- **Agreement of outbreak-size sum and asymptotic absorption probability (`\label{p_0kinf}`,
`\label{limite-PAj}`)**: `∑' k, outbreakLimitCoeff lam mu j (j + k) = if lam > mu then
(mu / lam)^j else 1` for `λ, μ > 0` and `1 ≤ j`. -/
theorem tsum_outbreakLimitCoeff_eq_tendsto_absorptionProb {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) {j : ℕ} (hj : 1 ≤ j) :
    (∑' k : ℕ, outbreakLimitCoeff lam mu j (j + k)) =
      if lam > mu then (mu / lam) ^ j else 1 := by
  exact (tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence
    (summable_outbreakLimitCoeff hlam hmu hj) (fun k ↦ tendsto_const_mul_pow_nhdsLT _ (j + k))
    (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun z₂ hz₂ k ↦ by
      have hnn := outbreakLimitCoeff_nonneg hlam hmu.le j (j + k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_pow, abs_of_pos hz₂.1]
      exact mul_le_of_le_one_right hnn (pow_le_one₀ hz₂.1.le hz₂.2.le)))
    ((tendsto_charRoot1_pow_nhdsLT lam mu j).congr'
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun z₂ hz₂ ↦
        charRoot1_pow_eq_tsum_outbreakLimitCoeff hlam hmu hj ⟨by linarith [hz₂.1], hz₂.2⟩))).trans
    (charRoot1_one_pow hlam j)

/-- Agreement of the large-time limit of `∑_{k ≥ j} p_{0, k}(t)` with the limiting
outbreak-size sum `∑_{k ≥ j} lim_{t → ∞} p_{0, k}(t)` (`\label{p_0kinf}`,
`\label{limite-PAj}`). -/
theorem tendsto_tsum_stateProb_zero_const_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (fun t ↦ ∑' k : ℕ, stateProb P X Y t 0 (j + k)) atTop
      (𝓝 (∑' k : ℕ, outbreakLimitCoeff lam mu j (j + k))) := by
  rw [tsum_outbreakLimitCoeff_eq_tendsto_absorptionProb hlam hmu hj]
  exact (tendsto_absorptionProb_const_atTop P X Y hlam hmu j).congr'
    (Filter.Eventually.mono (Filter.eventually_ge_atTop (0 : ℝ)) fun t ht ↦
      absorptionProb_eq_tsum (lam := fun _ ↦ lam) (mu := fun _ ↦ mu) P X Y j ht)

end OutbreakLimit

/-! ### 4. Example 5.1 (`\label{fig:Figure9}`, `j = 1`) -/

section Example51

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Example 5.1 (`\label{fig:Figure9}`)**: for `j = 1` and constant rates `λ, μ > 0`,
`p_{0, 1}(t) = μ (1 - exp(-(λ + μ) t)) / (λ + μ)` for all `t ≥ 0`. -/
theorem stateProb_zero_one_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1]
    {t : ℝ} (ht : 0 ≤ t) :
    stateProb P X Y t 0 1 = mu * (1 - Real.exp (-(lam + mu) * t)) / (lam + mu) := by
  have hd_const : HasDerivAt (fun z₂ ↦ bivariatePGF P X Y 0 z₂ t)
      (mu * (1 - Real.exp (-(lam + mu) * t)) / (lam + mu)) 0 :=
    (hasDerivAt_constUnitPGF_zero_z2 hlam hmu).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
        fun z₂ hz₂ ↦ by
          dsimp only; rw [bivariatePGF_const P X Y hlam hmu 1 ht (by norm_num)
            (abs_le.mpr (Set.Ioo_subset_Icc_self hz₂)), pow_one])
  have hd_ser := hasDerivAt_bivariatePGF_z2 P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) 1 ht (z₁ := 0) (z₂ := 0)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, zero_lt_one⟩
  rw [tsum_eq_single (0, 1) (by rintro ⟨_ | n, _ | _ | k⟩ hne <;> simp_all)] at hd_ser
  simp only [pow_zero, mul_one, Nat.cast_one, Nat.sub_self] at hd_ser
  exact hd_ser.unique hd_const

/-- Strict monotonicity of `t ↦ p_{0, 1}(t)` on `[0, ∞)` in Example 5.1
(`\label{fig:Figure9}`). -/
theorem strictMonoOn_stateProb_zero_one_const_time (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1] :
    StrictMonoOn (fun t ↦ stateProb P X Y t 0 1) (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
  dsimp only
  rw [stateProb_zero_one_const P X Y hlam hmu ht₁, stateProb_zero_one_const P X Y hlam hmu ht₂]
  have hexp := Real.exp_lt_exp.mpr (by nlinarith : -(lam + mu) * t₂ < -(lam + mu) * t₁)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hmu) (by positivity)

private lemma stateProb_zero_one_formula_lt_of_mu_lt {lam mu₁ mu₂ t : ℝ} (hlam : 0 < lam)
    (hmu₁ : 0 < mu₁) (hmu12 : mu₁ < mu₂) (ht : 0 < t) :
    mu₁ * (1 - Real.exp (-(lam + mu₁) * t)) / (lam + mu₁) <
      mu₂ * (1 - Real.exp (-(lam + mu₂) * t)) / (lam + mu₂) := by
  have hmu₂ := hmu₁.trans hmu12; rw [mul_div_right_comm, mul_div_right_comm mu₂]
  refine mul_lt_mul'' (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    (by linarith [Real.exp_lt_exp.mpr (by nlinarith : -(lam + mu₂) * t < -(lam + mu₁) * t)])
    (by positivity)
    (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(lam + mu₁) * t < 0)])

private lemma stateProb_zero_one_formula_lt_of_lam_lt {lam₁ lam₂ mu t : ℝ} (hlam₁ : 0 < lam₁)
    (hlam12 : lam₁ < lam₂) (hmu : 0 < mu) (ht : 0 < t) :
    mu * (1 - Real.exp (-(lam₂ + mu) * t)) / (lam₂ + mu) <
      mu * (1 - Real.exp (-(lam₁ + mu) * t)) / (lam₁ + mu) := by
  have hlam₂ := hlam₁.trans hlam12
  let f : ℝ → ℝ := fun x ↦ (1 - Real.exp (-x)) / x
  have hanti : StrictAntiOn f (Set.Ioi 0) := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun x ↦ (Real.exp (-x) * x - (1 - Real.exp (-x))) / x ^ 2)
    ((continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
      continuousOn_id fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
    (fun x hx ↦ (((hasDerivAt_id x).neg.exp.const_sub 1).div (hasDerivAt_id x)
      (by simpa [interior_Ioi] using hx : 0 < x).ne').hasDerivWithinAt.congr_deriv
      (by dsimp; ring))
    fun x hx ↦ by
      have hx_pos : 0 < x := by simpa [interior_Ioi] using hx
      have := mul_inv_cancel₀ (Real.exp_pos x).ne'; rw [← Real.exp_neg] at this
      exact div_neg_of_neg_of_pos (by nlinarith [Real.add_one_lt_exp hx_pos.ne', Real.exp_pos x])
        (sq_pos_of_pos hx_pos)
  have h_eq : ∀ l : ℝ, 0 < l →
      mu * (1 - Real.exp (-(l + mu) * t)) / (l + mu) = (mu * t) * f ((l + mu) * t) := fun l _ ↦ by
    dsimp only [f]; rw [show -(l + mu) * t = -((l + mu) * t) by ring]
    field_simp [(by positivity : l + mu ≠ 0), ht.ne']
  rw [h_eq lam₂ hlam₂, h_eq lam₁ hlam₁]
  exact mul_lt_mul_of_pos_left (hanti (mul_pos (by positivity) ht) (mul_pos (by positivity) ht)
    (mul_lt_mul_of_pos_right (by linarith) ht)) (mul_pos hmu ht)

/-- Strict monotonicity of `p_{0, 1}(t)` in `μ` across constant-rate processes
(`\label{fig:Figure9}`). -/
theorem stateProb_zero_one_const_lt_of_mu_lt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (X₁ Y₁ : ℝ → Ω₁ → ℕ)
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] (X₂ Y₂ : ℝ → Ω₂ → ℕ)
    {lam mu₁ mu₂ t : ℝ} (hlam : 0 < lam) (hmu₁ : 0 < mu₁) (hmu12 : mu₁ < mu₂) (ht : 0 < t)
    [IsTwoDimBirthDeathProcess P₁ X₁ Y₁ (fun _ ↦ lam) (fun _ ↦ mu₁) 1]
    [IsTwoDimBirthDeathProcess P₂ X₂ Y₂ (fun _ ↦ lam) (fun _ ↦ mu₂) 1] :
    stateProb P₁ X₁ Y₁ t 0 1 < stateProb P₂ X₂ Y₂ t 0 1 := by
  rw [stateProb_zero_one_const P₁ X₁ Y₁ hlam hmu₁ ht.le,
    stateProb_zero_one_const P₂ X₂ Y₂ hlam (hmu₁.trans hmu12) ht.le]
  exact stateProb_zero_one_formula_lt_of_mu_lt hlam hmu₁ hmu12 ht

/-- Strict monotonicity of `μ ↦ p_{0, 1}(t)` on `(0, ∞)` (`\label{fig:Figure9}`). -/
theorem strictMonoOn_stateProb_zero_one_const_mu {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    StrictMonoOn (fun mu ↦
      stateProb (canonicalMeasure (fun _ ↦ lam) (fun _ ↦ max mu 0) continuousOn_const
        continuousOn_const (fun _ _ ↦ hlam.le) (fun _ _ ↦ le_max_right mu 0) 1)
        canonicalSpreaders canonicalInactives t 0 1) (Set.Ioi 0) := fun a ha b hb h ↦ by
  dsimp only; rw [stateProb_zero_one_const _ _ _ hlam (lt_of_lt_of_le ha (le_max_left a 0)) ht.le,
    stateProb_zero_one_const _ _ _ hlam (lt_of_lt_of_le hb (le_max_left b 0)) ht.le,
    max_eq_left ha.le, max_eq_left hb.le]
  exact stateProb_zero_one_formula_lt_of_mu_lt hlam ha h ht

/-- Strict antitonicity of `p_{0, 1}(t)` in `λ` across constant-rate processes
(`\label{fig:Figure9}`). -/
theorem stateProb_zero_one_const_lt_of_lam_lt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (X₁ Y₁ : ℝ → Ω₁ → ℕ)
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] (X₂ Y₂ : ℝ → Ω₂ → ℕ)
    {lam₁ lam₂ mu t : ℝ} (hlam₁ : 0 < lam₁) (hlam12 : lam₁ < lam₂) (hmu : 0 < mu) (ht : 0 < t)
    [IsTwoDimBirthDeathProcess P₁ X₁ Y₁ (fun _ ↦ lam₁) (fun _ ↦ mu) 1]
    [IsTwoDimBirthDeathProcess P₂ X₂ Y₂ (fun _ ↦ lam₂) (fun _ ↦ mu) 1] :
    stateProb P₂ X₂ Y₂ t 0 1 < stateProb P₁ X₁ Y₁ t 0 1 := by
  rw [stateProb_zero_one_const P₁ X₁ Y₁ hlam₁ hmu ht.le,
    stateProb_zero_one_const P₂ X₂ Y₂ (hlam₁.trans hlam12) hmu ht.le]
  exact stateProb_zero_one_formula_lt_of_lam_lt hlam₁ hlam12 hmu ht

/-- Strict antitonicity of `λ ↦ p_{0, 1}(t)` on `(0, ∞)` (`\label{fig:Figure9}`). -/
theorem strictAntiOn_stateProb_zero_one_const_lam {mu t : ℝ} (hmu : 0 < mu) (ht : 0 < t) :
    StrictAntiOn (fun lam ↦
      stateProb (canonicalMeasure (fun _ ↦ max lam 0) (fun _ ↦ mu) continuousOn_const
        continuousOn_const (fun _ _ ↦ le_max_right lam 0) (fun _ _ ↦ hmu.le) 1)
        canonicalSpreaders canonicalInactives t 0 1) (Set.Ioi 0) := fun a ha b hb h ↦ by
  dsimp only; rw [stateProb_zero_one_const _ _ _ (lt_of_lt_of_le hb (le_max_left b 0)) hmu ht.le,
    stateProb_zero_one_const _ _ _ (lt_of_lt_of_le ha (le_max_left a 0)) hmu ht.le,
    max_eq_left ha.le, max_eq_left hb.le]
  exact stateProb_zero_one_formula_lt_of_lam_lt ha h hmu ht

/-- Asymptotic limit `lim_{t → ∞} p_{0, 1}(t) = μ / (λ + μ)` (`\label{fig:Figure9}`). -/
theorem tendsto_stateProb_zero_one_const_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1] :
    Tendsto (fun t ↦ stateProb P X Y t 0 1) atTop (𝓝 (mu / (lam + mu))) := by
  have hexp0 : Tendsto (fun t ↦ Real.exp (-(lam + mu) * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (by positivity : 0 < lam + mu) tendsto_id))).congr
      fun t ↦ by dsimp only [Function.comp_def, id_eq]; ring_nf
  exact (by simpa only [sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul mu).div_const (lam + mu) :
    Tendsto (fun t ↦ mu * (1 - Real.exp (-(lam + mu) * t)) / (lam + mu)) atTop
      (𝓝 (mu / (lam + mu)))).congr' (Filter.Eventually.mono (Filter.eventually_ge_atTop (0 : ℝ))
        fun t ht ↦ (stateProb_zero_one_const P X Y hlam hmu ht).symm)

end Example51

end Papers.arxiv_2405_06123
