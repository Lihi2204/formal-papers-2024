module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02850.ConstellationBSC

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# 8-PSK Gray Constellation: Decision Regions, Output Symmetry, and Theorem 1

This module formalizes the concrete 8-PSK Gray-labeled constellation analysis of Theorem 1
(Section II-B.2 Eq. (7)) and Appendix A (Figure 4, Eqs. (29)–(33)) from De Boni Rovella et al.
(`arXiv:2403.02850v1`) inside `namespace Papers.«arxiv-2403.02850»`:

1. **Concrete 8-PSK Gray constellation (`psk8GrayConstellation`)**: unit-circle points
   `psk8Point k = exp(i (2k+1)π/8)` and 3-bit Gray labeling matching Figure 4 and Appendix A
   (conjugation at $s=0$, negation at $s=1$, quarter-turn rotation at $s=2$).
2. **Figure 4 decision-region equivalences**: both max-log (`psk8_approxDecisionRegion_ae_eq`) and
   **exact** bit-LLR (`psk8_exactDecisionRegion_ae_eq`) decision regions agree `volume`-a.e. with
   the geometric half-plane / double-cone regions `psk8DecisionRegion` for all $\sigma^2 > 0$.
3. **Unconditional Theorem 1 & continuous output symmetry**: measure-level `bernoulliMeasure`
   additive BSC equivalence (`psk8_bicmBlockHardDecisionMeasure_eq_pi_bernoulli`), discrete
   `symChannel` equivalence (`psk8_bicmHardDecisionPMF_exact_eq_symChannel`), zero boundary tie
   mass (`psk8_bicmLLRChannelMeasure_singleton_zero`), and continuous LLR output symmetry
   (`psk8_bicmLLRChannelMeasure_symm`).

## Main declarations

- `Papers.«arxiv-2403.02850».psk8GrayConstellation`,
  `Papers.«arxiv-2403.02850».psk8DecisionRegion`
- `Papers.«arxiv-2403.02850».psk8_approxDecisionRegion_ae_eq`,
  `Papers.«arxiv-2403.02850».psk8_exactDecisionRegion_ae_eq`
- `Papers.«arxiv-2403.02850».psk8_sum_integral_subconstellation_eq`,
  `Papers.«arxiv-2403.02850».psk8_bicmBlockHardDecisionMeasure_eq_pi_bernoulli`,
  `Papers.«arxiv-2403.02850».psk8_bicmLLRChannelMeasure_symm`,
  `Papers.«arxiv-2403.02850».psk8_bicmLLRChannelMeasure_singleton_zero`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section II-B.2, Theorem 1 (`\label{thm:binary_channel_model}`), Eq. (7):
  `psk8_bicmBlockHardDecisionMeasure_eq_pi_bernoulli`,
  `psk8_bicmHardDecisionPMF_exact_eq_symChannel`.
- Appendix A (`\label{app:proof_binary_channel_model}`), Figure 4 (`\label{fig:8-PSK-regions}`) and
  Eqs. (29)–(33): `psk8GrayConstellation`, `psk8DecisionRegion`,
  `psk8_sum_integral_subconstellation_eq`, `psk8_exactDecisionRegion_ae_eq`,
  `psk8_approxDecisionRegion_ae_eq`, `psk8_bicmLLRChannelMeasure_symm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal unitInterval

namespace Papers.arxiv_2403_02850

section PSK8

variable {n : ℕ}

/-- Real coordinate $\cos(\pi/8)$ for the 8-PSK unit-circle constellation. -/
noncomputable def psk8Cos : ℝ := Real.cos (Real.pi / 8)

/-- Real coordinate $\sin(\pi/8)$ for the 8-PSK unit-circle constellation. -/
noncomputable def psk8Sin : ℝ := Real.sin (Real.pi / 8)

theorem psk8Sin_pos : 0 < psk8Sin :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem psk8Sin_lt_psk8Cos : psk8Sin < psk8Cos := by
  unfold psk8Sin psk8Cos
  rw [← Real.sin_pi_div_two_sub]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem psk8Cos_pos : 0 < psk8Cos := psk8Sin_pos.trans psk8Sin_lt_psk8Cos

theorem psk8Cos_sq_add_psk8Sin_sq : psk8Cos ^ 2 + psk8Sin ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (Real.pi / 8)

/-- 8-PSK points on the complex unit circle at phases $(2k+1)\pi/8$. -/
noncomputable def psk8Point : Fin 8 → ℂ
  | 0 => ⟨psk8Cos, psk8Sin⟩   | 1 => ⟨psk8Sin, psk8Cos⟩
  | 2 => ⟨-psk8Sin, psk8Cos⟩  | 3 => ⟨-psk8Cos, psk8Sin⟩
  | 4 => ⟨-psk8Cos, -psk8Sin⟩ | 5 => ⟨-psk8Sin, -psk8Cos⟩
  | 6 => ⟨psk8Sin, -psk8Cos⟩  | 7 => ⟨psk8Cos, -psk8Sin⟩

theorem psk8Point_eq_exp (k : Fin 8) :
    psk8Point k = Complex.exp ((((2 * (k.val : ℝ) + 1) * Real.pi / 8) : ℝ) * Complex.I) := by
  have hexp : ∀ θ : ℝ, Complex.exp (θ * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := fun θ ↦
    Complex.ext (Complex.exp_ofReal_mul_I_re θ) (Complex.exp_ofReal_mul_I_im θ)
  rw [hexp]; fin_cases k <;> dsimp
  · simp [psk8Point, psk8Cos, psk8Sin]
  · rw [show (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by
        norm_num; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; rfl
  · rw [show (2 * 2 + 1) * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; rfl
  · rw [show (2 * 3 + 1) * Real.pi / 8 = Real.pi - Real.pi / 8 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub]; rfl
  · rw [show (2 * 4 + 1) * Real.pi / 8 = Real.pi / 8 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]; rfl
  · rw [show (2 * 5 + 1) * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; rfl
  · rw [show (2 * 6 + 1) * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      neg_neg]; rfl
  · rw [show (2 * 7 + 1) * Real.pi / 8 = Real.pi - Real.pi / 8 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_sub, Real.sin_pi_sub, neg_neg]; rfl

@[simp, grind =]
theorem norm_psk8Point (k : Fin 8) : ‖psk8Point k‖ = 1 := by
  rw [psk8Point_eq_exp, Complex.norm_exp_ofReal_mul_I]

theorem psk8Point_injective : Function.Injective psk8Point := by
  intro i j hij
  have hre := congrArg Complex.re hij; have him := congrArg Complex.im hij
  have hs := psk8Sin_pos; have hsc := psk8Sin_lt_psk8Cos
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; dsimp [psk8Point] at hre him; linarith)

@[simp, grind =]
theorem conj_psk8Point (k : Fin 8) : starRingEnd ℂ (psk8Point k) = psk8Point (7 - k) := by
  fin_cases k <;> apply Complex.ext <;> simp [psk8Point]

@[simp, grind =]
theorem neg_psk8Point (k : Fin 8) : -psk8Point k = psk8Point (k + 4) := by
  fin_cases k <;> apply Complex.ext <;> simp [psk8Point]

@[simp, grind =]
theorem mul_I_psk8Point (k : Fin 8) : psk8Point k * Complex.I = psk8Point (k + 2) := by
  fin_cases k <;> apply Complex.ext <;> simp [psk8Point]

/-- 3-bit Gray labeling table for 8-PSK: bit 0 separates upper/lower half-planes (conjugation),
bit 1 separates left/right half-planes (negation), and bit 2 separates
$|y.\mathrm{re}| < |y.\mathrm{im}|$ vs $|y.\mathrm{im}| < |y.\mathrm{re}|$ (quarter-turn rotation).
-/
def psk8IndexLabel : Fin 8 → Fin 3 → ZMod 2
  | 0 => ![0, 1, 1] | 1 => ![0, 1, 0] | 2 => ![0, 0, 0] | 3 => ![0, 0, 1]
  | 4 => ![1, 0, 1] | 5 => ![1, 0, 0] | 6 => ![1, 1, 0] | 7 => ![1, 1, 1]

private lemma psk8IndexLabel_injective : Function.Injective psk8IndexLabel := by
  have h : ∀ i j : Fin 8, psk8IndexLabel i = psk8IndexLabel j → i = j := by decide
  exact fun i j hij ↦ h i j hij

/-- 3-bit Gray labeling function on `ℂ` matching the 8-PSK decision regions. -/
noncomputable def psk8Label (x : ℂ) : Fin 3 → ZMod 2
  | 0 => if x.im < 0 then 1 else 0
  | 1 => if 0 < x.re then 1 else 0
  | 2 => if |x.im| < |x.re| then 1 else 0

@[simp, grind =]
theorem psk8Label_psk8Point (k : Fin 8) (s : Fin 3) :
    psk8Label (psk8Point k) s = psk8IndexLabel k s := by
  have hs := psk8Sin_pos; have hc := psk8Cos_pos; have hsc := psk8Sin_lt_psk8Cos
  fin_cases k <;> fin_cases s <;>
    simp [psk8Label, psk8Point, psk8IndexLabel, abs_neg, abs_of_pos hs, abs_of_pos hc,
      hs, hc, hsc, show ¬(0 < -psk8Sin) by linarith, show ¬(0 < -psk8Cos) by linarith,
      show ¬(psk8Sin < 0) by linarith, show ¬(psk8Cos < 0) by linarith,
      show -psk8Sin < 0 by linarith, show -psk8Cos < 0 by linarith,
      show ¬(psk8Cos < psk8Sin) by linarith]

/-- Finite set of all 8 constellation symbols of the 8-PSK constellation. -/
noncomputable def psk8Points : Finset ℂ := Finset.univ.image psk8Point

theorem psk8Points_card : psk8Points.card = 8 := by
  rw [psk8Points, Finset.card_image_of_injective _ psk8Point_injective, Finset.card_fin]

/-- Subset of indices `k : Fin 8` whose bit at position `s` equals `c`. -/
def psk8SubIdx (s : Fin 3) (c : ZMod 2) : Finset (Fin 8) :=
  Finset.univ.filter (fun k ↦ psk8IndexLabel k s = c)

/-- Concrete 8-PSK Gray constellation (`m = 3`) as a `ConstellationLabeling 3`. -/
noncomputable def psk8GrayConstellation : ConstellationLabeling 3 where
  m_pos := by norm_num
  points := psk8Points
  card_points := psk8Points_card
  label := psk8Label
  label_injOn := by
    intro x hx y hy hxy
    simp only [psk8Points, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hidx : psk8IndexLabel i = psk8IndexLabel j := by
      funext s; rw [← psk8Label_psk8Point i s, ← psk8Label_psk8Point j s, hxy]
    rw [psk8IndexLabel_injective hidx]

theorem psk8_subconstellation_eq_image (s : Fin 3) (c : ZMod 2) :
    psk8GrayConstellation.subconstellation s c = (psk8SubIdx s c).image psk8Point := by
  classical
  rw [subconstellation_def]
  change (psk8Points.filter (fun x ↦ psk8Label x s = c)) = _
  rw [psk8Points, Finset.filter_image]
  congr 1; ext k; simp [psk8SubIdx]

private lemma psk8_symm_of_perm (s : Fin 3) (f : ℂ ≃ₗᵢ[ℝ] ℂ) (perm : Fin 8 → Fin 8)
    (hT : ∀ k, f (psk8Point k) = psk8Point (perm k))
    (h0 : (psk8SubIdx s 0).image perm = psk8SubIdx s 1)
    (h1 : (psk8SubIdx s 1).image perm = psk8SubIdx s 0) :
    IsPositionSymmetry psk8GrayConstellation s f := by
  classical
  have him : ∀ c, (psk8GrayConstellation.subconstellation s c).image f =
      ((psk8SubIdx s c).image perm).image psk8Point := fun c ↦ by
    rw [psk8_subconstellation_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun k _ ↦ hT k
  rw [isPositionSymmetry_iff, him 0, h0, him 1, h1, psk8_subconstellation_eq_image,
    psk8_subconstellation_eq_image]
  exact ⟨rfl, rfl⟩

theorem psk8_isPositionSymmetry_bit0 :
    IsPositionSymmetry psk8GrayConstellation 0 Complex.conjLIE :=
  psk8_symm_of_perm 0 Complex.conjLIE (7 - ·) (fun k ↦ conj_psk8Point k) (by decide) (by decide)

theorem psk8_isPositionSymmetry_bit1 :
    IsPositionSymmetry psk8GrayConstellation 1 (LinearIsometryEquiv.neg ℝ (E := ℂ)) :=
  psk8_symm_of_perm 1 (LinearIsometryEquiv.neg ℝ) (· + 4) (fun k ↦ neg_psk8Point k)
    (by decide) (by decide)

theorem psk8_isPositionSymmetry_bit2 :
    IsPositionSymmetry psk8GrayConstellation 2 mulILIE :=
  psk8_symm_of_perm 2 mulILIE (· + 2) (fun k ↦ mul_I_psk8Point k) (by decide) (by decide)

/-- Decision regions $\mathcal{Y}_b^s$ for 8-PSK Gray labeling (Figure 4). -/
def psk8DecisionRegion : Fin 3 → ZMod 2 → Set ℂ
  | 0, c => if c = 0 then {y : ℂ | 0 < y.im} else {y : ℂ | y.im < 0}
  | 1, c => if c = 0 then {y : ℂ | y.re < 0} else {y : ℂ | 0 < y.re}
  | 2, c => if c = 0 then {y : ℂ | |y.re| < |y.im|} else {y : ℂ | |y.im| < |y.re|}

@[simp, grind =]
theorem psk8DecisionRegion_def (s : Fin 3) (c : ZMod 2) :
    psk8DecisionRegion s c = match s with
      | 0 => if c = 0 then {y : ℂ | 0 < y.im} else {y : ℂ | y.im < 0}
      | 1 => if c = 0 then {y : ℂ | y.re < 0} else {y : ℂ | 0 < y.re}
      | 2 => if c = 0 then {y : ℂ | |y.re| < |y.im|} else {y : ℂ | |y.im| < |y.re|} := by
  fin_cases s <;> rfl

theorem psk8_sum_integral_subconstellation_eq (σSq : ℝ) (s : Fin 3) :
    (∑ x ∈ psk8GrayConstellation.subconstellation s 0,
        ∫ y in psk8DecisionRegion s 0, complexGaussianPDF σSq x y) =
      ∑ x ∈ psk8GrayConstellation.subconstellation s 1,
        ∫ y in psk8DecisionRegion s 1, complexGaussianPDF σSq x y := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  fin_cases s
  · exact sum_integral_subconstellation_eq_of_isometry psk8GrayConstellation σSq
      psk8DecisionRegion 0 Complex.conjLIE psk8_isPositionSymmetry_bit0.1
      (ae_of_all _ fun y ↦ by simp [psk8DecisionRegion, h10])
  · exact sum_integral_subconstellation_eq_of_isometry psk8GrayConstellation σSq
      psk8DecisionRegion 1 (LinearIsometryEquiv.neg ℝ (E := ℂ)) psk8_isPositionSymmetry_bit1.1
      (ae_of_all _ fun y ↦ by simp [psk8DecisionRegion, h10])
  · exact sum_integral_subconstellation_eq_of_isometry psk8GrayConstellation σSq
      psk8DecisionRegion 2 mulILIE psk8_isPositionSymmetry_bit2.1
      (ae_of_all _ fun y ↦ by simp [psk8DecisionRegion, h10])

/-- Diagonal boundary lines $|y.\mathrm{re}| = |y.\mathrm{im}|$ have zero planar Lebesgue volume. -/
theorem volume_setOf_abs_re_eq_abs_im : volume {y : ℂ | |y.re| = |y.im|} = 0 := by
  have hsub : {y : ℂ | |y.re| = |y.im|} ⊆
      {y : ℂ | y.im = y.re} ∪ {y : ℂ | y.im = -y.re} := fun y hy ↦ by
    rcases abs_eq_abs.mp hy with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by change y.im = -y.re; linarith)
  have hdiag : ∀ sgn : ℝ, volume {y : ℂ | y.im = sgn * y.re} = 0 := fun sgn ↦ by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = sgn * p.1}
    have hS : MeasurableSet S :=
      (isClosed_eq continuous_snd (continuous_const.mul continuous_fst)).measurableSet
    have hprod : (volume.prod volume) S = 0 := by
      refine Measure.measure_prod_null_of_ae_null hS (ae_of_all _ fun x ↦ ?_)
      simp only [S, Set.preimage_ofPred_eq, Pi.zero_apply,
        Set.ofPred_eq_eq_singleton, measure_singleton]
    have ht := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv S
    simpa only [S, Set.preimage_ofPred_eq, Complex.measurableEquivRealProd_apply] using
      ht.trans hprod
  have h0 := hdiag 1
  have h1 := hdiag (-1)
  simp only [one_mul, neg_one_mul] at h0 h1
  exact measure_mono_null hsub (measure_union_null h0 h1)

private lemma zmod2_cases_psk8 (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private lemma psk8SubIdx_00 : psk8SubIdx 0 0 = {0, 1, 2, 3} := by decide
private lemma psk8SubIdx_10 : psk8SubIdx 1 0 = {2, 3, 4, 5} := by decide
private lemma psk8SubIdx_11 : psk8SubIdx 1 1 = {0, 1, 6, 7} := by decide
private lemma psk8SubIdx_20 : psk8SubIdx 2 0 = {1, 2, 5, 6} := by decide
private lemma psk8SubIdx_21 : psk8SubIdx 2 1 = {0, 3, 4, 7} := by decide

private lemma psk8_region_cov_null (s : Fin 3) :
    volume (psk8DecisionRegion s 0 ∪ psk8DecisionRegion s 1)ᶜ = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hm {S : Set ℂ} (hS : volume S = 0)
      (h : ∀ y, y ∉ psk8DecisionRegion s 0 → y ∉ psk8DecisionRegion s 1 → y ∈ S) :
      volume (psk8DecisionRegion s 0 ∪ psk8DecisionRegion s 1)ᶜ = 0 :=
    measure_mono_null (t := S) (fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hy; exact h y hy.1 hy.2) hS
  fin_cases s
  · exact hm (Complex.volume_setOf_im_eq 0) fun y h0 h1 ↦ by
      simp only [psk8DecisionRegion, h10, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at h0 h1
      exact le_antisymm h0 h1
  · exact hm (Complex.volume_setOf_re_eq 0) fun y h0 h1 ↦ by
      simp only [psk8DecisionRegion, h10, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at h0 h1
      exact le_antisymm h1 h0
  · exact hm volume_setOf_abs_re_eq_abs_im fun y h0 h1 ↦ by
      simp only [psk8DecisionRegion, h10, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at h0 h1
      exact le_antisymm h1 h0

private lemma psk8_ae_eq_of_partition {reg : ZMod 2 → Set ℂ} {S0 S1 : Set ℂ}
    (h01 : ∀ y ∈ S0, y ∈ reg 0) (h11 : ∀ y ∈ S1, y ∈ reg 1)
    (hdisj : ∀ y, y ∈ reg 0 → y ∈ reg 1 → False) (hcov : volume (S0 ∪ S1)ᶜ = 0) :
    reg 0 =ᵐ[volume] S0 ∧ reg 1 =ᵐ[volume] S1 :=
  ⟨ae_eq_set.mpr ⟨measure_mono_null (t := (S0 ∪ S1)ᶜ)
      (fun y ⟨h0, hn⟩ hu ↦ Or.elim hu hn fun h ↦ hdisj y h0 (h11 y h)) hcov,
    measure_mono_null (t := ∅) (fun y ⟨hy, hn⟩ ↦ hn (h01 y hy)) measure_empty⟩,
  ae_eq_set.mpr ⟨measure_mono_null (t := (S0 ∪ S1)ᶜ)
      (fun y ⟨h1, hn⟩ hu ↦ Or.elim hu (fun h ↦ hdisj y (h01 y h) h1) hn) hcov,
    measure_mono_null (t := ∅) (fun y ⟨hy, hn⟩ ↦ hn (h11 y hy)) measure_empty⟩⟩

private lemma psk8_lt_of_re_im {y : ℂ} (h : 0 < y.im) :
    minSqDist (psk8GrayConstellation.subconstellation 0 0) y <
      minSqDist (psk8GrayConstellation.subconstellation 0 1) y := by
  classical
  obtain ⟨x1, hx1, hmin1⟩ :=
    exists_mem_eq_minSqDist (subconstellation_nonempty psk8GrayConstellation 0 1) y
  have hconj_mem : Complex.conjLIE x1 ∈ psk8GrayConstellation.subconstellation 0 0 := by
    rw [← psk8_isPositionSymmetry_bit0.2]; exact Finset.mem_image_of_mem _ hx1
  have hx1_im : x1.im < 0 := by
    rw [psk8_subconstellation_eq_image, Finset.mem_image] at hx1
    obtain ⟨k, hk, rfl⟩ := hx1
    have h0 : psk8IndexLabel k 0 = 1 := (Finset.mem_filter.mp hk).2
    have hps := psk8Sin_pos; have hpc := psk8Cos_pos
    fin_cases k <;> simp_all [psk8IndexLabel, psk8Point]
  have hlt : ‖y - Complex.conjLIE x1‖ ^ 2 < ‖y - x1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im]; nlinarith
  exact (minSqDist_le_of_mem hconj_mem y).trans_lt (hmin1 ▸ hlt)

private lemma psk8_lt_of_neg_re {y : ℂ} (h : y.re < 0) :
    minSqDist (psk8GrayConstellation.subconstellation 1 0) y <
      minSqDist (psk8GrayConstellation.subconstellation 1 1) y := by
  classical
  obtain ⟨x1, hx1, hmin1⟩ :=
    exists_mem_eq_minSqDist (subconstellation_nonempty psk8GrayConstellation 1 1) y
  rw [psk8_subconstellation_eq_image, psk8SubIdx_11, Finset.mem_image] at hx1
  obtain ⟨k, hk, rfl⟩ := hx1
  have hk1 : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; exact hk
  have hps := psk8Sin_pos; have hpc := psk8Cos_pos
  have hrefl : ⟨-(psk8Point k).re, (psk8Point k).im⟩ ∈
      psk8GrayConstellation.subconstellation 1 0 := by
    rw [psk8_subconstellation_eq_image, psk8SubIdx_10, Finset.mem_image]
    rcases hk1 with rfl | rfl | rfl | rfl
    · exact ⟨3, by simp, Complex.ext (by simp [psk8Point]) rfl⟩
    · exact ⟨2, by simp, Complex.ext (by simp [psk8Point]) rfl⟩
    · exact ⟨5, by simp, Complex.ext (by simp [psk8Point]) rfl⟩
    · exact ⟨4, by simp, Complex.ext (by simp [psk8Point]) rfl⟩
  have hx1_re : 0 < (psk8Point k).re := by
    rcases hk1 with rfl | rfl | rfl | rfl <;> simp only [psk8Point] <;> positivity
  have hlt : ‖y - ⟨-(psk8Point k).re, (psk8Point k).im⟩‖ ^ 2 < ‖y - psk8Point k‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; nlinarith
  exact (minSqDist_le_of_mem hrefl y).trans_lt (hmin1 ▸ hlt)

private lemma psk8_lt_of_abs_re_lt_im {y : ℂ} (h : |y.re| < |y.im|) :
    minSqDist (psk8GrayConstellation.subconstellation 2 0) y <
      minSqDist (psk8GrayConstellation.subconstellation 2 1) y := by
  classical
  have hps := psk8Sin_pos; have hpc := psk8Cos_pos; have hsc := psk8Sin_lt_psk8Cos
  obtain ⟨x1, hx1, hmin1⟩ :=
    exists_mem_eq_minSqDist (subconstellation_nonempty psk8GrayConstellation 2 1) y
  have h20 : psk8GrayConstellation.subconstellation 2 0 =
      {psk8Point 1, psk8Point 2, psk8Point 5, psk8Point 6} := by
    rw [psk8_subconstellation_eq_image, psk8SubIdx_20]; simp [Finset.image_insert]
  have h21 : psk8GrayConstellation.subconstellation 2 1 =
      {psk8Point 0, psk8Point 3, psk8Point 4, psk8Point 7} := by
    rw [psk8_subconstellation_eq_image, psk8SubIdx_21]; simp [Finset.image_insert]
  rw [h21] at hx1
  have habs_lt : (|y.re| - psk8Sin) ^ 2 + (|y.im| - psk8Cos) ^ 2 <
      (|y.re| - psk8Cos) ^ 2 + (|y.im| - psk8Sin) ^ 2 := by nlinarith
  have hsq : ∀ z : ℂ, ‖y - z‖ ^ 2 = (y.re - z.re) ^ 2 + (y.im - z.im) ^ 2 := fun z ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hle_best : minSqDist (psk8GrayConstellation.subconstellation 2 0) y ≤
      (|y.re| - psk8Sin) ^ 2 + (|y.im| - psk8Cos) ^ 2 := by
    have hpt (k : Fin 8) (hk : psk8Point k ∈ psk8GrayConstellation.subconstellation 2 0)
        (hr : (y.re - (psk8Point k).re) ^ 2 = (|y.re| - psk8Sin) ^ 2)
        (hi : (y.im - (psk8Point k).im) ^ 2 = (|y.im| - psk8Cos) ^ 2) :
        minSqDist (psk8GrayConstellation.subconstellation 2 0) y ≤
          (|y.re| - psk8Sin) ^ 2 + (|y.im| - psk8Cos) ^ 2 :=
      (minSqDist_le_of_mem hk y).trans_eq (by rw [hsq, hr, hi])
    rcases le_or_gt 0 y.re with hr | hr <;> rcases le_or_gt 0 y.im with hi | hi
    · exact hpt 1 (by rw [h20]; simp) (by simp [psk8Point, abs_of_nonneg hr])
        (by simp [psk8Point, abs_of_nonneg hi])
    · exact hpt 6 (by rw [h20]; simp) (by simp [psk8Point, abs_of_nonneg hr])
        (by simp [psk8Point, abs_of_neg hi]; ring)
    · exact hpt 2 (by rw [h20]; simp) (by simp [psk8Point, abs_of_neg hr]; ring)
        (by simp [psk8Point, abs_of_nonneg hi])
    · exact hpt 5 (by rw [h20]; simp) (by simp [psk8Point, abs_of_neg hr]; ring)
        (by simp [psk8Point, abs_of_neg hi]; ring)
  have hsub_sq (a b : ℝ) : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b, le_abs_self (a * b), abs_mul a b]
  have hx_cases : x1 = psk8Point 0 ∨ x1 = psk8Point 3 ∨
      x1 = psk8Point 4 ∨ x1 = psk8Point 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1; exact hx1
  have hax : |x1.re| = psk8Cos ∧ |x1.im| = psk8Sin := by
    rcases hx_cases with rfl | rfl | rfl | rfl <;> simp [psk8Point, abs_of_pos hps, abs_of_pos hpc]
  have hge_x1 : (|y.re| - psk8Cos) ^ 2 + (|y.im| - psk8Sin) ^ 2 ≤ ‖y - x1‖ ^ 2 := by
    have h1 := hsub_sq y.re x1.re; have h2 := hsub_sq y.im x1.im
    rw [hax.1] at h1; rw [hax.2] at h2; rw [hsq]; linarith
  linarith

private lemma psk8_approx_partition {σSq : ℝ} (hσ : 0 < σSq) {s : Fin 3} {f : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hf : IsPositionSymmetry psk8GrayConstellation s f)
    (h0 : ∀ y ∈ psk8DecisionRegion s 0,
      minSqDist (psk8GrayConstellation.subconstellation s 0) y <
        minSqDist (psk8GrayConstellation.subconstellation s 1) y)
    (h1 : ∀ y ∈ psk8DecisionRegion s 1, f y ∈ psk8DecisionRegion s 0) (b : ZMod 2) :
    approxDecisionRegion psk8GrayConstellation σSq s b =ᵐ[volume] psk8DecisionRegion s b := by
  have hdisj : ∀ y, y ∈ approxDecisionRegion psk8GrayConstellation σSq s 0 →
      y ∈ approxDecisionRegion psk8GrayConstellation σSq s 1 → False := fun y ha hb ↦
    zero_ne_one (ha.symm.trans hb)
  have hneg : ∀ y ∈ psk8DecisionRegion s 1, approxBitLLR psk8GrayConstellation σSq s y < 0 := by
    intro y hy
    have hap : 0 < approxBitLLR psk8GrayConstellation σSq s (f y) :=
      mul_pos (one_div_pos.mpr hσ) (sub_pos.mpr (h0 (f y) (h1 y hy)))
    rw [approxBitLLR_isometry_neg psk8GrayConstellation σSq s hf] at hap
    exact neg_pos.mp hap
  have hp := psk8_ae_eq_of_partition
    (fun y hy ↦ (mem_approxDecisionRegion_zero_iff _ hσ s y).mpr (h0 y hy).le)
    (fun y hy ↦ (mem_approxDecisionRegion_iff _ _ s 1 y).mpr
      ((llrHardDecision_eq_one_iff _).mpr (hneg y hy))) hdisj (psk8_region_cov_null s)
  rcases zmod2_cases_psk8 b with rfl | rfl <;> [exact hp.1; exact hp.2]

/-- For every $\sigma^2 > 0$, bit $s \in \mathrm{Fin}\ 3$, and $b \in \mathrm{ZMod}\ 2$, the
max-log approximate decision region of `psk8GrayConstellation` agrees `volume`-a.e. with
`psk8DecisionRegion s b`. -/
theorem psk8_approxDecisionRegion_ae_eq {σSq : ℝ} (hσ : 0 < σSq) (s : Fin 3) (b : ZMod 2) :
    approxDecisionRegion psk8GrayConstellation σSq s b =ᵐ[volume] psk8DecisionRegion s b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  fin_cases s
  · exact psk8_approx_partition hσ psk8_isPositionSymmetry_bit0
      (fun _ hy ↦ psk8_lt_of_re_im hy) (fun _ hy ↦ by simpa [h10] using hy) b
  · exact psk8_approx_partition hσ psk8_isPositionSymmetry_bit1
      (fun _ hy ↦ psk8_lt_of_neg_re hy) (fun _ hy ↦ by simpa [h10] using hy) b
  · exact psk8_approx_partition hσ psk8_isPositionSymmetry_bit2
      (fun _ hy ↦ psk8_lt_of_abs_re_lt_im hy) (fun y hy ↦ by
        simp only [psk8DecisionRegion, h10, ↓reduceIte, Set.mem_ofPred_eq, mulILIE_apply,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub,
          Complex.mul_im, add_zero, abs_neg] at hy ⊢; exact hy) b

private lemma psk8_cosh_sum_bit2 {σSq : ℝ} (hσ : 0 < σSq) (y : ℂ) :
    (∑ x ∈ psk8GrayConstellation.subconstellation 2 0, complexGaussianPDF σSq x y) =
      (1 / (Real.pi * σSq)) * Real.exp (- (‖y‖ ^ 2 + 1) / σSq) *
        (4 * Real.cosh ((2 / σSq) * psk8Sin * |y.re|) *
          Real.cosh ((2 / σSq) * psk8Cos * |y.im|)) ∧
    (∑ x ∈ psk8GrayConstellation.subconstellation 2 1, complexGaussianPDF σSq x y) =
      (1 / (Real.pi * σSq)) * Real.exp (- (‖y‖ ^ 2 + 1) / σSq) *
        (4 * Real.cosh ((2 / σSq) * psk8Cos * |y.re|) *
          Real.cosh ((2 / σSq) * psk8Sin * |y.im|)) := by
  have hexp_sq (x : ℂ) (hx : ‖x‖ ^ 2 = 1) :
      complexGaussianPDF σSq x y = (1 / (Real.pi * σSq)) * Real.exp (- (‖y‖ ^ 2 + 1) / σSq) *
        Real.exp ((2 / σSq) * (y.re * x.re + y.im * x.im)) := by
    rw [complexGaussianPDF_of_pos hσ]
    have hnorm : ‖y - x‖ ^ 2 = (‖y‖ ^ 2 + 1) - 2 * (y.re * x.re + y.im * x.im) := by
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        simp only [Complex.sq_norm, Complex.normSq_apply]; ring
      have h1 := hsq (y - x); have h2 := hsq y; have h3 := hsq x
      simp only [Complex.sub_re, Complex.sub_im] at h1; linarith
    rw [hnorm, show -((‖y‖ ^ 2 + 1) - 2 * (y.re * x.re + y.im * x.im)) / σSq =
      (- (‖y‖ ^ 2 + 1) / σSq) + ((2 / σSq) * (y.re * x.re + y.im * x.im)) by ring, Real.exp_add]
    ring
  have hcos_pair (u v : ℝ) : Real.exp (u + v) + Real.exp (-u + v) +
      Real.exp (-u + -v) + Real.exp (u + -v) = 4 * Real.cosh |u| * Real.cosh |v| := by
    rw [Real.cosh_abs, Real.cosh_abs, Real.cosh_eq, Real.cosh_eq]; simp only [Real.exp_add]; ring
  have h4 : ∀ k : Fin 8, ‖psk8Point k‖ ^ 2 = 1 := fun k ↦ by rw [norm_psk8Point, one_pow]
  have hquad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k₁ k₂ k₃ k₄ : Fin 8} {S : Finset ℂ}
      (hS : S = {psk8Point k₁, psk8Point k₂, psk8Point k₃, psk8Point k₄})
      (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h14 : k₁ ≠ k₄)
      (h23 : k₂ ≠ k₃) (h24 : k₂ ≠ k₄) (h34 : k₃ ≠ k₄)
      (he : Real.exp (2 / σSq * (y.re * (psk8Point k₁).re + y.im * (psk8Point k₁).im)) +
            (Real.exp (2 / σSq * (y.re * (psk8Point k₂).re + y.im * (psk8Point k₂).im)) +
            (Real.exp (2 / σSq * (y.re * (psk8Point k₃).re + y.im * (psk8Point k₃).im)) +
             Real.exp (2 / σSq * (y.re * (psk8Point k₄).re + y.im * (psk8Point k₄).im)))) =
          Real.exp (2 / σSq * y.re * a + 2 / σSq * y.im * b) +
            Real.exp (-(2 / σSq * y.re * a) + 2 / σSq * y.im * b) +
            Real.exp (-(2 / σSq * y.re * a) + -(2 / σSq * y.im * b)) +
            Real.exp (2 / σSq * y.re * a + -(2 / σSq * y.im * b))) :
      (∑ x ∈ S, complexGaussianPDF σSq x y) =
        (1 / (Real.pi * σSq)) * Real.exp (- (‖y‖ ^ 2 + 1) / σSq) *
          (4 * Real.cosh (2 / σSq * a * |y.re|) * Real.cosh (2 / σSq * b * |y.im|)) := by
    rw [hS, Finset.sum_insert (by simp [psk8Point_injective.eq_iff, h12, h13, h14]),
      Finset.sum_insert (by simp [psk8Point_injective.eq_iff, h23, h24]),
      Finset.sum_insert (by simp [psk8Point_injective.eq_iff, h34]), Finset.sum_singleton]
    simp_rw [hexp_sq _ (h4 _)]
    have ha' : 0 < 2 / σSq * a := mul_pos (div_pos two_pos hσ) ha
    have hb' : 0 < 2 / σSq * b := mul_pos (div_pos two_pos hσ) hb
    rw [← mul_add, ← mul_add, ← mul_add, he, ← abs_of_pos ha', ← abs_mul,
      ← abs_of_pos hb', ← abs_mul,
      show |2 / σSq * a * y.re| = |2 / σSq * y.re * a| by congr 1; ring,
      show |2 / σSq * b * y.im| = |2 / σSq * y.im * b| by congr 1; ring, ← hcos_pair]
  have h20 : psk8GrayConstellation.subconstellation 2 0 =
      {psk8Point 1, psk8Point 2, psk8Point 5, psk8Point 6} := by
    rw [psk8_subconstellation_eq_image, psk8SubIdx_20]; simp [Finset.image_insert]
  have h21 : psk8GrayConstellation.subconstellation 2 1 =
      {psk8Point 0, psk8Point 3, psk8Point 4, psk8Point 7} := by
    rw [psk8_subconstellation_eq_image, psk8SubIdx_21]; simp [Finset.image_insert]
  refine ⟨hquad psk8Sin_pos psk8Cos_pos h20 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_,
    hquad psk8Cos_pos psk8Sin_pos h21 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_⟩
  · simp only [psk8Point]; rw [← add_assoc, ← add_assoc]
    congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;> (congr 1; ring)
  · simp only [psk8Point]; rw [← add_assoc, ← add_assoc]
    congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;> (congr 1; ring)

private lemma strictMonoOn_log_cosh_diff {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    StrictMonoOn (fun t : ℝ ↦ Real.log (Real.cosh (α * t)) - Real.log (Real.cosh (β * t)))
      (Set.Ici 0) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (Real.cosh (α * t)) - Real.log (Real.cosh (β * t))
  have hg_cont : Continuous g :=
    (Continuous.log (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      fun _ ↦ (Real.cosh_pos _).ne').sub
      (Continuous.log (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        fun _ ↦ (Real.cosh_pos _).ne')
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hd (c : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cosh (c * x)))
      (Real.sinh (c * t) * c / Real.cosh (c * t)) t :=
    ((Real.hasDerivAt_cosh (c * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul c)).log (Real.cosh_pos _).ne'
  have hg_deriv : deriv g t =
      Real.sinh (α * t) * α / Real.cosh (α * t) -
        Real.sinh (β * t) * β / Real.cosh (β * t) := (hd α |>.sub (hd β)).deriv
  change 0 < deriv g t
  rw [hg_deriv]
  have hca := Real.cosh_pos (α * t); have hcb := Real.cosh_pos (β * t)
  have hsa : 0 < Real.sinh (α * t) := Real.sinh_pos_iff.mpr (mul_pos (hβ.trans hβα) ht)
  have hsd : 0 < Real.sinh (α * t - β * t) :=
    Real.sinh_pos_iff.mpr (sub_pos.mpr (mul_lt_mul_of_pos_right hβα ht))
  have hnum : 0 < α * Real.sinh (α * t) * Real.cosh (β * t) -
      β * Real.sinh (β * t) * Real.cosh (α * t) := by
    have h1 := mul_pos hβ (Real.sinh_sub (α * t) (β * t) ▸ hsd)
    have h2 := mul_pos (sub_pos.mpr hβα) (mul_pos hsa hcb)
    linarith
  calc 0 < (α * Real.sinh (α * t) * Real.cosh (β * t) -
        β * Real.sinh (β * t) * Real.cosh (α * t)) / (Real.cosh (α * t) * Real.cosh (β * t)) :=
      div_pos hnum (mul_pos hca hcb)
    _ = Real.sinh (α * t) * α / Real.cosh (α * t) -
        Real.sinh (β * t) * β / Real.cosh (β * t) := by field_simp [hca.ne', hcb.ne']

private lemma psk8_pdf_le_of_sq {σSq : ℝ} (hσ : 0 < σSq) {x₁ x₂ y : ℂ}
    (h : ‖y - x₁‖ ^ 2 ≤ ‖y - x₂‖ ^ 2) :
    complexGaussianPDF σSq x₂ y ≤ complexGaussianPDF σSq x₁ y := by
  rw [complexGaussianPDF_of_pos hσ, complexGaussianPDF_of_pos hσ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) hσ.le)) (by positivity)

private lemma psk8_pdf_lt_of_sq {σSq : ℝ} (hσ : 0 < σSq) {x₁ x₂ y : ℂ}
    (h : ‖y - x₁‖ ^ 2 < ‖y - x₂‖ ^ 2) :
    complexGaussianPDF σSq x₂ y < complexGaussianPDF σSq x₁ y := by
  rw [complexGaussianPDF_of_pos hσ, complexGaussianPDF_of_pos hσ]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (neg_lt_neg h) hσ)) (by positivity)

private lemma psk8_exact_bit0_pos {σSq : ℝ} (hσ : 0 < σSq) {y : ℂ} (hy : 0 < y.im) :
    0 < bitLLR psk8GrayConstellation σSq 0 y := by
  rw [bitLLR_eq_log_sum_sub_log_sum _ hσ 0 y, sub_pos]
  refine Real.log_lt_log (sum_subconstellation_complexGaussianPDF_pos _ hσ 0 1 y) ?_
  rw [← psk8_isPositionSymmetry_bit0.1,
    Finset.sum_image (fun _ _ _ _ h ↦ Complex.conjLIE.injective h)]
  have hnorm_lt : ∀ x : ℂ, 0 < x.im → ‖y - x‖ ^ 2 < ‖y - Complex.conjLIE x‖ ^ 2 := fun x hx ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im]; nlinarith
  refine Finset.sum_lt_sum (fun x hx ↦ psk8_pdf_le_of_sq hσ (hnorm_lt x (by
    rw [psk8_subconstellation_eq_image, psk8SubIdx_00, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx; have hps := psk8Sin_pos; have hpc := psk8Cos_pos
    fin_cases k <;> simp_all [psk8Point])).le) ⟨psk8Point 0, by
      rw [psk8_subconstellation_eq_image, psk8SubIdx_00]; simp,
      psk8_pdf_lt_of_sq hσ (hnorm_lt (psk8Point 0) psk8Sin_pos)⟩

private lemma psk8_exact_bit1_pos {σSq : ℝ} (hσ : 0 < σSq) {y : ℂ} (hy : y.re < 0) :
    0 < bitLLR psk8GrayConstellation σSq 1 y := by
  rw [bitLLR_eq_log_sum_sub_log_sum _ hσ 1 y, sub_pos]
  refine Real.log_lt_log (sum_subconstellation_complexGaussianPDF_pos _ hσ 1 1 y) ?_
  rw [psk8_subconstellation_eq_image, psk8_subconstellation_eq_image,
    Finset.sum_image (fun _ _ _ _ h ↦ psk8Point_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ psk8Point_injective h), psk8SubIdx_10, psk8SubIdx_11]
  have hpair (k0 k1 : Fin 8) (hr : (psk8Point k1).re = -(psk8Point k0).re)
      (hi : (psk8Point k1).im = (psk8Point k0).im) (hk0 : (psk8Point k0).re < 0) :
      complexGaussianPDF σSq (psk8Point k1) y < complexGaussianPDF σSq (psk8Point k0) y :=
    psk8_pdf_lt_of_sq hσ (by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr, hi]
      nlinarith)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hps := psk8Sin_pos; have hpc := psk8Cos_pos
  linarith [hpair 2 1 (by simp [psk8Point]) (by simp [psk8Point]) (by simp [psk8Point]; linarith),
    hpair 3 0 (by simp [psk8Point]) (by simp [psk8Point]) (by simp [psk8Point]; linarith),
    hpair 4 7 (by simp [psk8Point]) (by simp [psk8Point]) (by simp [psk8Point]; linarith),
    hpair 5 6 (by simp [psk8Point]) (by simp [psk8Point]) (by simp [psk8Point]; linarith)]

private lemma psk8_exact_bit2_pos {σSq : ℝ} (hσ : 0 < σSq) {y : ℂ} (hy : |y.re| < |y.im|) :
    0 < bitLLR psk8GrayConstellation σSq 2 y := by
  rw [bitLLR_eq_log_sum_sub_log_sum _ hσ 2 y, sub_pos]
  refine Real.log_lt_log (sum_subconstellation_complexGaussianPDF_pos _ hσ 2 1 y) ?_
  have hs := psk8_cosh_sum_bit2 hσ y; rw [hs.1, hs.2]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hmono := (strictMonoOn_log_cosh_diff (mul_pos (div_pos two_pos hσ) psk8Sin_pos)
    (mul_lt_mul_of_pos_left psk8Sin_lt_psk8Cos (div_pos two_pos hσ)))
    (abs_nonneg y.re) (abs_nonneg y.im) hy
  have hcosh : Real.cosh (2 / σSq * psk8Cos * |y.re|) * Real.cosh (2 / σSq * psk8Sin * |y.im|) <
      Real.cosh (2 / σSq * psk8Sin * |y.re|) * Real.cosh (2 / σSq * psk8Cos * |y.im|) := by
    rw [← Real.log_lt_log_iff (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
      (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)),
      Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne',
      Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']; linarith
  linarith

private lemma psk8_exact_partition {σSq : ℝ} {s : Fin 3} {f : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hf : IsPositionSymmetry psk8GrayConstellation s f)
    (h0 : ∀ y ∈ psk8DecisionRegion s 0, 0 < bitLLR psk8GrayConstellation σSq s y)
    (h1 : ∀ y ∈ psk8DecisionRegion s 1, f y ∈ psk8DecisionRegion s 0) (b : ZMod 2) :
    exactDecisionRegion psk8GrayConstellation σSq s b =ᵐ[volume] psk8DecisionRegion s b := by
  have hdisj : ∀ y, y ∈ exactDecisionRegion psk8GrayConstellation σSq s 0 →
      y ∈ exactDecisionRegion psk8GrayConstellation σSq s 1 → False := fun y ha hb ↦
    zero_ne_one (ha.symm.trans hb)
  have hp := psk8_ae_eq_of_partition
    (fun y hy ↦ (mem_exactDecisionRegion_iff _ _ s 0 y).mpr
      ((llrHardDecision_eq_zero_iff _).mpr (h0 y hy).le))
    (fun y hy ↦ (mem_exactDecisionRegion_iff _ _ s 1 y).mpr (by
      rw [llrHardDecision_eq_one_iff]
      have hp' := h0 (f y) (h1 y hy)
      rw [bitLLR_isometry_neg _ σSq s hf] at hp'
      exact neg_pos.mp hp')) hdisj (psk8_region_cov_null s)
  rcases zmod2_cases_psk8 b with rfl | rfl <;> [exact hp.1; exact hp.2]

/-- For every $\sigma^2 > 0$, $s \in \mathrm{Fin}\ 3$, and $b \in \mathrm{ZMod}\ 2$, the **exact**
LLR decision region of `psk8GrayConstellation` agrees `volume`-a.e. with `psk8DecisionRegion s b`.
-/
theorem psk8_exactDecisionRegion_ae_eq {σSq : ℝ} (hσ : 0 < σSq) (s : Fin 3) (b : ZMod 2) :
    exactDecisionRegion psk8GrayConstellation σSq s b =ᵐ[volume] psk8DecisionRegion s b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  fin_cases s
  · exact psk8_exact_partition psk8_isPositionSymmetry_bit0
      (fun _ hy ↦ psk8_exact_bit0_pos hσ hy) (fun _ hy ↦ by simpa [h10] using hy) b
  · exact psk8_exact_partition psk8_isPositionSymmetry_bit1
      (fun _ hy ↦ psk8_exact_bit1_pos hσ hy) (fun _ hy ↦ by simpa [h10] using hy) b
  · exact psk8_exact_partition psk8_isPositionSymmetry_bit2
      (fun _ hy ↦ psk8_exact_bit2_pos hσ hy) (fun y hy ↦ by
        simp only [psk8DecisionRegion, h10, ↓reduceIte, Set.mem_ofPred_eq, mulILIE_apply,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub,
          Complex.mul_im, add_zero, abs_neg] at hy ⊢; exact hy) b

theorem psk8_posHardDecisionProb_exact_symm {σSq : ℝ} (hσ : 0 < σSq) (s : Fin 3) :
    posHardDecisionProb psk8GrayConstellation σSq
        (exactDecisionRegion psk8GrayConstellation σSq) s 0 0 =
      posHardDecisionProb psk8GrayConstellation σSq
        (exactDecisionRegion psk8GrayConstellation σSq) s 1 1 := by
  have heq (c b : ZMod 2) : posHardDecisionProb psk8GrayConstellation σSq
      (exactDecisionRegion psk8GrayConstellation σSq) s c b =
      posHardDecisionProb psk8GrayConstellation σSq psk8DecisionRegion s c b := by
    rw [posHardDecisionProb_def, posHardDecisionProb_def]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦
      setIntegral_congr_set (psk8_exactDecisionRegion_ae_eq hσ s b)
  rw [heq 0 0, heq 1 1]
  exact posHardDecisionProb_zero_zero_eq_one_one _ σSq psk8DecisionRegion s
    (psk8_sum_integral_subconstellation_eq σSq s)

theorem psk8_bicmHardDecisionPMF_exact_symm {σSq : ℝ} (hσ : 0 < σSq) :
    bicmHardDecisionPMF psk8GrayConstellation σSq
        (exactDecisionRegion psk8GrayConstellation σSq) 0 0 =
      bicmHardDecisionPMF psk8GrayConstellation σSq
        (exactDecisionRegion psk8GrayConstellation σSq) 1 1 := by
  rw [bicmHardDecisionPMF_def, bicmHardDecisionPMF_def]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ psk8_posHardDecisionProb_exact_symm hσ s)

/-- Unconditional discrete `InformationTheory.symChannel` bridge for 8-PSK Gray BICM. -/
theorem psk8_bicmHardDecisionPMF_exact_eq_symChannel {σSq : ℝ} (hσ : 0 < σSq)
    (hq0 : 0 ≤ bicmCrossoverProb psk8GrayConstellation σSq
      (exactDecisionRegion psk8GrayConstellation σSq))
    (hq1 : bicmCrossoverProb psk8GrayConstellation σSq
      (exactDecisionRegion psk8GrayConstellation σSq) ≤ 1)
    (c b : ZMod 2) :
    bicmHardDecisionPMF psk8GrayConstellation σSq
        (exactDecisionRegion psk8GrayConstellation σSq) c b =
      (InformationTheory.symChannel (ZMod 2) (by decide)
        (bicmCrossoverProb psk8GrayConstellation σSq
          (exactDecisionRegion psk8GrayConstellation σSq)) hq0 hq1 c b).toReal :=
  bicmHardDecisionPMF_eq_symChannel psk8GrayConstellation σSq
    (exactDecisionRegion psk8GrayConstellation σSq) hq0 hq1
    (psk8_bicmHardDecisionPMF_exact_symm hσ)
    (fun s c' ↦ posHardDecisionProb_exactDecisionRegion_add_eq_one _ hσ s c') c b

/-- Unconditional BSC equivalence for 8-PSK Gray BICM under the exact bit-LLR channel: the
$n$-bit hard-decision block measure equals the $\mathrm{Bern}(q)^{\otimes n}$ additive noise
pushforward of the transmitted codeword $\boldsymbol{c}$. -/
theorem psk8_bicmBlockHardDecisionMeasure_eq_pi_bernoulli {σSq : ℝ} (hσ : 0 < σSq)
    (qUnit : I)
    (hq : (qUnit : ℝ) = bicmCrossoverProb psk8GrayConstellation σSq
      (exactDecisionRegion psk8GrayConstellation σSq))
    (c : Fin n → ZMod 2) :
    (bicmBlockLLRMeasure psk8GrayConstellation (awgnLLRKernel psk8GrayConstellation σSq) c).map
        vecHardDecision =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 qUnit).map
        (fun w i ↦ c i + w i) :=
  bicmBlockLLRMeasure_vecHardDecision_eq_pi_bernoulli psk8GrayConstellation hσ
    (psk8_bicmHardDecisionPMF_exact_symm hσ) qUnit hq c

/-- Continuous output symmetry of the 8-PSK Gray BICM bit-LLR channel measure:
negating the bit-LLR $L \mapsto -L$ transforms $P_{L|C}(\cdot|0)$ identically into
$P_{L|C}(\cdot|1)$. -/
theorem psk8_bicmLLRChannelMeasure_symm {σSq : ℝ} (hσ : 0 < σSq) :
    (bicmLLRChannelMeasure psk8GrayConstellation
        (awgnLLRKernel psk8GrayConstellation σSq) 0).map (-·) =
      bicmLLRChannelMeasure psk8GrayConstellation
        (awgnLLRKernel psk8GrayConstellation σSq) 1 := by
  ext A hA
  have hneg : Measurable (-· : ℝ → ℝ) := measurable_neg
  rw [Measure.map_apply hneg hA, bicmLLRChannelMeasure_def, bicmLLRChannelMeasure_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.sum_apply _ (hneg hA), Measure.sum_apply _ hA]
  refine congrArg _ (tsum_congr fun s ↦ ?_)
  have hpos : ((posChannelMeasure psk8GrayConstellation σSq s 0).map
      (bitLLR psk8GrayConstellation σSq s)).map (-·) =
      (posChannelMeasure psk8GrayConstellation σSq s 1).map
        (bitLLR psk8GrayConstellation σSq s) := by
    fin_cases s
    · exact posLLRMeasure_map_neg_isometry _ hσ 0 psk8_isPositionSymmetry_bit0
    · exact posLLRMeasure_map_neg_isometry _ hσ 1 psk8_isPositionSymmetry_bit1
    · exact posLLRMeasure_map_neg_isometry _ hσ 2 psk8_isPositionSymmetry_bit2
  have hA' := Measure.ext_iff.mp hpos A hA
  rw [Measure.map_apply hneg hA, Measure.map_apply (measurable_bitLLR _ _ _) (hneg hA),
    Measure.map_apply (measurable_bitLLR _ _ _) hA, posChannelMeasure_def, posChannelMeasure_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.sum_apply _ (measurable_bitLLR _ _ _ (hneg hA)),
    Measure.sum_apply _ (measurable_bitLLR _ _ _ hA)] at hA'
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.sum_apply _ (hneg hA), Measure.sum_apply _ hA]
  simp_rw [awgnLLRKernel_def, Measure.map_apply (measurable_bitLLR _ _ _) (hneg hA),
    Measure.map_apply (measurable_bitLLR _ _ _) hA]
  exact hA'

/-- The 8-PSK Gray BICM bit-LLR channel puts zero mass at the hard-decision tie `bitLLR = 0`. -/
theorem psk8_bicmLLRChannelMeasure_singleton_zero {σSq : ℝ} (hσ : 0 < σSq) (c : ZMod 2) :
    bicmLLRChannelMeasure psk8GrayConstellation (awgnLLRKernel psk8GrayConstellation σSq) c
      {0} = 0 := by
  have hzero {s : Fin 3} {f : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : IsPositionSymmetry psk8GrayConstellation s f)
      {S : Set ℂ} (hS : volume S = 0)
      (hp : ∀ y, y ∉ S → 0 < bitLLR psk8GrayConstellation σSq s y ∨
        0 < bitLLR psk8GrayConstellation σSq s (f y)) :
      volume {y : ℂ | bitLLR psk8GrayConstellation σSq s y = 0} = 0 :=
    measure_mono_null (t := S) (fun y hy ↦ by
      by_contra hyS
      rcases hp y hyS with h | h
      · exact absurd hy h.ne'
      · rw [bitLLR_isometry_neg _ σSq s hf] at h; exact absurd (neg_eq_zero.mpr hy) h.ne') hS
  have hnull : ∀ s : Fin 3, volume {y : ℂ | bitLLR psk8GrayConstellation σSq s y = 0} = 0 := by
    intro s; fin_cases s
    · exact hzero psk8_isPositionSymmetry_bit0 (Complex.volume_setOf_im_eq 0) fun y hy ↦
        (lt_or_gt_of_ne hy).elim (fun h ↦ Or.inr (psk8_exact_bit0_pos hσ (by simpa using h)))
          (fun h ↦ Or.inl (psk8_exact_bit0_pos hσ h))
    · exact hzero psk8_isPositionSymmetry_bit1 (Complex.volume_setOf_re_eq 0) fun y hy ↦
        (lt_or_gt_of_ne hy).elim (fun h ↦ Or.inl (psk8_exact_bit1_pos hσ h))
          (fun h ↦ Or.inr (psk8_exact_bit1_pos hσ (by simpa using h)))
    · exact hzero psk8_isPositionSymmetry_bit2 volume_setOf_abs_re_eq_abs_im fun y hy ↦
        (lt_or_gt_of_ne hy).elim (fun h ↦ Or.inl (psk8_exact_bit2_pos hσ h)) fun h ↦
          Or.inr (psk8_exact_bit2_pos hσ (by simpa [mulILIE_apply] using h))
  rw [bicmLLRChannelMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ (measurableSet_singleton 0), tsum_fintype]
  have hz (s : Fin 3) : ((((psk8GrayConstellation.subconstellation s c).card : ℝ≥0∞)⁻¹ •
      Measure.sum fun x : psk8GrayConstellation.subconstellation s c ↦
        awgnLLRKernel psk8GrayConstellation σSq s x.1) {0}) = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ (measurableSet_singleton 0), tsum_fintype]
    have hterm (x : psk8GrayConstellation.subconstellation s c) :
        awgnLLRKernel psk8GrayConstellation σSq s x.1 {0} = 0 := by
      rw [awgnLLRKernel_def,
        Measure.map_apply (measurable_bitLLR _ _ _) (measurableSet_singleton 0),
        complexGaussian1D_eq_withDensity hσ x.1,
        withDensity_apply _ (measurable_bitLLR _ _ _ (measurableSet_singleton 0))]
      exact setLIntegral_measure_zero _ _ (hnull s)
    simp only [hterm, Finset.sum_const_zero, mul_zero]
  simp only [hz, Finset.sum_const_zero, mul_zero]

end PSK8

end Papers.arxiv_2403_02850
