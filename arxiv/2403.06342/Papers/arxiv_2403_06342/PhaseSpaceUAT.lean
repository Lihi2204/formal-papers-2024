module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun,
   Eunbyung Park, Youngjoon Hong, "Separable Physics-Informed Neural Networks for Solving the
   BGK Model of the Boltzmann Equation", arXiv:2403.06342, https://arxiv.org/abs/2403.06342,
   DOI: https://doi.org/10.1137/24m1668809. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06342.BGKModel
public import Papers.arxiv_2403_06342.SeparableApproximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Phase-Space Universal Approximation for Separable PINNs

Formalization of Section 3.1.1 (`\label{thm:uat_spinn_f}`, Remark 2) of Oh–Cho–Yun–Park–Hong
(2025, `arXiv:2403.06342`) under standard Lean axioms: velocity boxes and compact moment
Cauchy–Schwarz bounds (`velBox`, `sqrt_integral_velocity_moment_le_of_compact`,
`eLpNorm_velocity_moment_le_of_compact`), global exponential-tail 1D sigmoid approximation
(`sigmoid_le_exp`, `one_sub_sigmoid_le_exp`, `exists_singleHiddenLayer1D_sigmoid_approx_global`),
Theorem 2 (`hatCutoff`, `spinn_phaseSpace_universal_approx`, `thm_uat_spinn_f`), and Remark 2
(`l1_le_sqrt_volume_mul_l2`, `phaseSpace_l1_le_sqrt_volume_mul_l2`, `spinn_truncated_l1_approx`).
-/

public section

open MeasureTheory NeuralNetwork Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2403_06342

/-! ### 1. Velocity Boxes and Compact Moment Cauchy–Schwarz Estimates -/

section VelocityBoxAndMoments

/-- Velocity hypercube box `[-R, R]³ ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def velBox (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {v | ∀ k : Fin 3, v k ∈ Set.Icc (-R) R}

lemma velBox_def (R : ℝ) :
    velBox R = {v : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, v k ∈ Set.Icc (-R) R} := by rfl
@[simp, grind =] lemma mem_velBox (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ velBox R ↔ ∀ k : Fin 3, v k ∈ Set.Icc (-R) R := by rfl
lemma velBox_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : velBox R₁ ⊆ velBox R₂ :=
  fun _ hv k ↦ ⟨by linarith [(hv k).1], by linarith [(hv k).2]⟩

/-- Every velocity box `velBox R` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_velBox (R : ℝ) : IsCompact (velBox R) := by
  have himg : velBox R = WithLp.toLp 2 '' (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-R) R) := by
    ext v; exact ⟨fun hv ↦ ⟨v.ofLp, fun k _ ↦ hv k, rfl⟩, fun ⟨_, hw, h⟩ k ↦ h ▸ hw k trivial⟩
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
lemma measurableSet_velBox (R : ℝ) : MeasurableSet (velBox R) :=
  (isCompact_velBox R).isClosed.measurableSet

/-- Lebesgue volume of `velBox R` equals `(2 * R) ^ 3` for `0 ≤ R`. -/
theorem volume_velBox {R : ℝ} (hR : 0 ≤ R) :
    volume (velBox R) = ENNReal.ofReal ((2 * R) ^ 3) := by
  have hpre : velBox R = WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 3 ↦ -R) (fun _ : Fin 3 ↦ R) := by
    ext v; simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, mem_velBox]
    exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun ⟨h1, h2⟩ k ↦ ⟨h1 k, h2 k⟩⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]; simp only [Finset.prod_const,
      Finset.card_fin]; rw [show R - -R = 2 * R by ring, ← ENNReal.ofReal_pow (by positivity)]
lemma norm_le_of_mem_velBox {R : ℝ} (hR : 0 ≤ R) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ velBox R) : ‖v‖ ≤ Real.sqrt 3 * R := by
  have hb : ∀ k : Fin 3, (v k) ^ 2 ≤ R ^ 2 := fun k ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv k)) 2
  refine le_of_sq_le_sq ?_ (by positivity); rw [EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]; linarith [hb 0, hb 1, hb 2]

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]; simp only [ENNReal.toReal_ofNat]
  rw [lintegral_congr_ae (.of_forall fun x ↦ by rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]),
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun x ↦ sq_nonneg (f x)),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (f x)) (by positivity),
    Real.sqrt_eq_rpow]

/-- **`L¹` vs `L²` Cauchy–Schwarz on Finite-Volume Domains**: for `μ D < ∞` and `g ∈ L²(D, μ)`,
`‖g‖_{L¹(D)} ≤ μ(D)^{1/2} ‖g‖_{L²(D)}` and `∫_D |g| ≤ √(μ(D)) √(∫_D g²)`. -/
theorem l1_le_sqrt_volume_mul_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {D : Set α}
    (hD_fin : μ D < ∞) {g : α → ℝ} (hg : MemLp g 2 (μ.restrict D)) :
    eLpNorm g 1 (μ.restrict D) ≤ (μ D) ^ (1 / 2 : ℝ) * eLpNorm g 2 (μ.restrict D) ∧
      ∫ x in D, |g x| ∂μ ≤ Real.sqrt (μ D).toReal * Real.sqrt (∫ x in D, g x ^ 2 ∂μ) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hD_fin]⟩
  have hle : eLpNorm g 1 (μ.restrict D) ≤ (μ D) ^ (1 / 2 : ℝ) * eLpNorm g 2 (μ.restrict D) := by
    have h0 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict D) (f := g)
      one_le_two hg.aestronglyMeasurable
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h0
    rwa [show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, mul_comm] at h0
  have h1 : eLpNorm g 1 (μ.restrict D) = ENNReal.ofReal (∫ x in D, |g x| ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hg.integrable one_le_two)]; rfl
  have hμ : (μ D) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (μ D).toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hD_fin.ne]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), Real.sqrt_eq_rpow]
  refine ⟨hle, ?_⟩; rwa [h1, hμ, eLpNorm_two_eq_ofReal_sqrt_integral_sq hg, ← ENNReal.ofReal_mul
    (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle

/-- Sharp compact velocity-moment Cauchy–Schwarz estimate (`L²` integral form). -/
theorem sqrt_integral_velocity_moment_le_of_compact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompact Ω) (hC : IsCompact C) {R : ℝ} (hR : 0 ≤ R) (hCR : ∀ v ∈ C, ‖v‖ ≤ R)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω ×ˢ C))) :
    MemLp (fun x ↦ ∫ v in C, g (x, v) * bgkWeight v) 2 (volume.restrict Ω) ∧
    Real.sqrt (∫ x in Ω, (∫ v in C, g (x, v) * bgkWeight v) ^ 2) ≤
      Real.sqrt (∫ p in Ω ×ˢ C, (g p) ^ 2) * (1 + R ^ 2) * Real.sqrt (volume C).toReal := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict C
  have : IsFiniteMeasure μ := ⟨by simp [μ, hΩ.measure_lt_top]⟩
  have : IsFiniteMeasure ν := ⟨by simp [ν, hC.measure_lt_top]⟩
  have hprod_eq : volume.restrict (Ω ×ˢ C) = μ.prod ν := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hg_prod : MemLp g 2 (μ.prod ν) := hprod_eq ▸ hg
  have h_int_sq := hg_prod.integrable_sq; have h_int_left := h_int_sq.integral_prod_left
  let M : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ v, g (x, v) * bgkWeight v ∂ν
  have hM_asm : AEStronglyMeasurable M μ := (hg_prod.aestronglyMeasurable.mul
    (continuous_bgkWeight.comp continuous_snd).aestronglyMeasurable).integral_prod_right'
  have h_pt_bound : ∀ᵐ x ∂μ,
      (M x) ^ 2 ≤ ((1 + R ^ 2) ^ 2 * (volume C).toReal) * ∫ v, g (x, v) ^ 2 ∂ν := by
    filter_upwards [h_int_sq.prod_right_ae, hg_prod.aestronglyMeasurable.prodMk_left]
      with x hx_sq hx_asm
    have hx_mem := (memLp_two_iff_integrable_sq hx_asm).mpr hx_sq
    have hx_int1 := hx_mem.integrable one_le_two
    have h_int_w := hx_int1.mul_bdd (c := 1 + R ^ 2) continuous_bgkWeight.aestronglyMeasurable
      ((ae_restrict_mem hC.isClosed.measurableSet).mono fun v hv ↦ by
        rw [Real.norm_of_nonneg (bgkWeight_pos v).le, bgkWeight_apply]
        nlinarith [norm_nonneg v, hCR v hv])
    have h_abs_le : |M x| ≤ (1 + R ^ 2) * ∫ v, |g (x, v)| ∂ν :=
      (abs_integral_le_integral_abs.trans (integral_mono_ae h_int_w.abs (hx_int1.abs.const_mul _)
        ((ae_restrict_mem hC.isClosed.measurableSet).mono fun v hv ↦ by
          dsimp only; rw [abs_mul, abs_of_pos (bgkWeight_pos v), bgkWeight_apply, mul_comm]
          exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg v, hCR v hv])
            (abs_nonneg _)))).trans_eq (integral_const_mul _ _)
    have h_mul := h_abs_le.trans (mul_le_mul_of_nonneg_left
      (l1_le_sqrt_volume_mul_l2 hC.measure_lt_top hx_mem).2 (by positivity))
    have h_sq := sq_le_sq' (by linarith [abs_nonneg (M x), h_mul]) h_mul; rw [sq_abs] at h_sq
    exact h_sq.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦
      sq_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]; ring)
  have hM_sq_int : Integrable (fun x ↦ M x ^ 2) μ := (h_int_left.const_mul _).mono' (hM_asm.pow 2)
    (h_pt_bound.mono fun x hx ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨(memLp_two_iff_integrable_sq hM_asm).mpr hM_sq_int, ?_⟩
  have h_sqrt_le := Real.sqrt_le_sqrt ((integral_mono_ae hM_sq_int (h_int_left.const_mul _)
    h_pt_bound).trans_eq (by rw [integral_const_mul, ← integral_prod _ h_int_sq]))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    ← hprod_eq] at h_sqrt_le; exact h_sqrt_le.trans_eq (by ring)

/-- Sharp compact velocity-moment Cauchy–Schwarz estimate (`eLpNorm` form). -/
theorem eLpNorm_velocity_moment_le_of_compact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompact Ω) (hC : IsCompact C) {R : ℝ} (hR : 0 ≤ R) (hCR : ∀ v ∈ C, ‖v‖ ≤ R)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω ×ˢ C))) :
    eLpNorm (fun x ↦ ∫ v in C, g (x, v) * bgkWeight v) 2 (volume.restrict Ω) ≤
      eLpNorm g 2 (volume.restrict (Ω ×ˢ C)) *
        ENNReal.ofReal ((1 + R ^ 2) * Real.sqrt (volume C).toReal) := by
  obtain ⟨hM_mem, h_sqrt⟩ := sqrt_integral_velocity_moment_le_of_compact hΩ hC hR hCR hg
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hM_mem, eLpNorm_two_eq_ofReal_sqrt_integral_sq hg,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)]
  linarith

end VelocityBoxAndMoments

/-! ### 2. Global Exponential-Tail 1D Sigmoid Approximation -/

section Global1DSigmoid

/-- Global upper tail bound `Real.sigmoid x ≤ Real.exp x` for all `x : ℝ`. -/
theorem sigmoid_le_exp (x : ℝ) : Real.sigmoid x ≤ Real.exp x := by
  rw [Real.sigmoid_def]; simpa [Real.exp_neg] using
    inv_anti₀ (Real.exp_pos (-x)) (by linarith : Real.exp (-x) ≤ 1 + Real.exp (-x))

/-- Global right-tail bound `1 - Real.sigmoid x ≤ Real.exp (-x)` for all `x : ℝ`. -/
theorem one_sub_sigmoid_le_exp (x : ℝ) : 1 - Real.sigmoid x ≤ Real.exp (-x) := by
  rw [← Real.sigmoid_neg]; exact sigmoid_le_exp (-x)

private lemma sigmoid_neg_lt_inv {u : ℝ} (hu : 0 < u) : Real.sigmoid (-u) < u⁻¹ := by
  rw [Real.sigmoid_def, neg_neg, inv_lt_inv₀ (by positivity) hu]; linarith [Real.add_one_le_exp u]

private lemma near_far_sum_lt {N m : ℕ} (hm_lt : m < N) {δ : ℝ} (hδ : 0 < δ) (term : Fin N → ℝ)
    (hnear : ∀ k : Fin N, |term k| ≤ δ)
    (hfar : ∀ k : Fin N, (k : ℕ) ≠ m → (k : ℕ) ≠ m + 1 → |term k| ≤ δ * ((N : ℝ) + 1)⁻¹) :
    |∑ k : Fin N, term k| < 3 * δ := by
  let p : Fin N → Prop := fun k ↦ (k : ℕ) = m ∨ (k : ℕ) = m + 1
  let nearSet := Finset.univ.filter p; let farSet := Finset.univ.filter fun k ↦ ¬ p k
  have hnear_card : nearSet.card ≤ 2 := by
    let mFin : Fin N := ⟨m, hm_lt⟩; by_cases hm1 : m + 1 < N
    · exact (Finset.card_le_card (s := nearSet) (t := {mFin, ⟨m + 1, hm1⟩})
        fun k hk ↦ by simpa [nearSet, p, Fin.ext_iff] using hk).trans Finset.card_le_two
    · refine (Finset.card_le_card (s := nearSet) (t := {mFin}) fun k hk ↦ ?_).trans (by simp)
      simp only [nearSet, p, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff] at hk ⊢; have := k.isLt; rcases hk with hk | hk <;> [exact hk; omega]
  have hnear_bound : |∑ k ∈ nearSet, term k| ≤ 2 * δ :=
    have hc : (nearSet.card : ℝ) ≤ 2 := by exact_mod_cast hnear_card
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hnear k).trans
      (by simp; nlinarith))
  have hfar_bound : |∑ k ∈ farSet, term k| < δ := by
    have hcard_far : (farSet.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
    have hsum : ∑ k ∈ farSet, |term k| ≤ ∑ _k ∈ farSet, δ * ((N : ℝ) + 1)⁻¹ := Finset.sum_le_sum
      fun k hk ↦ by
        simp only [farSet, p, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
        exact hfar k hk.1 hk.2
    have hne : (N : ℝ) + 1 ≠ 0 := by positivity
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
      ((hsum.trans (by simpa using mul_le_mul_of_nonneg_right hcard_far (by positivity))).trans_lt
        ((mul_lt_mul_of_pos_right (by linarith : (N : ℝ) < (N : ℝ) + 1)
          (by positivity)).trans_eq (by field_simp [hne])))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p term]
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hnear_bound hfar_bound).trans_eq (by ring))
private lemma exists_telescoping_Icc_of_lip {R L η : ℝ} (hR : 1 ≤ R) (hL : 0 ≤ L) (hη : 0 < η)
    {u : ℝ → ℝ} (hu_lip : ∀ s ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (-R) R, |u s - u t| ≤ L * |s - t|)
    (hu_left : u (-R) = 0) (hu_right : u R = 0) :
    ∃ (N : ℕ) (α_min : ℝ) (node : ℕ → ℝ) (w₂ : Fin N → ℝ),
      0 < α_min ∧ (∀ k : Fin N, -R ≤ node k ∧ node k ≤ R) ∧
      (∑ k : Fin N, w₂ k = 0) ∧ (∑ k : Fin N, |w₂ k| ≤ L * (2 * R)) ∧
      ∀ α : ℝ, α_min ≤ α → ∀ x ∈ Set.Icc (-R) R,
        |(ANN.singleHiddenLayer1D (fun _ ↦ α) (fun k ↦ -α * node k) w₂ 0).realize
          Real.sigmoid (fun _ ↦ x) 0 - u x| < η := by
  have h2R : 0 < 2 * R := by linarith
  let δ₀ : ℝ := (η / 4) / (L + 1); have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * R) / δ₀)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos h2R hδ₀).trans hN)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (2 * R) / (N : ℝ); have hh_pos : 0 < h := div_pos h2R hN_real
  have hh_lt : h < δ₀ := (div_lt_iff₀ hN_real).mpr
    ((div_lt_iff₀ hδ₀).mp hN |>.trans_eq (mul_comm (N : ℝ) δ₀))
  let node : ℕ → ℝ := fun k ↦ -R + (k : ℝ) * h
  have hNh : (N : ℝ) * h = 2 * R := mul_div_cancel₀ (2 * R) hN_real.ne'
  have hnode_mem : ∀ k ≤ N, node k ∈ Set.Icc (-R) R := fun k hk ↦
    have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    ⟨by dsimp [node]; nlinarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [node]; nlinarith⟩
  let w₂ : Fin N → ℝ := fun k ↦ u (node ((k : ℕ) + 1)) - u (node k)
  have hstep_d : ∀ k : ℕ, node (k + 1) - node k = h := fun k ↦ by dsimp [node]; push_cast; ring
  have hw₂_step : ∀ k : Fin N, |w₂ k| ≤ L * h := fun k ↦ by
    simpa [w₂, hstep_d, abs_of_pos hh_pos] using
      hu_lip _ (hnode_mem ((k : ℕ) + 1) k.isLt) _ (hnode_mem k k.isLt.le)
  have hLδ : (L + 1) * δ₀ = η / 4 := by dsimp [δ₀]; field_simp
  have hstep_lt : ∀ k : Fin N, |w₂ k| < η / 4 := fun k ↦ by
    linarith [hw₂_step k, mul_le_mul_of_nonneg_left hh_lt.le hL,
      mul_lt_mul_of_pos_right (by linarith : L < L + 1) hδ₀]
  have hw₂_sum : ∑ k : Fin N, w₂ k = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ u (node (k + 1)) - u (node k)) N,
      Finset.sum_range_sub (fun k ↦ u (node k)) N]
    simp only [node, hNh, Nat.cast_zero, zero_mul, add_zero, hu_left, sub_zero]
    rwa [show -R + 2 * R = R by ring]
  refine ⟨N, ((N : ℝ) + 1) / h, node, w₂, by positivity, fun k ↦ hnode_mem k k.isLt.le, hw₂_sum,
    (Finset.sum_le_sum fun k _ ↦ hw₂_step k).trans_eq (by simp [← hNh]; ring), fun α hα x hx ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hαh : (N : ℝ) + 1 ≤ α * h := by
    have := mul_le_mul_of_nonneg_right hα hh_pos.le; rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
  have hsig_tail : Real.sigmoid (-(α * h)) < ((N : ℝ) + 1)⁻¹ :=
    (Real.sigmoid_le (by linarith)).trans_lt (sigmoid_neg_lt_inv (by positivity))
  simp only [ANN.realize_singleHiddenLayer1D, add_zero]; let m : ℕ := min (N - 1) ⌊(x - -R) / h⌋₊
  have hm_lt : m < N := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN_pos Nat.one_pos)
  have hxm_hi : x ≤ node (m + 1) := by
    dsimp [m, node]; rcases le_or_gt (N - 1) ⌊(x - -R) / h⌋₊ with hmin | hmin
    · rw [min_eq_left hmin, Nat.sub_add_cancel hN_pos]; linarith [hx.2, hNh]
    · rw [min_eq_right hmin.le]
      have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((x - -R) / h)); push_cast; linarith
  have hxm_lo : node m ≤ x := by
    have hm1 : (m : ℝ) ≤ (⌊(x - -R) / h⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
    have := (le_div_iff₀ hh_pos).mp (hm1.trans
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le))); dsimp [node]; linarith
  have hfx_near : |u (node (m + 1)) - u x| < η / 4 := by
    have hd : |node (m + 1) - x| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxm_hi)]; linarith [hstep_d m]
    linarith [hu_lip _ (hnode_mem (m + 1) hm_lt) x hx, mul_le_mul_of_nonneg_left hd hL,
      mul_le_mul_of_nonneg_left hh_lt.le hL,
      mul_lt_mul_of_pos_right (by linarith : L < L + 1) hδ₀]
  have htele : ∑ k : Fin N, (if (k : ℕ) ≤ m then w₂ k else 0) = u (node (m + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ m then u (node (k + 1)) - u (node k) else 0) N,
      ← Finset.sum_filter, show (Finset.range N).filter (· ≤ m) = Finset.range (m + 1) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun ⟨_, hkm⟩ ↦ hkm, fun hkm ↦ ⟨Nat.lt_of_le_of_lt hkm hm_lt, hkm⟩⟩,
      Finset.sum_range_sub (fun k ↦ u (node k)) (m + 1)]; simp [node, hu_left]
  let term : Fin N → ℝ :=
    fun k ↦ w₂ k * (Real.sigmoid (α * (x - node k)) - if (k : ℕ) ≤ m then 1 else 0)
  have hdiff_eq : (∑ k : Fin N, w₂ k * Real.sigmoid (α * x + -α * node k)) - u (node (m + 1)) =
      ∑ k : Fin N, term k := by
    rw [← htele, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [term]; rw [show α * x + -α * node k = α * (x - node k) by ring]; split_ifs <;> ring
  have hterm_near : ∀ k : Fin N, |term k| ≤ η / 4 := fun k ↦ by
    dsimp [term]; rw [abs_mul]
    have h2 : |Real.sigmoid (α * (x - node k)) - if (k : ℕ) ≤ m then 1 else 0| ≤ 1 := by
      split_ifs <;> [rw [abs_of_neg (sub_neg.mpr (Real.sigmoid_lt_one _))];
        rw [sub_zero, abs_of_pos (Real.sigmoid_pos _)]]
      · linarith [Real.sigmoid_pos (α * (x - node k))]
      · exact Real.sigmoid_le_one _
    exact (mul_le_mul (hstep_lt k).le h2 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hterm_far : ∀ k : Fin N, (k : ℕ) ≠ m → (k : ℕ) ≠ m + 1 →
      |term k| ≤ (η / 4) * ((N : ℝ) + 1)⁻¹ := fun k hkm hkm1 ↦ by
    dsimp [term]; rw [abs_mul]
    refine mul_le_mul (hstep_lt k).le ?_ (abs_nonneg _) (by positivity)
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · simp only [hlt.le, ↓reduceIte]
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.sigmoid_lt_one _)), ← Real.sigmoid_neg]
      have : node ((k : ℕ) + 1) ≤ node m := by
        dsimp [node]; nlinarith [Nat.cast_le (α := ℝ).mpr (hlt : (k : ℕ) + 1 ≤ m)]
      exact (Real.sigmoid_le (by nlinarith [hstep_d k])).trans hsig_tail.le
    · simp only [not_le.mpr hgt, ↓reduceIte, sub_zero, abs_of_pos (Real.sigmoid_pos _)]
      have : node (m + 2) ≤ node k := by
        dsimp [node]; nlinarith [Nat.cast_le (α := ℝ).mpr (by omega : m + 2 ≤ (k : ℕ))]
      exact (Real.sigmoid_le (by nlinarith [hstep_d (m + 1)])).trans hsig_tail.le
  have htri := abs_sub_le (∑ k : Fin N, w₂ k * Real.sigmoid (α * x + -α * node k))
    (u (node (m + 1))) (u x); rw [hdiff_eq] at htri
  linarith [htri, near_far_sum_lt hm_lt (by positivity) term hterm_near hterm_far, hfx_near]
private lemma tail_int_Ici_sub {R : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) :
    Integrable ((Set.Ici R).indicator fun t ↦ g (t - R)) volume ∧
      ∫ t, (Set.Ici R).indicator (fun t ↦ g (t - R)) t = ∫ s in Set.Ioi 0, g s := by
  have hind : (Set.Ioi R).indicator (fun t ↦ g (t - R)) =
      fun t ↦ (Set.Ioi 0).indicator g (t + (-R)) := by
    ext t; by_cases ht : R < t <;> simp [Set.indicator, ht, sub_eq_add_neg, add_comm]
  have hi_oi := (integrable_indicator_iff measurableSet_Ioi).mp
    (hind ▸ (hg.integrable_indicator measurableSet_Ioi).comp_add_right (-R))
  exact ⟨(hi_oi.congr_set_ae Ioi_ae_eq_Ici.symm).integrable_indicator measurableSet_Ici, by
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, ← integral_indicator
      measurableSet_Ioi, hind, integral_add_right_eq_self, integral_indicator measurableSet_Ioi]⟩
private lemma tail_int_Iic_sub {R : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) :
    Integrable ((Set.Iic (-R)).indicator fun t ↦ g (-R - t)) volume ∧
      ∫ t, (Set.Iic (-R)).indicator (fun t ↦ g (-R - t)) t = ∫ s in Set.Ioi 0, g s := by
  have hind : (Set.Iio (-R)).indicator (fun t ↦ g (-R - t)) =
      fun t ↦ (Set.Ioi 0).indicator g (-R - t) := by
    ext t; by_cases ht : t < -R <;> simp [Set.indicator, ht, sub_pos]
  have hi_io := (integrable_indicator_iff measurableSet_Iio).mp
    (hind ▸ (hg.integrable_indicator measurableSet_Ioi).comp_sub_left (-R))
  exact ⟨(hi_io.congr_set_ae Iio_ae_eq_Iic.symm).integrable_indicator measurableSet_Iic, by
    rw [integral_indicator measurableSet_Iic, integral_Iic_eq_integral_Iio, ← integral_indicator
      measurableSet_Iio, hind, integral_sub_left_eq_self, integral_indicator measurableSet_Ioi]⟩
private lemma tail_pieces_integrable {R : ℝ} {F tL tM tR : ℝ → ℝ}
    (hF_asm : AEStronglyMeasurable F volume) (hF_nn : ∀ t, 0 ≤ F t)
    (htL_nn : ∀ t ∈ Set.Iic (-R), 0 ≤ tL t) (htM_nn : ∀ t ∈ Set.Icc (-R) R, 0 ≤ tM t)
    (htR_nn : ∀ t ∈ Set.Ici R, 0 ≤ tR t)
    (hL_int : Integrable ((Set.Iic (-R)).indicator tL) volume)
    (hM_int : Integrable ((Set.Icc (-R) R).indicator tM) volume)
    (hR_int : Integrable ((Set.Ici R).indicator tR) volume)
    (hL_le : ∀ t ≤ -R, F t ≤ tL t) (hM_le : ∀ t ∈ Set.Icc (-R) R, F t ≤ tM t)
    (hR_le : ∀ t ≥ R, F t ≤ tR t) :
    Integrable F volume ∧ ∫ t, F t ≤ (∫ t, (Set.Iic (-R)).indicator tL t) +
      (∫ t, (Set.Icc (-R) R).indicator tM t) + (∫ t, (Set.Ici R).indicator tR t) := by
  let L := (Set.Iic (-R)).indicator tL; let M := (Set.Icc (-R) R).indicator tM
  let R' := (Set.Ici R).indicator tR; have hpt : ∀ t, F t ≤ L t + M t + R' t := fun t ↦ by
    have hL0 := Set.indicator_nonneg htL_nn t; have hM0 := Set.indicator_nonneg htM_nn t
    have hR0 := Set.indicator_nonneg htR_nn t; rcases le_or_gt t (-R) with ht1 | ht1
    · have := Set.indicator_of_mem (s := Set.Iic (-R)) ht1 tL; linarith [hL_le t ht1]
    · rcases le_or_gt t R with ht2 | ht2
      · have := Set.indicator_of_mem (s := Set.Icc (-R) R) ⟨ht1.le, ht2⟩ tM
        linarith [hM_le t ⟨ht1.le, ht2⟩]
      · have := Set.indicator_of_mem (s := Set.Ici R) ht2.le tR; linarith [hR_le t ht2.le]
  have hLM : Integrable (fun t ↦ L t + M t) volume := hL_int.add hM_int
  have hLMR : Integrable (fun t ↦ (L t + M t) + R' t) volume := hLM.add hR_int
  have hint := hLMR.mono' hF_asm
    (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hF_nn t)]; exact hpt t)
  exact ⟨hint, (integral_mono hint hLMR hpt).trans_eq
    (by rw [integral_add hLM hR_int, integral_add hL_int hM_int])⟩
private lemma eq_indicator_Icc_of_supp {R : ℝ} {g : ℝ → ℝ} (hg : ∀ t, R ≤ |t| → g t = 0) :
    g = (Set.Icc (-R) R).indicator g := by
  ext t; by_cases ht : t ∈ Set.Icc (-R) R
  · exact (Set.indicator_of_mem ht g).symm
  · rw [Set.indicator_of_notMem ht]; refine hg t ?_
    simp only [Set.mem_Icc, not_and, not_le] at ht
    by_cases h1 : -R ≤ t <;> [exact le_trans (ht h1).le (le_abs_self t);
      exact le_trans (by linarith) (neg_le_abs t)]

/-- **Global Exponential-Tail 1D Sigmoid Approximation**: every Lipschitz function `u : ℝ → ℝ`
supported inside `(-R, R)` (`1 ≤ R`) admits a bounded single-hidden-layer `Real.sigmoid` network
`hΦ` approximating `u` uniformly on `[-R, R]`, in `L²(ℝ)`, and in `(1 + t²) L¹(ℝ)`. -/
theorem exists_singleHiddenLayer1D_sigmoid_approx_global {R L δ : ℝ} (hR : 1 ≤ R) (hL : 0 ≤ L)
    {u : ℝ → ℝ} (hu_lip : ∀ s ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (-R) R, |u s - u t| ≤ L * |s - t|)
    (hu_supp : ∀ t, R ≤ |t| → u t = 0) (hδ : 0 < δ) :
    ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      let hΦ := fun t ↦ (ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize Real.sigmoid (fun _ ↦ t) 0
      (∀ t ∈ Set.Icc (-R) R, |hΦ t - u t| < δ) ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |hΦ t| ≤ B) ∧
      Integrable (fun t ↦ (hΦ t - u t) ^ 2) volume ∧ Real.sqrt (∫ t, (hΦ t - u t) ^ 2) < δ ∧
      Integrable (fun t ↦ (1 + t ^ 2) * |hΦ t - u t|) volume ∧
      (∫ t, (1 + t ^ 2) * |hΦ t - u t|) < δ ∧ Integrable (fun t ↦ hΦ t ^ 2) volume ∧
      Integrable (fun t ↦ (1 + t ^ 2) * |hΦ t|) volume := by
  let η_in : ℝ := min (δ / (2 * Real.sqrt (2 * R + 1) + 1)) (δ / (4 * (2 * R * (1 + R ^ 2)) + 1))
  have hη_in_pos : 0 < η_in := lt_min (by positivity) (by positivity)
  obtain ⟨N, α_min, node, w₂, _, hnode_Icc, hw₂_sum, hw₂_tv, happrox⟩ :=
    exists_telescoping_Icc_of_lip hR hL hη_in_pos hu_lip
      (hu_supp (-R) (by rw [abs_neg, abs_of_nonneg (by linarith)]))
      (hu_supp R (by rw [abs_of_nonneg (by linarith)]))
  let V : ℝ := L * (2 * R); have hV : 0 ≤ V := by positivity
  let α : ℝ := max α_min (max 1 (max (2 * (V + 1) ^ 2 / (δ ^ 2) + 1)
    (4 * (V + 1) * ((R + 1) ^ 2 + 2) / δ + 1)))
  have hα_ge_1 : 1 ≤ α := le_trans (le_max_left _ _) (le_max_right _ _)
  have hα_pos : 0 < α := by linarith
  have hα_l2 : 2 * (V + 1) ^ 2 / (δ ^ 2) + 1 ≤ α :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hα_l1 : 4 * (V + 1) * ((R + 1) ^ 2 + 2) / δ + 1 ≤ α :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hη_l2 : η_in < δ / (2 * Real.sqrt (2 * R + 1)) :=
    lt_of_le_of_lt (min_le_left _ _) (div_lt_div_of_pos_left hδ (by positivity) (by linarith))
  have hη_l1 : η_in < δ / (4 * (2 * R * (1 + R ^ 2))) :=
    lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_left hδ (by positivity) (by linarith))
  refine ⟨N, fun _ ↦ α, fun k ↦ -α * node k, w₂, 0, ?_⟩; intro hΦ
  have hΦ_eq : ∀ t : ℝ, hΦ t = ∑ k : Fin N, w₂ k * Real.sigmoid (α * (t - node k)) := fun t ↦ by
    simp only [hΦ, ANN.realize_singleHiddenLayer1D, add_zero]; exact Finset.sum_congr rfl
      fun k _ ↦ by rw [show α * t + -α * node k = α * (t - node k) by ring]
  have hΦ_asm : AEStronglyMeasurable hΦ volume := by
    rw [funext hΦ_eq]; exact (continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul
      ((contDiff_sigmoid' (k := 1)).continuous.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable
  have hΦ_bdd : ∀ t : ℝ, |hΦ t| ≤ V := fun t ↦ by
    rw [hΦ_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ ?_).trans hw₂_tv)
    rw [abs_mul, abs_of_pos (Real.sigmoid_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.sigmoid_le_one _)
  have hΦ_in : ∀ t ∈ Set.Icc (-R) R, |hΦ t - u t| < η_in :=
    fun t ht ↦ happrox α (le_max_left _ _) t ht
  have hΦ_left : ∀ t ≤ -R, |hΦ t| ≤ V * Real.exp (-(α * (-R - t))) := fun t ht ↦ by
    rw [hΦ_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw₂_tv (Real.exp_pos _).le)
    rw [abs_mul, abs_of_pos (Real.sigmoid_pos _)]
    exact mul_le_mul_of_nonneg_left ((Real.sigmoid_le (by nlinarith [(hnode_Icc k).1])).trans
      (sigmoid_le_exp _)) (abs_nonneg _)
  have hΦ_right : ∀ t ≥ R, |hΦ t| ≤ V * Real.exp (-(α * (t - R))) := fun t ht ↦ by
    rw [show hΦ t = ∑ k : Fin N, w₂ k * (Real.sigmoid (α * (t - node k)) - 1) by
      rw [hΦ_eq]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw₂_sum, sub_zero]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw₂_tv (Real.exp_pos _).le))
    rw [abs_mul, abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.sigmoid_lt_one _))]
    exact mul_le_mul_of_nonneg_left ((one_sub_sigmoid_le_exp _).trans
      (Real.exp_le_exp.mpr (by nlinarith [(hnode_Icc k).2]))) (abs_nonneg _)
  have hu_asm : AEStronglyMeasurable u volume := by
    rw [eq_indicator_Icc_of_supp hu_supp]; refine (aestronglyMeasurable_indicator_iff
      measurableSet_Icc).mpr ((Metric.continuousOn_iff.mpr fun s hs e he ↦ ⟨e / (L + 1),
        by positivity, fun t ht hd ↦ ?_⟩).aestronglyMeasurable measurableSet_Icc)
    rw [Real.dist_eq] at hd ⊢
    exact (hu_lip t ht s hs).trans_lt ((mul_le_mul_of_nonneg_left hd.le hL).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith : L < L + 1) (by positivity)).trans_eq
        (mul_div_cancel₀ e (by positivity))))
  let g2 : ℝ → ℝ := fun s ↦ V ^ 2 * Real.exp (-((2 * α) * s))
  have hg2_oi : IntegrableOn g2 (Set.Ioi 0) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by positivity : 0 < 2 * α)).const_mul
      (V ^ 2)).congr (.of_forall fun _ ↦ by simp [g2])
  have hg2_int : ∫ s in Set.Ioi 0, g2 s = V ^ 2 / (2 * α) := by
    have hpow := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (by positivity : 0 < 2 * α)
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one] at hpow
    rw [integral_const_mul, hpow]; ring
  have hL2_tail_lt : V ^ 2 / (2 * α) < δ ^ 2 / 4 := by
    have := div_le_div_of_nonneg_right (by nlinarith : 2 * V ^ 2 ≤ 2 * (V + 1) ^ 2) (sq_nonneg δ)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp (by linarith : 2 * V ^ 2 / δ ^ 2 < α)]
  obtain ⟨hI2L_int, hI2L_eq⟩ := tail_int_Iic_sub (R := R) hg2_oi
  obtain ⟨hI2R_int, hI2R_eq⟩ := tail_int_Ici_sub (R := R) hg2_oi
  have hI2M_int : Integrable ((Set.Icc (-R) R).indicator fun _ ↦ η_in ^ 2) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hI2M_lt : ∫ t, (Set.Icc (-R) R).indicator (fun _ ↦ η_in ^ 2) t < δ ^ 2 / 4 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by linarith), smul_eq_mul, show R - -R = 2 * R by ring]
    refine (by nlinarith [sq_nonneg η_in] : 2 * R * η_in ^ 2 ≤ (2 * R + 1) * η_in ^ 2).trans_lt
      ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hη_l2 hη_in_pos.le (by norm_num : 2 ≠ 0))
        (by linarith)).trans_eq ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; field_simp; ring
  have hsq : ∀ t s, |hΦ t| ≤ V * Real.exp (-(α * s)) → hΦ t ^ 2 ≤ g2 s := fun t s h ↦
    ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)).trans_eq
      (by dsimp [g2]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
  obtain ⟨hl2_int, hl2_le⟩ := tail_pieces_integrable (F := fun t ↦ (hΦ t - u t) ^ 2)
    ((hΦ_asm.sub hu_asm).pow 2) (fun _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity) hI2L_int hI2M_int hI2R_int
    (fun t ht ↦ by
      rw [hu_supp t (by linarith [neg_le_abs t]), sub_zero]; exact hsq _ _ (hΦ_left t ht))
    (fun t ht ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ_in t ht).le 2)
    (fun t ht ↦ by
      rw [hu_supp t (by linarith [le_abs_self t]), sub_zero]; exact hsq _ _ (hΦ_right t ht))
  have hΦ2_int := (tail_pieces_integrable (F := fun t ↦ hΦ t ^ 2) (hΦ_asm.pow 2)
    (fun _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity) (fun _ _ ↦ sq_nonneg V)
    (fun _ _ ↦ by positivity) hI2L_int ((integrableOn_const (C := V ^ 2)
      (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc) hI2R_int
    (fun t ht ↦ hsq _ _ (hΦ_left t ht))
    (fun t _ ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ_bdd t) 2)
    (fun t ht ↦ hsq _ _ (hΦ_right t ht))).1
  rw [hI2L_eq, hI2R_eq, hg2_int] at hl2_le
  have hl2_sqrt : Real.sqrt (∫ t, (hΦ t - u t) ^ 2) < δ :=
    (Real.sqrt_lt' hδ).mpr (by linarith [sq_pos_of_pos hδ])
  have hi0 : IntegrableOn (fun s ↦ (1 + R ^ 2) * Real.exp (-(α * s))) (Set.Ioi 0) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hα_pos).const_mul (1 + R ^ 2)).congr
      (.of_forall fun _ ↦ by simp)
  have hi1 : IntegrableOn (fun s ↦ 2 * R * (s * Real.exp (-(α * s)))) (Set.Ioi 0) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hα_pos).const_mul (2 * R)).congr
      (.of_forall fun _ ↦ by simp)
  have hi2 := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 hα_pos
  have hi01 : IntegrableOn (fun s ↦ (1 + R ^ 2) * Real.exp (-(α * s)) +
      2 * R * (s * Real.exp (-(α * s)))) (Set.Ioi 0) := hi0.add hi1
  let g1 : ℝ → ℝ := fun s ↦ V * ((1 + R ^ 2) * Real.exp (-(α * s)) +
    2 * R * (s * Real.exp (-(α * s))) + s ^ 2 * Real.exp (-(α * s)))
  have hg1_oi : IntegrableOn g1 (Set.Ioi 0) := (hi01.add hi2).const_mul V
  have hg1_lt : ∫ s in Set.Ioi 0, g1 s < δ / 4 := by
    have h0 : ∫ s in Set.Ioi 0, Real.exp (-(α * s)) = 1 / α := by
      simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hα_pos
    have h1 : ∫ s in Set.Ioi 0, s * Real.exp (-(α * s)) = 1 / α ^ 2 := by
      simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hα_pos
    have h2 : ∫ s in Set.Ioi 0, s ^ 2 * Real.exp (-(α * s)) = 2 / α ^ 3 := by
      simpa [Nat.factorial] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 hα_pos
    have ha2 : 1 / α ^ 2 ≤ 1 / α := div_le_div_of_nonneg_left zero_le_one hα_pos (by nlinarith)
    have ha3 : 2 / α ^ 3 ≤ 2 / α := div_le_div_of_nonneg_left zero_le_two hα_pos (by nlinarith)
    have hbd : V * ((1 + R ^ 2) * (1 / α) + 2 * R * (1 / α ^ 2) + 2 / α ^ 3) ≤
        V * ((R + 1) ^ 2 + 2) / α :=
      (by gcongr : _ ≤ V * ((1 + R ^ 2) * (1 / α) + 2 * R * (1 / α) + 2 / α)).trans_eq (by ring)
    have hlt_a : 4 * (V * ((R + 1) ^ 2 + 2)) / δ < α := by
      linarith [show 4 * V * ((R + 1) ^ 2 + 2) / δ < 4 * (V + 1) * ((R + 1) ^ 2 + 2) / δ by
        gcongr; linarith, show 4 * (V * ((R + 1) ^ 2 + 2)) / δ = 4 * V * ((R + 1) ^ 2 + 2) / δ by
        ring]
    dsimp [g1]; rw [integral_const_mul, integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, h0, h1, h2]
    exact hbd.trans_lt ((div_lt_div_iff₀ hα_pos (by norm_num)).mpr
      (by linarith [(div_lt_iff₀ hδ).mp hlt_a]))
  obtain ⟨hI1L_int, hI1L_eq⟩ := tail_int_Iic_sub (R := R) hg1_oi
  obtain ⟨hI1R_int, hI1R_eq⟩ := tail_int_Ici_sub (R := R) hg1_oi
  have hI1M_int : Integrable ((Set.Icc (-R) R).indicator fun _ ↦ (1 + R ^ 2) * η_in) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hI1M_lt : ∫ t, (Set.Icc (-R) R).indicator (fun _ ↦ (1 + R ^ 2) * η_in) t < δ / 4 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by linarith), smul_eq_mul, show R - -R = 2 * R by ring]
    exact (by ring : 2 * R * ((1 + R ^ 2) * η_in) = (2 * R * (1 + R ^ 2)) * η_in).trans_lt
      ((mul_lt_mul_of_pos_left hη_l1 (by positivity)).trans_eq (by field_simp))
  have hw_L : ∀ t ≤ -R, (1 + t ^ 2) * |hΦ t| ≤ g1 (-R - t) := fun t ht ↦
    (mul_le_mul_of_nonneg_left (hΦ_left t ht) (by positivity)).trans_eq (by dsimp [g1]; ring)
  have hw_R : ∀ t ≥ R, (1 + t ^ 2) * |hΦ t| ≤ g1 (t - R) := fun t ht ↦
    (mul_le_mul_of_nonneg_left (hΦ_right t ht) (by positivity)).trans_eq (by dsimp [g1]; ring)
  have hg1L_nn : ∀ t ∈ Set.Iic (-R), 0 ≤ g1 (-R - t) := fun _ ht ↦ by
    dsimp [g1]; have := sub_nonneg.mpr ht; positivity
  have hg1R_nn : ∀ t ∈ Set.Ici R, 0 ≤ g1 (t - R) := fun _ ht ↦ by
    dsimp [g1]; have := sub_nonneg.mpr ht; positivity
  have hw_asm : AEStronglyMeasurable (fun t : ℝ ↦ 1 + t ^ 2) volume :=
    (continuous_const.add (continuous_id.pow 2)).aestronglyMeasurable
  have ht2_le : ∀ t ∈ Set.Icc (-R) R, t ^ 2 ≤ R ^ 2 := fun t ht ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
  obtain ⟨hl1_int, hl1_le⟩ := tail_pieces_integrable (F := fun t ↦ (1 + t ^ 2) * |hΦ t - u t|)
    (hw_asm.mul (hΦ_asm.sub hu_asm).norm) (fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
    hg1L_nn (fun _ _ ↦ by positivity) hg1R_nn hI1L_int hI1M_int hI1R_int
    (fun t ht ↦ by rw [hu_supp t (by linarith [neg_le_abs t]), sub_zero]; exact hw_L t ht)
    (fun t ht ↦ mul_le_mul (by linarith [ht2_le t ht]) (hΦ_in t ht).le (abs_nonneg _)
      (by positivity))
    (fun t ht ↦ by rw [hu_supp t (by linarith [le_abs_self t]), sub_zero]; exact hw_R t ht)
  have hΦ1_int := (tail_pieces_integrable (F := fun t ↦ (1 + t ^ 2) * |hΦ t|)
    (hw_asm.mul hΦ_asm.norm) (fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _)) hg1L_nn
    (fun _ _ ↦ by positivity) hg1R_nn hI1L_int ((integrableOn_const (C := (1 + R ^ 2) * V)
      (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc)
    hI1R_int hw_L (fun t ht ↦ mul_le_mul (by linarith [ht2_le t ht]) (hΦ_bdd t) (abs_nonneg _)
      (by positivity)) hw_R).1
  rw [hI1L_eq, hI1R_eq] at hl1_le
  have hη_le_δ : η_in < δ := lt_of_le_of_lt (min_le_left _ _) (div_lt_self hδ
    (by have := Real.sqrt_pos.mpr (by linarith : 0 < 2 * R + 1); linarith))
  exact ⟨fun t ht ↦ (hΦ_in t ht).trans hη_le_δ, ⟨V, hV, hΦ_bdd⟩, hl2_int, hl2_sqrt, hl1_int,
    by linarith, hΦ2_int, hΦ1_int⟩

end Global1DSigmoid

/-! ### 3. Theorem 2: Un-truncated Global `SeparableANN` -/
section PhaseSpaceUATTheorem
/-- Continuous 1-Lipschitz velocity cutoff hat equal to `1` on `[-R₀, R₀]` and vanishing
outside `(-(R₀ + 1), R₀ + 1)`. -/
def hatCutoff (R₀ t : ℝ) : ℝ := max 0 (min 1 (R₀ + 1 - |t|))

lemma hatCutoff_def (R₀ : ℝ) : hatCutoff R₀ = fun t ↦ max 0 (min 1 (R₀ + 1 - |t|)) := by rfl
@[simp, grind =] lemma hatCutoff_apply (R₀ t : ℝ) :
    hatCutoff R₀ t = max 0 (min 1 (R₀ + 1 - |t|)) := by rfl
lemma hatCutoff_nonneg (R₀ t : ℝ) : 0 ≤ hatCutoff R₀ t := le_max_left _ _
lemma hatCutoff_le_one (R₀ t : ℝ) : hatCutoff R₀ t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
lemma hatCutoff_eq_one {R₀ t : ℝ} (ht : |t| ≤ R₀) : hatCutoff R₀ t = 1 := by
  rw [hatCutoff_apply, min_eq_left (by linarith), max_eq_right (by norm_num)]
lemma hatCutoff_eq_zero {R₀ t : ℝ} (ht : R₀ + 1 ≤ |t|) : hatCutoff R₀ t = 0 := by
  rw [hatCutoff_apply, min_eq_right (by linarith), max_eq_left (by linarith)]

lemma abs_hatCutoff_sub_le (R₀ s t : ℝ) : |hatCutoff R₀ s - hatCutoff R₀ t| ≤ |s - t| := by
  have h1 : |hatCutoff R₀ s - hatCutoff R₀ t| ≤
      |min 1 (R₀ + 1 - |s|) - min 1 (R₀ + 1 - |t|)| := by
    simpa [hatCutoff_apply] using
      abs_max_sub_max_le_max 0 (min 1 (R₀ + 1 - |s|)) 0 (min 1 (R₀ + 1 - |t|))
  have h2 : |min 1 (R₀ + 1 - |s|) - min 1 (R₀ + 1 - |t|)| ≤ |(R₀ + 1 - |s|) - (R₀ + 1 - |t|)| :=
    by simpa using abs_min_sub_min_le_max 1 (R₀ + 1 - |s|) 1 (R₀ + 1 - |t|)
  rw [show (R₀ + 1 - |s|) - (R₀ + 1 - |t|) = |t| - |s| by ring] at h2
  exact h1.trans (h2.trans ((abs_abs_sub_abs_le_abs_sub t s).trans_eq (abs_sub_comm t s)))

lemma continuous_hatCutoff (R₀ : ℝ) : Continuous (hatCutoff R₀) := by rw [hatCutoff_def]; fun_prop

private lemma continuous_prod_hatCutoff (R₀ : ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ ∏ k : Fin 3, hatCutoff R₀ (v k)) :=
  continuous_finsetProd Finset.univ fun k _ ↦
    (continuous_hatCutoff R₀).comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
private lemma prod_hatCutoff_bounds (R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (∏ k : Fin 3, hatCutoff R₀ (v k)) ∧ (∏ k : Fin 3, hatCutoff R₀ (v k)) ≤ 1 := by
  refine ⟨Finset.prod_nonneg fun k _ ↦ hatCutoff_nonneg R₀ (v k), ?_⟩; rw [Fin.prod_univ_three]
  nlinarith [mul_nonneg (hatCutoff_nonneg R₀ (v 0)) (hatCutoff_nonneg R₀ (v 1)),
    hatCutoff_nonneg R₀ (v 0), hatCutoff_nonneg R₀ (v 1), hatCutoff_nonneg R₀ (v 2),
    hatCutoff_le_one R₀ (v 0), hatCutoff_le_one R₀ (v 1), hatCutoff_le_one R₀ (v 2)]
private lemma prod_hatCutoff_eq_one {R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ velBox R₀) :
    ∏ k : Fin 3, hatCutoff R₀ (v k) = 1 :=
  Finset.prod_eq_one fun k _ ↦ hatCutoff_eq_one (abs_le.mpr (hv k))
private lemma prod_hatCutoff_eq_zero {R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∉ velBox (R₀ + 1)) : ∏ k : Fin 3, hatCutoff R₀ (v k) = 0 := by
  simp only [mem_velBox, not_forall] at hv; obtain ⟨k, hk⟩ := hv
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hk
  refine Finset.prod_eq_zero (Finset.mem_univ k) (hatCutoff_eq_zero ?_)
  rcases hk with h1 | h2 <;> [exact le_trans (by linarith) (neg_le_abs _);
    exact le_trans (by linarith) (le_abs_self _)]

private def stackSingleHidden1D {r M : ℕ} (w₁ b₁ w₂ : Fin r → Fin M → ℝ) (b₂ : Fin r → ℝ) : ANN :=
  let W₁ := Matrix.of fun (m : Fin (r * M)) (_ : Fin 1) ↦ w₁ (finProdFinEquiv.symm m).1
    (finProdFinEquiv.symm m).2
  let bias₁ : Fin (r * M) → ℝ := fun m ↦ b₁ (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  let W₂ := Matrix.of fun (j : Fin r) (m : Fin (r * M)) ↦
    let p := finProdFinEquiv.symm m; if p.1 = j then w₂ p.1 p.2 else 0
  ⟨1, r, ANNChain.cons ⟨W₁, bias₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩
private lemma realize_stackSingleHidden1D {r M : ℕ} (w₁ b₁ w₂ : Fin r → Fin M → ℝ)
    (b₂ : Fin r → ℝ) (a : ℝ → ℝ) (t : ℝ) (j : Fin r) :
    (stackSingleHidden1D w₁ b₁ w₂ b₂).realizeAt a rfl rfl (fun _ ↦ t) j =
      ∑ k : Fin M, w₂ j k * a (w₁ j k * t + b₁ j k) + b₂ j := by
  simp only [stackSingleHidden1D, ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_cons,
    ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_one, multidimAct_apply]; congr 1
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin r × Fin M ↦
    (if p.1 = j then w₂ p.1 p.2 else 0) * a (w₁ p.1 p.2 * t + b₁ p.1 p.2)) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  trans ∑ j' : Fin r, if j' = j then ∑ k : Fin M, w₂ j' k * a (w₁ j' k * t + b₁ j' k) else 0
  · refine Finset.sum_congr rfl fun j' _ ↦ ?_; split_ifs <;> simp
  · rw [Finset.sum_ite_eq' Finset.univ j _]; simp
private lemma stack_pad_sum_eq {N M : ℕ} (hNM : N ≤ M) (w₁ b₁ w₂ : Fin N → ℝ)
    (a : ℝ → ℝ) (t : ℝ) :
    (∑ k : Fin M, (if hk : (k : ℕ) < N then w₂ ⟨k, hk⟩ else 0) *
      a ((if hk : (k : ℕ) < N then w₁ ⟨k, hk⟩ else 0) * t +
        (if hk : (k : ℕ) < N then b₁ ⟨k, hk⟩ else 0))) =
      ∑ k : Fin N, w₂ k * a (w₁ k * t + b₁ k) := by
  let F : ℕ → ℝ := fun k ↦ if hk : k < N then w₂ ⟨k, hk⟩ * a (w₁ ⟨k, hk⟩ * t + b₁ ⟨k, hk⟩) else 0
  have hL : (∑ k : Fin M, (if hk : (k : ℕ) < N then w₂ ⟨k, hk⟩ else 0) *
      a ((if hk : (k : ℕ) < N then w₁ ⟨k, hk⟩ else 0) * t +
        (if hk : (k : ℕ) < N then b₁ ⟨k, hk⟩ else 0))) = ∑ k ∈ Finset.range M, F k :=
    (Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; split_ifs <;> simp).trans
      (Fin.sum_univ_eq_sum_range F M)
  have hR : (∑ k : Fin N, w₂ k * a (w₁ k * t + b₁ k)) = ∑ k ∈ Finset.range N, F k :=
    (Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; simp [k.isLt]).trans
      (Fin.sum_univ_eq_sum_range F N)
  rw [hL, hR, show M = N + (M - N) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun k _ ↦ by simp [F] : ∀ x ∈ Finset.range (M - N), F (N + x) = 0),
    add_zero]

private lemma coordEval_eq_realizeAt {d r : ℕ} (S : SeparableANN d r) (a : ℝ → ℝ)
    (i : Fin d) {B : ANN} (hbody : S.body i = B) (hin : B.inDim = 1) (hout : B.outDim = r)
    (j : Fin r) (t : ℝ) : S.coordEval a i j t = B.realizeAt a hin hout (fun _ ↦ t) j := by
  have h : ∀ (B₁ B₂ : ANN) (_ : B₁ = B₂) (hi₁ : B₁.inDim = 1) (ho₁ : B₁.outDim = r)
      (hi₂ : B₂.inDim = 1) (ho₂ : B₂.outDim = r),
      B₁.realizeAt a hi₁ ho₁ (fun _ ↦ t) j = B₂.realizeAt a hi₂ ho₂ (fun _ ↦ t) j := by
    intro B₁ B₂ hb _ _ _ _; subst hb; rfl
  rw [SeparableANN.coordEval_def]; exact h _ _ hbody _ _ hin hout
private lemma coordEval_of_body_eq {d r : ℕ} (S₁ S₂ : SeparableANN d r) (a : ℝ → ℝ)
    (i : Fin d) (hbody : S₁.body i = S₂.body i) (j : Fin r) (t : ℝ) :
    S₁.coordEval a i j t = S₂.coordEval a i j t := by
  rw [coordEval_eq_realizeAt S₁ a i hbody (S₂.body_inDim i) (S₂.body_outDim i) j t,
    SeparableANN.coordEval_def]

private lemma euclid3_homeomorph_ofLp_me :
    MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) :=
  (⟨WithLp.equiv 2 (Fin 3 → ℝ), PiLp.continuous_ofLp 2 _, PiLp.continuous_toLp 2 _⟩ :
    EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ)).measurableEmbedding
private lemma tensor3_l2_bound (g : Fin 3 → ℝ → ℝ)
    (hg : ∀ k, Integrable (fun t ↦ g k t ^ 2) volume) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (∏ k : Fin 3, g k (v k)) ^ 2) volume ∧
      Real.sqrt (∫ v : EuclideanSpace ℝ (Fin 3), (∏ k : Fin 3, g k (v k)) ^ 2) =
        ∏ k : Fin 3, Real.sqrt (∫ t, g k t ^ 2) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (∏ k : Fin 3, g k (v k)) ^ 2) =
      fun v ↦ ∏ k : Fin 3, (g k (v.ofLp k)) ^ 2 := by ext v; rw [Finset.prod_pow]
  have hpi : Integrable (fun w : Fin 3 → ℝ ↦ ∏ k : Fin 3, g k (w k) ^ 2) volume := by
    rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod hg
  have hval : ∫ v : EuclideanSpace ℝ (Fin 3), ∏ k : Fin 3, g k (v.ofLp k) ^ 2 =
      ∏ k : Fin 3, ∫ t, g k t ^ 2 :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).integral_comp euclid3_homeomorph_ofLp_me
      (fun w : Fin 3 → ℝ ↦ ∏ k : Fin 3, g k (w k) ^ 2)).trans
      (MeasureTheory.integral_fintype_prod_volume_eq_prod fun k t ↦ g k t ^ 2)
  rw [heq]; refine ⟨((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
    euclid3_homeomorph_ofLp_me).mpr hpi, ?_⟩
  rw [hval, Fin.prod_univ_three, Fin.prod_univ_three, Real.sqrt_mul (mul_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
private lemma tensor3_weight_l1_bound (g : Fin 3 → ℝ → ℝ) (hg_cont : ∀ k, Continuous (g k))
    (hg : ∀ k, Integrable (fun t ↦ (1 + t ^ 2) * |g k t|) volume) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        (∏ k : Fin 3, g k (v k)) * bgkWeight v) volume ∧
      ∫ v : EuclideanSpace ℝ (Fin 3), |(∏ k : Fin 3, g k (v k)) * bgkWeight v| ≤
        ∏ k : Fin 3, ∫ t, (1 + t ^ 2) * |g k t| := by
  have hpi : Integrable (fun w : Fin 3 → ℝ ↦
      ∏ k : Fin 3, (1 + w k ^ 2) * |g k (w k)|) volume := by
    rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod hg
  have hdom_int :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb euclid3_homeomorph_ofLp_me).mpr hpi
  have hdom_val : ∫ v : EuclideanSpace ℝ (Fin 3), ∏ k : Fin 3, (1 + v k ^ 2) * |g k (v k)| =
      ∏ k : Fin 3, ∫ t, (1 + t ^ 2) * |g k t| :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).integral_comp euclid3_homeomorph_ofLp_me
      (fun w : Fin 3 → ℝ ↦ ∏ k : Fin 3, (1 + w k ^ 2) * |g k (w k)|)).trans
      (MeasureTheory.integral_fintype_prod_volume_eq_prod fun k t ↦ (1 + t ^ 2) * |g k t|)
  have hpt : ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖(∏ k : Fin 3, g k (v k)) * bgkWeight v‖ ≤ ∏ k : Fin 3, (1 + v k ^ 2) * |g k (v k)| := by
    intro v; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bgkWeight_pos v), bgkWeight_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      show |∏ k : Fin 3, g k (v k)| = ∏ k : Fin 3, |g k (v k)| by
        simp [Fin.prod_univ_three, abs_mul]]
    have hw : 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ (1 + v 0 ^ 2) * (1 + v 1 ^ 2) * (1 + v 2 ^ 2) :=
      by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
        mul_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1)),
        mul_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 2)),
        mul_nonneg (sq_nonneg (v 1)) (sq_nonneg (v 2)),
        mul_nonneg (mul_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))) (sq_nonneg (v 2))]
    exact (mul_le_mul_of_nonneg_left hw (Finset.prod_nonneg fun k _ ↦ abs_nonneg _)).trans_eq
      (by simp only [Fin.prod_univ_three]; ring)
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (∏ k : Fin 3, g k (v k)) * bgkWeight v) := (continuous_finsetProd Finset.univ fun k _ ↦
    (hg_cont k).comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))).mul
      continuous_bgkWeight
  have hint := hdom_int.mono' hcont.aestronglyMeasurable (.of_forall hpt)
  exact ⟨hint, (integral_mono hint.abs hdom_int
    (fun v ↦ by simpa only [Function.comp_apply, Real.norm_eq_abs] using hpt v)).trans_eq hdom_val⟩
private lemma prod_three_sub_eq (a b : Fin 3 → ℝ) :
    (∏ k : Fin 3, a k) - ∏ k : Fin 3, b k =
      (a 0 - b 0) * a 1 * a 2 + b 0 * (a 1 - b 1) * a 2 + b 0 * b 1 * (a 2 - b 2) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]; ring
private lemma exists_nonneg_bound_on_compact {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {g : α → ℝ} (hg : Continuous g) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |g x| ≤ B := by
  obtain ⟨C, hC⟩ := (hK.image hg).isBounded.subset_closedBall 0
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩; have := hC ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)
private lemma prod3_le_prod3_of_nonneg {a b : Fin 3 → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hab : ∀ k, a k ≤ b k) : (∏ k : Fin 3, a k) ≤ ∏ k : Fin 3, b k := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  exact mul_le_mul (mul_le_mul (hab 0) (hab 1) (ha 1) ((ha 0).trans (hab 0))) (hab 2)
    (ha 2) (mul_nonneg ((ha 0).trans (hab 0)) ((ha 1).trans (hab 1)))
private lemma mem_velBox_of_ceil_le {v : EuclideanSpace ℝ (Fin 3)} {n : ℕ}
    (hn : Nat.ceil ‖v‖ ≤ n) : v ∈ velBox (n : ℝ) := fun k ↦
  abs_le.mp ((PiLp.norm_apply_le v k).trans ((Nat.le_ceil ‖v‖).trans (Nat.cast_le.mpr hn)))
private lemma exists_velBox_tail_cut {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_nonneg : ∀ x ∈ Ω, ∀ v, 0 ≤ f (x, v))
    (hf_memLp : MemLp f 2 (volume.restrict (Ω ×ˢ Set.univ)))
    (hf_int : ∀ᵐ x ∂(volume.restrict Ω), Integrable (fun v ↦ f (x, v) * bgkWeight v) volume)
    (hM_memLp : MemLp (fun x ↦ ∫ v, f (x, v) * bgkWeight v) 2 (volume.restrict Ω)) {η : ℝ}
    (hη : 0 < η) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ let f_cut := fun p ↦ f p * ∏ k : Fin 3, hatCutoff R₀ (p.2 k)
      MemLp (fun p ↦ f p - f_cut p) 2 (volume.restrict (Ω ×ˢ Set.univ)) ∧
      eLpNorm (fun p ↦ f p - f_cut p) 2 (volume.restrict (Ω ×ˢ Set.univ)) < ENNReal.ofReal η ∧
      MemLp (fun x ↦ ∫ v, (f (x, v) - f_cut (x, v)) * bgkWeight v) 2 (volume.restrict Ω) ∧
      eLpNorm (fun x ↦ ∫ v, (f (x, v) - f_cut (x, v)) * bgkWeight v) 2 (volume.restrict Ω) <
        ENNReal.ofReal η ∧
      ∀ᵐ x ∂(volume.restrict Ω), Integrable (fun v ↦ f_cut (x, v) * bgkWeight v) volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let ν3 : Measure (EuclideanSpace ℝ (Fin 3)) := volume
  have : IsFiniteMeasure μ := ⟨by simp [μ, hΩ.measure_lt_top]⟩
  have hprod_eq : volume.restrict (Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) =
      μ.prod ν3 := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_univ (μ := ν3), Measure.prod_restrict]
  have hf_prod : MemLp f 2 (μ.prod ν3) := hprod_eq ▸ hf_memLp
  have hF_lim : Filter.Tendsto (fun n : ℕ ↦ ∫ p,
      (Set.univ ×ˢ (velBox (n : ℝ))ᶜ).indicator (fun p ↦ f p ^ 2) p ∂(μ.prod ν3))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ p, (0 : ℝ) ∂(μ.prod ν3) by simp]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ f p ^ 2)
      (fun n ↦ (hf_prod.aestronglyMeasurable.pow 2).indicator
        (MeasurableSet.univ.prod (measurableSet_velBox n).compl)) hf_prod.integrable_sq
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (f := fun p ↦ f p ^ 2)
          (fun _ _ ↦ sq_nonneg _) p)]; exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) p)
      (.of_forall fun p ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖p.2‖)
        fun n hn ↦ by simp [mem_velBox_of_ceil_le hn])
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hF_lim).2 (η ^ 2) (by positivity))
  let M_tail : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x ↦ ∫ v, (velBox (n : ℝ))ᶜ.indicator (fun v ↦ f (x, v) * bgkWeight v) v
  have hM_tail_asm : ∀ n, AEStronglyMeasurable (M_tail n) μ := fun n ↦
    ((hf_prod.aestronglyMeasurable.mul
      (continuous_bgkWeight.comp continuous_snd).aestronglyMeasurable).indicator
      (MeasurableSet.univ.prod (measurableSet_velBox n).compl)).integral_prod_right'.congr
      (.of_forall fun x ↦ integral_congr_ae (.of_forall fun v ↦ by simp [Set.indicator]))
  have hΩ_meas := hΩ.isClosed.measurableSet
  have hM_tail_le : ∀ n, ∀ᵐ x ∂μ, (M_tail n x) ^ 2 ≤ (∫ v, f (x, v) * bgkWeight v) ^ 2 := by
    intro n; filter_upwards [ae_restrict_mem hΩ_meas, hf_int] with x hxΩ hx_int
    have hnn : ∀ v, 0 ≤ f (x, v) * bgkWeight v := fun v ↦
      mul_nonneg (hf_nonneg x hxΩ v) (bgkWeight_pos v).le
    exact pow_le_pow_left₀ (integral_nonneg fun v ↦ Set.indicator_nonneg (s := (velBox (n : ℝ))ᶜ)
      (f := fun v ↦ f (x, v) * bgkWeight v) (fun v _ ↦ hnn v) v)
      (integral_mono (hx_int.indicator (measurableSet_velBox n).compl) hx_int
        (Set.indicator_le_self' fun v _ ↦ hnn v)) 2
  have hM_lim : Filter.Tendsto (fun n : ℕ ↦ ∫ x, (M_tail n x) ^ 2 ∂μ) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ x, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (∫ v, f (x, v) * bgkWeight v) ^ 2)
      (fun n ↦ (hM_tail_asm n).pow 2) hM_memLp.integrable_sq
      (fun n ↦ (hM_tail_le n).mono fun x hx ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
      (by
        filter_upwards [ae_restrict_mem hΩ_meas, hf_int] with x hxΩ hx_int
        have hnn : ∀ v, 0 ≤ f (x, v) * bgkWeight v := fun v ↦
          mul_nonneg (hf_nonneg x hxΩ v) (bgkWeight_pos v).le
        have hsub : Filter.Tendsto (fun n : ℕ ↦ M_tail n x) Filter.atTop (nhds 0) := by
          rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 3), (0 : ℝ) ∂volume by simp]
          refine tendsto_integral_of_dominated_convergence (fun v ↦ f (x, v) * bgkWeight v)
            (fun n ↦ hx_int.aestronglyMeasurable.indicator (measurableSet_velBox n).compl) hx_int
            (fun n ↦ .of_forall fun v ↦ by
              rw [Real.norm_of_nonneg (Set.indicator_nonneg (s := (velBox (n : ℝ))ᶜ)
                (f := fun v ↦ f (x, v) * bgkWeight v) (fun v _ ↦ hnn v) v)]
              exact Set.indicator_le_self' (fun v _ ↦ hnn v) v)
            (.of_forall fun v ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖v‖)
              fun n hn ↦ by simp [mem_velBox_of_ceil_le hn])
        simpa using hsub.pow 2)
  obtain ⟨N₂, hN₂⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hM_lim).2 (η ^ 2) (by positivity))
  let R₀ : ℝ := ((max (max N₁ N₂) 1 : ℕ) : ℝ)
  have hN₁_le : (N₁ : ℝ) ≤ R₀ := Nat.cast_le.mpr (le_trans (le_max_left N₁ N₂) (le_max_left _ 1))
  have hN₂_le : (N₂ : ℝ) ≤ R₀ := Nat.cast_le.mpr (le_trans (le_max_right N₁ N₂) (le_max_left _ 1))
  have h1_le : (1 : ℝ) ≤ R₀ := by
    simpa only [Nat.cast_one] using Nat.cast_le (α := ℝ).mpr (le_max_right (max N₁ N₂) 1)
  refine ⟨R₀, h1_le, ?_⟩; intro f_cut
  have hdiff_asm : AEStronglyMeasurable (fun p ↦ f p - f_cut p) (μ.prod ν3) :=
    hf_prod.aestronglyMeasurable.sub (hf_prod.aestronglyMeasurable.mul
      ((continuous_prod_hatCutoff R₀).comp continuous_snd).aestronglyMeasurable)
  have hdiff_pt : ∀ p, (f p - f_cut p) ^ 2 ≤
      (Set.univ ×ˢ (velBox (N₁ : ℝ))ᶜ).indicator (fun p ↦ f p ^ 2) p := fun p ↦ by
    by_cases hv : p.2 ∈ velBox R₀
    · rw [show f p - f_cut p = 0 by dsimp [f_cut]; rw [prod_hatCutoff_eq_one hv]; ring,
        sq, zero_mul]; exact Set.indicator_nonneg (f := fun p ↦ f p ^ 2) (fun _ _ ↦ sq_nonneg _) p
    · rw [Set.indicator_of_mem (⟨Set.mem_univ p.1, fun h ↦ hv (velBox_mono hN₁_le h)⟩ :
        p ∈ Set.univ ×ˢ (velBox (N₁ : ℝ))ᶜ), show f p - f_cut p =
        f p * (1 - ∏ k : Fin 3, hatCutoff R₀ (p.2 k)) by dsimp [f_cut]; ring, mul_pow]
      nlinarith [sq_nonneg (f p), pow_le_one₀ (by linarith [(prod_hatCutoff_bounds R₀ p.2).2] :
        0 ≤ 1 - ∏ k : Fin 3, hatCutoff R₀ (p.2 k))
        (by linarith [(prod_hatCutoff_bounds R₀ p.2).1]) (n := 2)]
  have hdom1 := hf_prod.integrable_sq.indicator
    (MeasurableSet.univ.prod (measurableSet_velBox N₁).compl)
  have hdiff_sq_int : Integrable (fun p ↦ (f p - f_cut p) ^ 2) (μ.prod ν3) :=
    hdom1.mono' (hdiff_asm.pow 2)
      (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_pt p)
  have hdiff_mem := (memLp_two_iff_integrable_sq hdiff_asm).mpr hdiff_sq_int
  have hdiff_lt : eLpNorm (fun p ↦ f p - f_cut p) 2 (volume.restrict (Ω ×ˢ Set.univ)) <
      ENNReal.ofReal η := by
    rw [hprod_eq, eLpNorm_two_eq_ofReal_sqrt_integral_sq hdiff_mem,
      ENNReal.ofReal_lt_ofReal_iff hη]
    exact (Real.sqrt_lt' hη).mpr
      ((integral_mono hdiff_sq_int hdom1 hdiff_pt).trans_lt (hN₁ N₁ le_rfl))
  have hm_asm : AEStronglyMeasurable (fun x ↦ ∫ v, (f (x, v) - f_cut (x, v)) * bgkWeight v) μ :=
    (hdiff_asm.mul
      (continuous_bgkWeight.comp continuous_snd).aestronglyMeasurable).integral_prod_right'
  have hMtail2_int : Integrable (fun x ↦ (M_tail N₂ x) ^ 2) μ :=
    hM_memLp.integrable_sq.mono' ((hM_tail_asm N₂).pow 2)
      ((hM_tail_le N₂).mono fun x hx ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have hm_pt : ∀ᵐ x ∂μ,
      (∫ v, (f (x, v) - f_cut (x, v)) * bgkWeight v) ^ 2 ≤ (M_tail N₂ x) ^ 2 := by
    filter_upwards [ae_restrict_mem hΩ_meas, hf_int] with x hxΩ hx_int
    have hfac : ∀ v, (f (x, v) - f_cut (x, v)) * bgkWeight v =
        (1 - ∏ k : Fin 3, hatCutoff R₀ (v k)) * (f (x, v) * bgkWeight v) := fun v ↦ by
      dsimp [f_cut]; ring
    have hint_diff : Integrable (fun v ↦ (f (x, v) - f_cut (x, v)) * bgkWeight v) volume := by
      rw [funext hfac]; exact hx_int.bdd_mul (c := 1)
        (continuous_const.sub (continuous_prod_hatCutoff R₀)).aestronglyMeasurable
        (.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (by linarith [(prod_hatCutoff_bounds R₀ v).2])]
          linarith [(prod_hatCutoff_bounds R₀ v).1])
    have hpt_v : ∀ v, |(f (x, v) - f_cut (x, v)) * bgkWeight v| ≤
        (velBox (N₂ : ℝ))ᶜ.indicator (fun v ↦ f (x, v) * bgkWeight v) v := fun v ↦ by
      have hnn : 0 ≤ f (x, v) * bgkWeight v := mul_nonneg (hf_nonneg x hxΩ v) (bgkWeight_pos v).le
      rw [hfac v, abs_of_nonneg (mul_nonneg (by linarith [(prod_hatCutoff_bounds R₀ v).2]) hnn)]
      by_cases hv : v ∈ velBox R₀
      · rw [prod_hatCutoff_eq_one hv, sub_self, zero_mul]
        exact Set.indicator_nonneg (f := fun v ↦ f (x, v) * bgkWeight v)
          (fun w _ ↦ mul_nonneg (hf_nonneg x hxΩ w) (bgkWeight_pos w).le) v
      · rw [Set.indicator_of_mem (fun h ↦ hv (velBox_mono hN₂_le h))]
        exact mul_le_of_le_one_left hnn (by linarith [(prod_hatCutoff_bounds R₀ v).1])
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      (abs_integral_le_integral_abs.trans (integral_mono hint_diff.abs
        (hx_int.indicator (measurableSet_velBox N₂).compl) hpt_v)) 2)
  have hm_sq_int : Integrable (fun x ↦ (∫ v, (f (x, v) - f_cut (x, v)) * bgkWeight v) ^ 2) μ :=
    hMtail2_int.mono' (hm_asm.pow 2)
      (hm_pt.mono fun x hx ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have hm_mem := (memLp_two_iff_integrable_sq hm_asm).mpr hm_sq_int
  have hm_lt : eLpNorm (fun x ↦ ∫ v, (f (x, v) - f_cut (x, v)) * bgkWeight v) 2 μ <
      ENNReal.ofReal η := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hm_mem, ENNReal.ofReal_lt_ofReal_iff hη]
    exact (Real.sqrt_lt' hη).mpr
      ((integral_mono_ae hm_sq_int hMtail2_int hm_pt).trans_lt (hN₂ N₂ le_rfl))
  refine ⟨hprod_eq.symm ▸ hdiff_mem, hdiff_lt, hm_mem, hm_lt, hf_int.mono fun x hx_int ↦ ?_⟩
  rw [show (fun v ↦ f_cut (x, v) * bgkWeight v) =
    fun v ↦ (∏ k : Fin 3, hatCutoff R₀ (v k)) * (f (x, v) * bgkWeight v) by
      ext v; dsimp [f_cut]; ring]
  exact hx_int.bdd_mul (c := 1) (continuous_prod_hatCutoff R₀).aestronglyMeasurable (.of_forall
    fun v ↦ by rw [Real.norm_of_nonneg (prod_hatCutoff_bounds R₀ v).1]; exact
      (prod_hatCutoff_bounds R₀ v).2)
private lemma spinn_compact_cut_approx {d : ℕ} (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_memLp : MemLp f 2 (volume.restrict (Ω ×ˢ Set.univ))) {R₀ η : ℝ} (hR₀ : 1 ≤ R₀)
    (hη : 0 < η) :
    let f_cut := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
      f p * ∏ k : Fin 3, hatCutoff R₀ (p.2 k)
    ∃ (r : ℕ) (S₀ : SeparableANN (d + 3) r), (∀ i, (S₀.body i).length = 2) ∧
      let S_cut := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
        spinnProdEval Real.sigmoid S₀ p * ∏ k : Fin 3, hatCutoff R₀ (p.2 k)
      MemLp (fun p ↦ f_cut p - S_cut p) 2 (volume.restrict (Ω ×ˢ Set.univ)) ∧
      eLpNorm (fun p ↦ f_cut p - S_cut p) 2 (volume.restrict (Ω ×ˢ Set.univ)) < ENNReal.ofReal η ∧
      MemLp (fun x ↦ ∫ v, (f_cut (x, v) - S_cut (x, v)) * bgkWeight v) 2 (volume.restrict Ω) ∧
      eLpNorm (fun x ↦ ∫ v, (f_cut (x, v) - S_cut (x, v)) * bgkWeight v) 2 (volume.restrict Ω) <
        ENNReal.ofReal η ∧ ∀ x, Integrable (fun v ↦ S_cut (x, v) * bgkWeight v) volume := by
  intro f_cut; let R₁ : ℝ := R₀ + 1; have hR₁_nn : 0 ≤ R₁ := by dsimp [R₁]; linarith
  have hbox_meas := measurableSet_velBox R₁; have hbox_comp := isCompact_velBox R₁
  let C_mom : ℝ := (1 + (Real.sqrt 3 * R₁) ^ 2) * Real.sqrt (volume (velBox R₁)).toReal
  have hC_mom_nn : 0 ≤ C_mom := by positivity
  let δ_box : ℝ := η / (C_mom + 1); have hδ_box_pos : 0 < δ_box := by positivity
  have hf_box : MemLp f 2 (volume.restrict (Ω ×ˢ velBox R₁)) :=
    hf_memLp.mono_measure (Measure.restrict_mono (Set.prod_mono_right (Set.subset_univ _)) le_rfl)
  obtain ⟨r, S₀, hlen, hS₀_lt, _⟩ :=
    spinn_universal_approx_L2_prod (Nat.add_pos_left hd 3) hΩ hbox_comp hf_box hδ_box_pos
  refine ⟨r, S₀, hlen, ?_⟩; intro S_cut
  have hS₀_cont := continuous_spinnProdEval (contDiff_sigmoid' (k := 1)).continuous S₀
  have hdiff_box_mem := hf_box.sub ((memLp_two_iff_integrable_sq
    hS₀_cont.aestronglyMeasurable).mpr
      ((hS₀_cont.pow 2).continuousOn.integrableOn_compact (hΩ.prod hbox_comp)))
  have hpt_le : ∀ p, ‖f_cut p - S_cut p‖ ≤ ‖f p - spinnProdEval Real.sigmoid S₀ p‖ := fun p ↦ by
    rw [show f_cut p - S_cut p = (f p - spinnProdEval Real.sigmoid S₀ p) *
      ∏ k : Fin 3, hatCutoff R₀ (p.2 k) by dsimp [f_cut, S_cut]; ring, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (prod_hatCutoff_bounds R₀ p.2).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (prod_hatCutoff_bounds R₀ p.2).2
  have hcut_asm : AEStronglyMeasurable (fun p ↦ f_cut p - S_cut p)
      (volume.restrict (Ω ×ˢ velBox R₁)) := by
    rw [show (fun p ↦ f_cut p - S_cut p) = fun p ↦ (f p - spinnProdEval Real.sigmoid S₀ p) *
      ∏ k : Fin 3, hatCutoff R₀ (p.2 k) by ext p; dsimp [f_cut, S_cut]; ring]
    exact hdiff_box_mem.aestronglyMeasurable.mul
      ((continuous_prod_hatCutoff R₀).comp continuous_snd).aestronglyMeasurable
  have hcut_box_mem := hdiff_box_mem.norm.mono' hcut_asm (.of_forall hpt_le)
  have hcut_box_lt := (eLpNorm_mono_ae hcut_asm (.of_forall hpt_le)).trans_lt hS₀_lt
  have hcut_ind : (fun p ↦ f_cut p - S_cut p) =
      (Set.univ ×ˢ velBox R₁).indicator (fun p ↦ f_cut p - S_cut p) := by
    ext p; by_cases hv : p.2 ∈ velBox R₁
    · rw [Set.indicator_of_mem (⟨Set.mem_univ p.1, hv⟩ : p ∈ Set.univ ×ˢ velBox R₁)]
    · rw [Set.indicator_of_notMem (by simp [hv] : p ∉ Set.univ ×ˢ velBox R₁)]
      dsimp [f_cut, S_cut]; rw [prod_hatCutoff_eq_zero hv, mul_zero, mul_zero, sub_self]
  have hrest_eq : (volume.restrict (Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))).restrict
      (Set.univ ×ˢ velBox R₁) = volume.restrict (Ω ×ˢ velBox R₁) := by
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod hbox_meas), Set.prod_inter_prod,
      Set.univ_inter, Set.inter_univ]
  have hcut_mem : MemLp (fun p ↦ f_cut p - S_cut p) 2 (volume.restrict (Ω ×ˢ Set.univ)) := by
    rw [hcut_ind, memLp_indicator_iff_restrict
      (MeasurableSet.univ.prod hbox_meas).nullMeasurableSet, hrest_eq]; exact hcut_box_mem
  have hcut_lt : eLpNorm (fun p ↦ f_cut p - S_cut p) 2 (volume.restrict (Ω ×ˢ Set.univ)) <
      ENNReal.ofReal η := by
    conv_lhs => rw [hcut_ind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (MeasurableSet.univ.prod hbox_meas).nullMeasurableSet, hrest_eq]
    exact hcut_box_lt.trans_le (ENNReal.ofReal_le_ofReal (div_le_self hη.le (by linarith)))
  have hmom_eq : (fun x ↦ ∫ v, (f_cut (x, v) - S_cut (x, v)) * bgkWeight v) =
      fun x ↦ ∫ v in velBox R₁, (f_cut (x, v) - S_cut (x, v)) * bgkWeight v := by
    ext x; rw [← integral_indicator hbox_meas]; congr 1; ext v; by_cases hv : v ∈ velBox R₁
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv]; dsimp [f_cut, S_cut]
      rw [prod_hatCutoff_eq_zero hv, mul_zero, mul_zero, sub_self, zero_mul]
  have hmom_mem := (sqrt_integral_velocity_moment_le_of_compact hΩ hbox_comp (by positivity)
    (fun v hv ↦ norm_le_of_mem_velBox hR₁_nn hv) hcut_box_mem).1
  have hmom_le := eLpNorm_velocity_moment_le_of_compact hΩ hbox_comp (by positivity)
    (fun v hv ↦ norm_le_of_mem_velBox hR₁_nn hv) hcut_box_mem
  change eLpNorm (fun x ↦ ∫ v in velBox R₁, (f_cut (x, v) - S_cut (x, v)) * bgkWeight v) 2
      (volume.restrict Ω) ≤ eLpNorm (fun p ↦ f_cut p - S_cut p) 2
      (volume.restrict (Ω ×ˢ velBox R₁)) * ENNReal.ofReal C_mom at hmom_le
  have hmom_lt : eLpNorm (fun x ↦ ∫ v, (f_cut (x, v) - S_cut (x, v)) * bgkWeight v) 2
      (volume.restrict Ω) < ENNReal.ofReal η := by
    rw [hmom_eq]; refine hmom_le.trans_lt ?_; rcases eq_or_lt_of_le hC_mom_nn with hC0 | hCpos
    · rw [← hC0, ENNReal.ofReal_zero, mul_zero]; exact ENNReal.ofReal_pos.mpr hη
    · refine (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top
        hcut_box_lt).trans_le ?_
      rw [← ENNReal.ofReal_mul hδ_box_pos.le]; refine ENNReal.ofReal_le_ofReal ?_
      have hdiv : C_mom / (C_mom + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [show δ_box * C_mom = η * (C_mom / (C_mom + 1)) from by dsimp [δ_box]; ring]
  refine ⟨hcut_mem, hcut_lt, hmom_eq ▸ hmom_mem, hmom_lt, fun x ↦ ?_⟩
  have hcont : Continuous (fun v ↦ S_cut (x, v) * bgkWeight v) :=
    ((hS₀_cont.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_prod_hatCutoff R₀)).mul continuous_bgkWeight
  rw [show (fun v ↦ S_cut (x, v) * bgkWeight v) =
    (velBox R₁).indicator (fun v ↦ S_cut (x, v) * bgkWeight v) by
      ext v; by_cases hv : v ∈ velBox R₁
      · simp [hv]
      · rw [Set.indicator_of_notMem hv]; dsimp [S_cut]
        rw [prod_hatCutoff_eq_zero hv, mul_zero, zero_mul]]
  exact (hcont.continuousOn.integrableOn_compact hbox_comp).integrable_indicator hbox_meas
private lemma spinn_replace_velocity_bodies {d r : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (S₀ : SeparableANN (d + 3) r) (hlen₀ : ∀ i, (S₀.body i).length = 2)
    {R₀ η : ℝ} (hR₀ : 1 ≤ R₀) (hη : 0 < η) :
    let S_cut := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
      spinnProdEval Real.sigmoid S₀ p * ∏ k : Fin 3, hatCutoff R₀ (p.2 k)
    ∃ S : SeparableANN (d + 3) r, (∀ i, (S.body i).length = 2) ∧
      (∀ x, Integrable (fun v ↦ spinnProdEval Real.sigmoid S (x, v) * bgkWeight v) volume) ∧
      MemLp (fun p ↦ S_cut p - spinnProdEval Real.sigmoid S p) 2
        (volume.restrict (Ω ×ˢ Set.univ)) ∧
      eLpNorm (fun p ↦ S_cut p - spinnProdEval Real.sigmoid S p) 2
        (volume.restrict (Ω ×ˢ Set.univ)) < ENNReal.ofReal η ∧
      MemLp (fun x ↦ ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) 2
        (volume.restrict Ω) ∧
      eLpNorm (fun x ↦ ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) 2
        (volume.restrict Ω) < ENNReal.ofReal η := by
  intro S_cut; rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have h0p : (fun p ↦ S_cut p - spinnProdEval Real.sigmoid S₀ p) = 0 := by ext p; simp [S_cut]
    have h0m : (fun x ↦ ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S₀ (x, v)) *
        bgkWeight v) = 0 := by ext x; simp [S_cut]
    refine ⟨S₀, hlen₀, fun x ↦ by
        rw [show (fun v ↦ spinnProdEval Real.sigmoid S₀ (x, v) * bgkWeight v) = 0 by ext v; simp]
        exact integrable_zero _ _ _,
      h0p ▸ MemLp.zero, by rw [h0p, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hη,
      h0m ▸ MemLp.zero, by rw [h0m, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hη⟩
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let ν3 : Measure (EuclideanSpace ℝ (Fin 3)) := volume
  have : IsFiniteMeasure μ := ⟨by simp [μ, hΩ.measure_lt_top]⟩
  have hprod_eq : volume.restrict (Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) = μ.prod ν3 :=
    by rw [Measure.volume_eq_prod, ← Measure.restrict_univ (μ := ν3), Measure.prod_restrict]
  let R₁ : ℝ := R₀ + 1; have hR₁_1 : 1 ≤ R₁ := by dsimp [R₁]; linarith
  let X_fn : Fin r → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ ∏ i : Fin d, S₀.coordEval Real.sigmoid (Fin.castAdd 3 i) j (x i)
  have hX_cont : ∀ j, Continuous (X_fn j) := fun j ↦ continuous_finsetProd _ fun i _ ↦
    ((S₀.contDiff_coordEval (contDiff_sigmoid' (k := 1)) (Fin.castAdd 3 i) j).continuous).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  choose CX hCX_nn hCX_le using fun j ↦ exists_nonneg_bound_on_compact hΩ (hX_cont j)
  let M_X : ℝ := 1 + ∑ j : Fin r, CX j; have hMX_pos : 0 < M_X := by
    have := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hCX_nn j; dsimp [M_X]; linarith
  have hX_le_MX : ∀ j, ∀ x ∈ Ω, |X_fn j x| ≤ M_X := fun j x hx ↦ (hCX_le j x hx).trans (by
    have := Finset.single_le_sum (f := CX) (fun i _ ↦ hCX_nn i) (Finset.mem_univ j)
    dsimp [M_X]; linarith)
  let u : Fin 3 → Fin r → ℝ → ℝ :=
    fun k j t ↦ S₀.coordEval Real.sigmoid (Fin.natAdd d k) j t * hatCutoff R₀ t
  have hu_cont : ∀ k j, Continuous (u k j) := fun k j ↦
    ((S₀.contDiff_coordEval (contDiff_sigmoid' (k := 1)) (Fin.natAdd d k) j).continuous).mul
      (continuous_hatCutoff R₀)
  have hu_supp : ∀ k j t, R₁ ≤ |t| → u k j t = 0 := fun k j t ht ↦ by
    dsimp [u]; rw [hatCutoff_eq_zero ht, mul_zero]
  have hLu_ex : ∀ (k : Fin 3) (j : Fin r), ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc (-R₁) R₁, ∀ t ∈ Set.Icc (-R₁) R₁, |u k j s - u k j t| ≤ L * |s - t| :=
    fun k j ↦ by
      let g := S₀.coordEval Real.sigmoid (Fin.natAdd d k) j
      have hg_c1 : ContDiff ℝ 1 g := S₀.contDiff_coordEval (contDiff_sigmoid' (k := 1)) _ _
      obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_nonneg_bound_on_compact isCompact_Icc hg_c1.continuous
      obtain ⟨B₁, _, hB₁⟩ :=
        exists_nonneg_bound_on_compact isCompact_Icc (hg_c1.continuous_deriv le_rfl)
      refine ⟨B₀ + B₁, by positivity, fun s hs t ht ↦ ?_⟩
      have hg_lip : |g s - g t| ≤ B₁ * |s - t| := by
        simpa [Real.norm_eq_abs] using (convex_Icc (-R₁) R₁).norm_image_sub_le_of_norm_deriv_le
          (fun z _ ↦ hg_c1.differentiable one_ne_zero z)
          (fun z hz ↦ by simpa [Real.norm_eq_abs] using hB₁ z hz) ht hs
      have htri := abs_add_le (g s * (hatCutoff R₀ s - hatCutoff R₀ t))
        ((g s - g t) * hatCutoff R₀ t)
      rw [abs_mul, abs_mul, abs_of_nonneg (hatCutoff_nonneg R₀ t), show g s *
        (hatCutoff R₀ s - hatCutoff R₀ t) + (g s - g t) * hatCutoff R₀ t = u k j s - u k j t by
          dsimp [u, g]; ring] at htri; exact htri.trans (by
        nlinarith [mul_le_mul (hB₀ s hs) (abs_hatCutoff_sub_le R₀ s t) (abs_nonneg _) hB₀_nn,
          mul_le_mul hg_lip (hatCutoff_le_one R₀ t) (hatCutoff_nonneg _ _) (by positivity)])
  choose Lu hLu_nn hLu_lip using hLu_ex
  have hu_l2_int : ∀ k j, Integrable (fun t ↦ u k j t ^ 2) volume := fun k j ↦ by
    rw [eq_indicator_Icc_of_supp (g := fun t ↦ u k j t ^ 2)
      (fun t ht ↦ by rw [hu_supp k j t ht]; ring)]
    exact ((hu_cont k j).pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hu_l1_int : ∀ k j, Integrable (fun t ↦ (1 + t ^ 2) * |u k j t|) volume := fun k j ↦ by
    rw [eq_indicator_Icc_of_supp (g := fun t ↦ (1 + t ^ 2) * |u k j t|)
      (fun t ht ↦ by rw [hu_supp k j t ht]; simp)]
    exact ((continuous_const.add (continuous_id.pow 2)).mul
      (hu_cont k j).abs).integrableOn_Icc.integrable_indicator measurableSet_Icc
  let item : Fin 3 → Fin r → ℝ := fun k j ↦
    Real.sqrt (∫ t, u k j t ^ 2) + ∫ t, (1 + t ^ 2) * |u k j t|
  have hitem_nn : ∀ k j, 0 ≤ item k j := fun k j ↦
    add_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ by positivity)
  let Cu : ℝ := 1 + ∑ k : Fin 3, ∑ j : Fin r, item k j
  have hu_bounds : ∀ k j, Real.sqrt (∫ t, u k j t ^ 2) ≤ Cu ∧
      ∫ t, (1 + t ^ 2) * |u k j t| ≤ Cu := fun k j ↦ by
    have h1 := Finset.single_le_sum (f := item k) (fun j' _ ↦ hitem_nn k j') (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin r, item k' j')
      (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ hitem_nn k' j') (Finset.mem_univ k)
    have hb : 0 ≤ ∫ t, (1 + t ^ 2) * |u k j t| := integral_nonneg fun _ ↦ by positivity
    dsimp [Cu, item] at h1 h2 ⊢; exact ⟨by linarith [Real.sqrt_nonneg (∫ t, u k j t ^ 2)],
      by linarith [Real.sqrt_nonneg (∫ t, u k j t ^ 2)]⟩
  let volΩ_sqrt : ℝ := Real.sqrt (volume Ω).toReal
  have hvolΩ_nn : 0 ≤ volΩ_sqrt := Real.sqrt_nonneg _
  let δ : ℝ := min 1 (η / (6 * (r : ℝ) * M_X * (volΩ_sqrt + 1) * (Cu + 1) ^ 2 + 1))
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  choose N_kj w1_kj b1_kj w2_kj b2_kj _ _ hkj_l2_int hkj_l2_lt hkj_l1_int hkj_l1_lt hkj_Φ2 hkj_Φ1
    using fun k j ↦ exists_singleHiddenLayer1D_sigmoid_approx_global hR₁_1 (hLu_nn k j)
      (hLu_lip k j) (hu_supp k j) hδ_pos
  let pad := fun {k : Fin 3} {j : Fin r} (f : Fin (N_kj k j) → ℝ)
    (m : Fin (Finset.univ.sup (N_kj k))) ↦ if hm : (m : ℕ) < N_kj k j then f ⟨m, hm⟩ else 0
  let velBody : Fin 3 → ANN := fun k ↦ stackSingleHidden1D (fun j ↦ pad (w1_kj k j))
    (fun j ↦ pad (b1_kj k j)) (fun j ↦ pad (w2_kj k j)) (b2_kj k)
  let S : SeparableANN (d + 3) r :=
    { body := Fin.addCases (fun i ↦ S₀.body (Fin.castAdd 3 i)) velBody
      body_inDim := Fin.addCases (fun i ↦ by simpa using S₀.body_inDim (Fin.castAdd 3 i))
        (fun k ↦ by simp [velBody, stackSingleHidden1D])
      body_outDim := Fin.addCases (fun i ↦ by simpa using S₀.body_outDim (Fin.castAdd 3 i))
        (fun k ↦ by simp [velBody, stackSingleHidden1D]) }
  have hS_len : ∀ i, (S.body i).length = 2 := Fin.addCases
    (fun i ↦ by simpa [S] using hlen₀ (Fin.castAdd 3 i))
    (fun k ↦ by simp [S, velBody, stackSingleHidden1D])
  have hS_space : ∀ i j t, S.coordEval Real.sigmoid (Fin.castAdd 3 i) j t =
      S₀.coordEval Real.sigmoid (Fin.castAdd 3 i) j t := fun i j t ↦
    coordEval_of_body_eq S S₀ Real.sigmoid (Fin.castAdd 3 i) (by simp [S]) j t
  let hΦ : Fin 3 → Fin r → ℝ → ℝ := fun k j t ↦
    (ANN.singleHiddenLayer1D (w1_kj k j) (b1_kj k j) (w2_kj k j) (b2_kj k j)).realize
      Real.sigmoid (fun _ ↦ t) 0
  have hS_vel : ∀ k j t, S.coordEval Real.sigmoid (Fin.natAdd d k) j t = hΦ k j t := fun k j t ↦ by
    refine (coordEval_eq_realizeAt S Real.sigmoid (Fin.natAdd d k)
      (B := stackSingleHidden1D (fun j ↦ pad (w1_kj k j)) (fun j ↦ pad (b1_kj k j))
        (fun j ↦ pad (w2_kj k j)) (b2_kj k)) (by simp [S, velBody]) rfl rfl j t).trans
      ((realize_stackSingleHidden1D _ _ _ _ _ _ _).trans ?_)
    dsimp only [pad, hΦ]; rw [stack_pad_sum_eq (Finset.le_sup (f := N_kj k) (Finset.mem_univ j)),
      ANN.realize_singleHiddenLayer1D]
  have hΦ_cont : ∀ k j, Continuous (hΦ k j) := fun k j ↦
    (funext fun t ↦ (hS_vel k j t).symm) ▸
      (S.contDiff_coordEval (contDiff_sigmoid' (k := 1)) _ _).continuous
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hΦ_l2_le : ∀ k j, Real.sqrt (∫ t, hΦ k j t ^ 2) ≤ Cu + 1 := fun k j ↦ by
    have hm1 : MemLp (fun t ↦ hΦ k j t - u k j t) 2 volume :=
      (memLp_two_iff_integrable_sq ((hΦ_cont k j).sub (hu_cont k j)).aestronglyMeasurable).mpr
        (hkj_l2_int k j)
    have hm2 :=
      (memLp_two_iff_integrable_sq (hu_cont k j).aestronglyMeasurable).mpr (hu_l2_int k j)
    have hmΦ := (memLp_two_iff_integrable_sq (hΦ_cont k j).aestronglyMeasurable).mpr (hkj_Φ2 k j)
    have htri := eLpNorm_add_le (μ := volume) (p := 2)
      (f := fun t ↦ hΦ k j t - u k j t) (g := u k j) (by norm_num)
    rw [show (fun t ↦ hΦ k j t - u k j t) + u k j = hΦ k j by ext t; simp,
      eLpNorm_two_eq_ofReal_sqrt_integral_sq hmΦ, eLpNorm_two_eq_ofReal_sqrt_integral_sq hm1,
      eLpNorm_two_eq_ofReal_sqrt_integral_sq hm2, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))] at htri
    exact htri.trans ((add_le_add (hkj_l2_lt k j).le (hu_bounds k j).1).trans (by linarith))
  have hΦ_l1_le : ∀ k j, ∫ t, (1 + t ^ 2) * |hΦ k j t| ≤ Cu + 1 := fun k j ↦ by
    have hpt : ∀ t, (1 + t ^ 2) * |hΦ k j t| ≤
        (1 + t ^ 2) * |hΦ k j t - u k j t| + (1 + t ^ 2) * |u k j t| := fun t ↦ by
      have : |hΦ k j t| ≤ |hΦ k j t - u k j t| + |u k j t| := by
        simpa [sub_add_cancel] using abs_add_le (hΦ k j t - u k j t) (u k j t)
      nlinarith [sq_nonneg t]
    exact ((integral_mono (hkj_Φ1 k j) ((hkj_l1_int k j).add (hu_l1_int k j)) hpt).trans_eq
      (integral_add (hkj_l1_int k j) (hu_l1_int k j))).trans
      ((add_le_add (hkj_l1_lt k j).le (hu_bounds k j).2).trans (by linarith))
  have hS_int : ∀ x, Integrable (fun v ↦ spinnProdEval Real.sigmoid S (x, v) * bgkWeight v)
      volume := fun x ↦ by
    rw [show (fun v ↦ spinnProdEval Real.sigmoid S (x, v) * bgkWeight v) =
      fun v ↦ ∑ j : Fin r, X_fn j x * ((∏ k : Fin 3, hΦ k j (v k)) * bgkWeight v) by
        ext v; rw [spinnProdEval_eq_sum_prod, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_assoc]; congr 1
        · exact Finset.prod_congr rfl fun i _ ↦ hS_space i j (x i)
        · congr 1; exact Finset.prod_congr rfl fun k _ ↦ hS_vel k j (v k)]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (tensor3_weight_l1_bound (fun k ↦ hΦ k j)
      (fun k ↦ hΦ_cont k j) (fun k ↦ hkj_Φ1 k j)).1.const_mul (X_fn j x)
  let fac : Fin 3 → Fin r → Fin 3 → ℝ → ℝ := fun c j k ↦
    if k < c then hΦ k j else if k = c then fun t ↦ u k j t - hΦ k j t else u k j
  let term_v : Fin 3 → Fin r → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun c j v ↦ ∏ k : Fin 3, fac c j k (v k)
  have hfac_cont : ∀ c j k, Continuous (fac c j k) := fun c j k ↦ by
    dsimp [fac]; split_ifs <;> [exact hΦ_cont k j; exact (hu_cont k j).sub (hΦ_cont k j);
      exact hu_cont k j]
  have hfac_l2 : ∀ c j k, Integrable (fun t ↦ fac c j k t ^ 2) volume ∧
      Real.sqrt (∫ t, fac c j k t ^ 2) ≤ (if k = c then δ else Cu + 1) := fun c j k ↦ by
    rcases lt_trichotomy k c with hlt | rfl | hgt
    · simp only [fac, hlt, ↓reduceIte, hlt.ne]; exact ⟨hkj_Φ2 k j, hΦ_l2_le k j⟩
    · simp only [fac, lt_irrefl, ↓reduceIte]; rw [show (fun t ↦ (u k j t - hΦ k j t) ^ 2) =
        fun t ↦ (hΦ k j t - u k j t) ^ 2 by ext t; ring]
      exact ⟨hkj_l2_int k j, (hkj_l2_lt k j).le⟩
    · simp only [fac, not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
      exact ⟨hu_l2_int k j, (hu_bounds k j).1.trans (by linarith)⟩
  have hfac_l1 : ∀ c j k, Integrable (fun t ↦ (1 + t ^ 2) * |fac c j k t|) volume ∧
      ∫ t, (1 + t ^ 2) * |fac c j k t| ≤ (if k = c then δ else Cu + 1) := fun c j k ↦ by
    rcases lt_trichotomy k c with hlt | rfl | hgt
    · simp only [fac, hlt, ↓reduceIte, hlt.ne]; exact ⟨hkj_Φ1 k j, hΦ_l1_le k j⟩
    · simp only [fac, lt_irrefl, ↓reduceIte]
      rw [show (fun t ↦ (1 + t ^ 2) * |u k j t - hΦ k j t|) =
        fun t ↦ (1 + t ^ 2) * |hΦ k j t - u k j t| from funext fun t ↦ by rw [abs_sub_comm]]
      exact ⟨hkj_l1_int k j, (hkj_l1_lt k j).le⟩
    · simp only [fac, not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
      exact ⟨hu_l1_int k j, (hu_bounds k j).2.trans (by linarith)⟩
  have hprod_bound : ∀ c : Fin 3, (∏ k : Fin 3, (if k = c then δ else Cu + 1)) =
      δ * (Cu + 1) ^ 2 := fun c ↦ by fin_cases c <;> simp [Fin.prod_univ_three] <;> ring
  have hterm_l2 : ∀ c j, Integrable (fun v ↦ term_v c j v ^ 2) volume ∧
      Real.sqrt (∫ v, term_v c j v ^ 2) ≤ δ * (Cu + 1) ^ 2 := fun c j ↦ by
    obtain ⟨hi, hv⟩ := tensor3_l2_bound (fac c j) (fun k ↦ (hfac_l2 c j k).1)
    exact ⟨hi, hv.trans_le ((prod3_le_prod3_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
      (fun k ↦ (hfac_l2 c j k).2)).trans_eq (hprod_bound c))⟩
  have hterm_l1 : ∀ c j, Integrable (fun v ↦ term_v c j v * bgkWeight v) volume ∧
      ∫ v, |term_v c j v * bgkWeight v| ≤ δ * (Cu + 1) ^ 2 := fun c j ↦ by
    obtain ⟨hi, hv⟩ := tensor3_weight_l1_bound (fac c j) (hfac_cont c j) fun k ↦ (hfac_l1 c j k).1
    exact ⟨hi, hv.trans ((prod3_le_prod3_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
      (fun k ↦ (hfac_l1 c j k).2)).trans_eq (hprod_bound c))⟩
  have hterm_cont : ∀ c j, Continuous (term_v c j) := fun c j ↦
    continuous_finsetProd Finset.univ fun k _ ↦
      (hfac_cont c j k).comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
  have hdiff_decomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
      S_cut p - spinnProdEval Real.sigmoid S p) =
      fun p ↦ ∑ j : Fin r, ∑ c : Fin 3, X_fn j p.1 * term_v c j p.2 := by
    ext ⟨x, v⟩; dsimp [S_cut]; rw [spinnProdEval_eq_sum_prod, spinnProdEval_eq_sum_prod,
      Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_congr rfl (fun i _ ↦ hS_space i j (x i)),
      Finset.prod_congr rfl (fun k _ ↦ hS_vel k j (v k)), mul_assoc, ← Finset.prod_mul_distrib,
      ← mul_sub, Fin.sum_univ_three, ← mul_add, ← mul_add, prod_three_sub_eq]
    congr 1; simp [term_v, fac, u, Fin.prod_univ_three]
  have hX_sq_int : ∀ j, Integrable (fun x ↦ X_fn j x ^ 2) μ := fun j ↦
    ((hX_cont j).pow 2).continuousOn.integrableOn_compact hΩ
  have hX_sq_le : ∀ j, Real.sqrt (∫ x, X_fn j x ^ 2 ∂μ) ≤ M_X * volΩ_sqrt := fun j ↦ by
    have hle : ∫ x, X_fn j x ^ 2 ∂μ ≤ ∫ _x, M_X ^ 2 ∂μ := integral_mono_ae (hX_sq_int j)
      (integrable_const _) (by
        filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_le_MX j x hx) 2)
    rw [integral_const, smul_eq_mul, Measure.real, show μ Set.univ = volume Ω by simp [μ]] at hle
    have hs := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hMX_pos.le] at hs
    exact hs.trans_eq (mul_comm _ _)
  have hpiece_mem : ∀ j c, MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
        X_fn j p.1 * term_v c j p.2) 2 (μ.prod ν3) ∧
      eLpNorm (fun p ↦ X_fn j p.1 * term_v c j p.2) 2 (μ.prod ν3) ≤
        ENNReal.ofReal (M_X * volΩ_sqrt * (δ * (Cu + 1) ^ 2)) := fun j c ↦ by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
        X_fn j p.1 * term_v c j p.2) :=
      ((hX_cont j).comp continuous_fst).mul ((hterm_cont c j).comp continuous_snd)
    have hsq_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
        (X_fn j p.1 * term_v c j p.2) ^ 2) = fun z ↦ X_fn j z.1 ^ 2 * term_v c j z.2 ^ 2 := by
      ext p; ring
    have hmem := (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
      (hsq_eq ▸ (hX_sq_int j).mul_prod (hterm_l2 c j).1)
    refine ⟨hmem, (eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem).trans_le (ENNReal.ofReal_le_ofReal
      ?_)⟩; rw [hsq_eq, integral_prod_mul (f := fun x ↦ X_fn j x ^ 2)
        (g := fun v ↦ term_v c j v ^ 2), Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact mul_le_mul (hX_sq_le j) (hterm_l2 c j).2 (Real.sqrt_nonneg _) (by positivity)
  have htot_real_lt : 3 * (r : ℝ) * (M_X * volΩ_sqrt * (δ * (Cu + 1) ^ 2)) < η := by
    have hδ_lt : δ < η / (6 * (r : ℝ) * M_X * (volΩ_sqrt + 1) * (Cu + 1) ^ 2) :=
      (min_le_right _ _).trans_lt (div_lt_div_of_pos_left hη (by positivity) (by linarith))
    have hfac : 3 * (r : ℝ) * (M_X * volΩ_sqrt * (Cu + 1) ^ 2) ≤
        6 * (r : ℝ) * M_X * (volΩ_sqrt + 1) * (Cu + 1) ^ 2 := by
      nlinarith [show 0 ≤ (r : ℝ) * M_X * (Cu + 1) ^ 2 by positivity]
    exact (by ring : 3 * (r : ℝ) * (M_X * volΩ_sqrt * (δ * (Cu + 1) ^ 2)) = _ * δ).trans_lt
      ((mul_le_mul_of_nonneg_right hfac hδ_pos.le).trans_lt ((mul_lt_mul_of_pos_left hδ_lt
        (by positivity)).trans_eq (mul_div_cancel₀ η (by positivity))))
  have hS_l2_mem : MemLp (fun p ↦ S_cut p - spinnProdEval Real.sigmoid S p) 2
      (volume.restrict (Ω ×ˢ Set.univ)) := by
    rw [hprod_eq, hdiff_decomp]; exact memLp_finsetSum Finset.univ fun j _ ↦
      memLp_finsetSum Finset.univ fun c _ ↦ (hpiece_mem j c).1
  have hS_l2_lt : eLpNorm (fun p ↦ S_cut p - spinnProdEval Real.sigmoid S p) 2
      (volume.restrict (Ω ×ˢ Set.univ)) < ENNReal.ofReal η := by
    let F_fn : Fin r → Fin 3 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun j c p ↦ X_fn j p.1 * term_v c j p.2
    rw [hprod_eq, hdiff_decomp, show (fun p ↦ ∑ j, ∑ c, X_fn j p.1 * term_v c j p.2) =
      ∑ j, ∑ c, F_fn j c by ext p; simp only [Finset.sum_apply, F_fn]]
    have h1 := eLpNorm_sum_le (p := 2) (μ := μ.prod ν3) (s := Finset.univ)
      (f := fun j : Fin r ↦ ∑ c : Fin 3, F_fn j c) (by norm_num)
    have h2 : ∑ j : Fin r, eLpNorm (∑ c : Fin 3, F_fn j c) 2 (μ.prod ν3) ≤
        ∑ j : Fin r, ∑ c : Fin 3, eLpNorm (F_fn j c) 2 (μ.prod ν3) :=
      Finset.sum_le_sum fun j _ ↦ eLpNorm_sum_le (p := 2) (by norm_num)
    have h3 : ∑ j : Fin r, ∑ c : Fin 3, eLpNorm (F_fn j c) 2 (μ.prod ν3) ≤
        ENNReal.ofReal (3 * (r : ℝ) * (M_X * volΩ_sqrt * (δ * (Cu + 1) ^ 2))) :=
      (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun c _ ↦ (hpiece_mem j c).2).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; rw [← mul_assoc, ← ENNReal.ofReal_natCast r,
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg r), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring)
    exact (h1.trans (h2.trans h3)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr htot_real_lt)
  have hmom_eq_sum : (fun x ↦ ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
      bgkWeight v) = fun x ↦ ∑ j : Fin r, ∑ c : Fin 3, X_fn j x * ∫ v, term_v c j v *
        bgkWeight v := by
    ext x; rw [show (fun v ↦ (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) =
      fun v ↦ ∑ j : Fin r, ∑ c : Fin 3, X_fn j x * (term_v c j v * bgkWeight v) by
        ext v; rw [congrFun hdiff_decomp (x, v), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun c _ ↦
        (hterm_l1 c j).1.const_mul (X_fn j x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ (hterm_l1 c j).1.const_mul (X_fn j x)]
    exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
  have hmom_pt : ∀ x ∈ Ω, |∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
      bgkWeight v| ≤ 3 * (r : ℝ) * M_X * (δ * (Cu + 1) ^ 2) := fun x hx ↦ by
    rw [congrFun hmom_eq_sum x]
    have hsum : ∑ j : Fin r, |∑ c : Fin 3, X_fn j x * ∫ v, term_v c j v * bgkWeight v| ≤
        ∑ _j : Fin r, ∑ _c : Fin 3, M_X * (δ * (Cu + 1) ^ 2) := Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
          (abs_nonneg _)).trans (mul_le_mul (hX_le_MX j x hx) (hterm_l1 c j).2
            (integral_nonneg fun _ ↦ abs_nonneg _) hMX_pos.le))
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans_eq (by simp; ring))
  have hmom_cont : Continuous (fun x ↦
      ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) := by
    rw [hmom_eq_sum]; exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun c _ ↦
      (hX_cont j).mul continuous_const
  have hmom_mem : MemLp (fun x ↦ ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
      bgkWeight v) 2 μ := (memLp_two_iff_integrable_sq hmom_cont.aestronglyMeasurable).mpr
    ((hmom_cont.pow 2).continuousOn.integrableOn_compact hΩ)
  have hmom_lt : eLpNorm (fun x ↦ ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
      bgkWeight v) 2 μ < ENNReal.ofReal η := by
    have hb := eLpNorm_le_of_ae_bound (p := 2) (μ := μ)
      (C := 3 * (r : ℝ) * M_X * (δ * (Cu + 1) ^ 2)) hmom_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem hΩ.isClosed.measurableSet fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hmom_pt x hx)
    simp only [μ, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ← one_div] at hb
    rw [show (volume Ω) ^ (1 / 2 : ℝ) = ENNReal.ofReal volΩ_sqrt by
      conv_lhs => rw [← ENNReal.ofReal_toReal hΩ.measure_lt_top.ne]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
      dsimp [volΩ_sqrt]; rw [Real.sqrt_eq_rpow], ← ENNReal.ofReal_mul (by positivity)] at hb
    exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith))
  exact ⟨S, hS_len, hS_int, hS_l2_mem, hS_l2_lt, hmom_mem, hmom_lt⟩

private lemma eLpNorm_three_add_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ g₃ : α → ℝ} {ε : ℝ} (hε : 0 < ε) (h1 : eLpNorm g₁ 2 μ < ENNReal.ofReal (ε / 3))
    (h2 : eLpNorm g₂ 2 μ < ENNReal.ofReal (ε / 3))
    (h3 : eLpNorm g₃ 2 μ < ENNReal.ofReal (ε / 3)) :
    eLpNorm (g₁ + g₂ + g₃) 2 μ < ENNReal.ofReal ε := by
  have hη : 0 < ε / 3 := by linarith
  have h3η : ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by positivity) hη.le]
    congr 1; ring
  have ht1 := eLpNorm_add_le (p := 2) (μ := μ) (f := g₁ + g₂) (g := g₃) (by norm_num)
  have ht2 := eLpNorm_add_le (p := 2) (μ := μ) (f := g₁) (g := g₂) (by norm_num)
  refine (ht1.trans (add_le_add ht2 le_rfl)).trans_lt ?_
  rw [← h3η]; exact ENNReal.add_lt_add (ENNReal.add_lt_add h1 h2) h3

/-- **Phase-Space SPINN Universal Approximation (`0 < d`)**: for any `0 < d`, compact spatial
domain `Ω ⊆ ℝ^d`, nonnegative phase-space distribution `f ∈ L²(Ω × ℝ³)` with finite
`(1 + ‖v‖²) f(x, ·)` velocity moment in `L²(Ω)`, and any `ε > 0`, there exists a genuine
un-truncated depth-2 continuous `Real.sigmoid` separable network `S : SeparableANN (d + 3) r`
simultaneously approximating `f` within `ε` in `L²(Ω × ℝ³)` and its `(1 + ‖v‖²)` velocity moment
within `ε` in `L²(Ω)`. -/
theorem spinn_phaseSpace_universal_approx {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_nonneg : ∀ x ∈ Ω, ∀ v, 0 ≤ f (x, v))
    (hf_memLp : MemLp f 2 (volume.restrict (Ω ×ˢ Set.univ)))
    (hf_int : ∀ᵐ x ∂(volume.restrict Ω), Integrable (fun v ↦ f (x, v) * bgkWeight v) volume)
    (hM_memLp : MemLp (fun x ↦ ∫ v, f (x, v) * bgkWeight v) 2 (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d + 3) r), (∀ i, (S.body i).length = 2) ∧
      (∀ x, Integrable (fun v ↦ spinnProdEval Real.sigmoid S (x, v) * bgkWeight v) volume) ∧
      MemLp (fun p ↦ f p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (Ω ×ˢ Set.univ)) ∧
      eLpNorm (fun p ↦ f p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (Ω ×ˢ Set.univ)) <
        ENNReal.ofReal ε ∧
      Real.sqrt (∫ p in Ω ×ˢ Set.univ, (f p - spinnProdEval Real.sigmoid S p) ^ 2) < ε ∧
      eLpNorm (fun x ↦ ∫ v, (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) 2
        (volume.restrict Ω) < ENNReal.ofReal ε ∧
      Real.sqrt (∫ x in Ω, (∫ v, (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
        bgkWeight v) ^ 2) < ε := by
  have hη : 0 < ε / 3 := by linarith
  obtain ⟨R₀, hR₀, h1_mem, h1_lt, hm1_mem, hm1_lt, hf_cut_int⟩ :=
    exists_velBox_tail_cut hΩ hf_nonneg hf_memLp hf_int hM_memLp hη
  let f_cut := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
    f p * ∏ k : Fin 3, hatCutoff R₀ (p.2 k)
  obtain ⟨r, S₀, hlen₀, h2_mem, h2_lt, hm2_mem, hm2_lt, hS_cut_int⟩ :=
    spinn_compact_cut_approx hd hΩ hf_memLp hR₀ hη
  let S_cut := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
    spinnProdEval Real.sigmoid S₀ p * ∏ k : Fin 3, hatCutoff R₀ (p.2 k)
  obtain ⟨S, hlen, hS_int, h3_mem, h3_lt, hm3_mem, hm3_lt⟩ :=
    spinn_replace_velocity_bodies hΩ S₀ hlen₀ hR₀ hη
  have hfS_eq : (fun p ↦ f p - spinnProdEval Real.sigmoid S p) =
      (fun p ↦ f p - f_cut p) + (fun p ↦ f_cut p - S_cut p) +
        (fun p ↦ S_cut p - spinnProdEval Real.sigmoid S p) := by ext p; simp
  have hfS_mem := hfS_eq ▸ (h1_mem.add h2_mem).add h3_mem
  have hfS_lt := hfS_eq ▸ eLpNorm_three_add_lt hε h1_lt h2_lt h3_lt
  have hfS_sqrt : Real.sqrt (∫ p in Ω ×ˢ Set.univ,
      (f p - spinnProdEval Real.sigmoid S p) ^ 2) < ε := by
    rwa [eLpNorm_two_eq_ofReal_sqrt_integral_sq hfS_mem,
      ENNReal.ofReal_lt_ofReal_iff hε] at hfS_lt
  have hmom_ae : (fun x ↦ ∫ v, (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) =ᵐ[
      volume.restrict Ω]
      ((fun x ↦ ∫ v, (f (x, v) - f_cut (x, v)) * bgkWeight v) +
       (fun x ↦ ∫ v, (f_cut (x, v) - S_cut (x, v)) * bgkWeight v) +
       (fun x ↦ ∫ v, (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v)) := by
    filter_upwards [hf_int, hf_cut_int] with x hfx hfcutx
    let g1 := fun v ↦ (f (x, v) - f_cut (x, v)) * bgkWeight v
    let g2 := fun v ↦ (f_cut (x, v) - S_cut (x, v)) * bgkWeight v
    let g3 := fun v ↦ (S_cut (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v
    have h1i : Integrable g1 volume :=
      (hfx.sub hfcutx).congr (.of_forall fun v ↦ by dsimp [g1, f_cut]; ring)
    have h2i : Integrable g2 volume :=
      (hfcutx.sub (hS_cut_int x)).congr (.of_forall fun v ↦ by dsimp [g2, f_cut, S_cut]; ring)
    have h3i : Integrable g3 volume :=
      ((hS_cut_int x).sub (hS_int x)).congr (.of_forall fun v ↦ by dsimp [g3, S_cut]; ring)
    have h12i : Integrable (fun v ↦ g1 v + g2 v) volume := h1i.add h2i; simp only [Pi.add_apply]
    rw [show (fun v ↦ (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) =
      fun v ↦ (g1 v + g2 v) + g3 v by ext v; dsimp [g1, g2, g3, f_cut, S_cut]; ring,
      integral_add h12i h3i, integral_add h1i h2i]
  have hmom_mem := ((hm1_mem.add hm2_mem).add hm3_mem).ae_eq hmom_ae.symm
  have hmom_lt : eLpNorm (fun x ↦ ∫ v, (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
      bgkWeight v) 2 (volume.restrict Ω) < ENNReal.ofReal ε :=
    (eLpNorm_congr_ae hmom_ae).trans_lt (eLpNorm_three_add_lt hε hm1_lt hm2_lt hm3_lt)
  have hmom_sqrt : Real.sqrt (∫ x in Ω, (∫ v, (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
      bgkWeight v) ^ 2) < ε := by
    rwa [eLpNorm_two_eq_ofReal_sqrt_integral_sq hmom_mem, ENNReal.ofReal_lt_ofReal_iff hε]
      at hmom_lt
  exact ⟨r, S, hlen, hS_int, hfS_mem, hfS_lt, hfS_sqrt, hmom_lt, hmom_sqrt⟩

/-- **Phase-Space SPINN Universal Approximation (`d ∈ {1, 2, 3}`)**: specialization of
`spinn_phaseSpace_universal_approx` to physical spatial dimensions `d ∈ {1, 2, 3}`. -/
theorem thm_uat_spinn_f {d : ℕ} (hd : d ∈ ({1, 2, 3} : Set ℕ))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_nonneg : ∀ x ∈ Ω, ∀ v, 0 ≤ f (x, v))
    (hf_memLp : MemLp f 2 (volume.restrict (Ω ×ˢ Set.univ)))
    (hf_int : ∀ᵐ x ∂(volume.restrict Ω), Integrable (fun v ↦ f (x, v) * bgkWeight v) volume)
    (hM_memLp : MemLp (fun x ↦ ∫ v, f (x, v) * bgkWeight v) 2 (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d + 3) r), (∀ i, (S.body i).length = 2) ∧
      (∀ x, Integrable (fun v ↦ spinnProdEval Real.sigmoid S (x, v) * bgkWeight v) volume) ∧
      MemLp (fun p ↦ f p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (Ω ×ˢ Set.univ)) ∧
      eLpNorm (fun p ↦ f p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (Ω ×ˢ Set.univ)) <
        ENNReal.ofReal ε ∧
      Real.sqrt (∫ p in Ω ×ˢ Set.univ, (f p - spinnProdEval Real.sigmoid S p) ^ 2) < ε ∧
      eLpNorm (fun x ↦ ∫ v, (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) * bgkWeight v) 2
        (volume.restrict Ω) < ENNReal.ofReal ε ∧
      Real.sqrt (∫ x in Ω, (∫ v, (f (x, v) - spinnProdEval Real.sigmoid S (x, v)) *
        bgkWeight v) ^ 2) < ε :=
  spinn_phaseSpace_universal_approx (by rcases hd with rfl | rfl | rfl <;> norm_num) hΩ hf_nonneg
    hf_memLp hf_int hM_memLp hε
end PhaseSpaceUATTheorem

/-! ### 4. Remark 2: Phase-Space `L¹` Control on Finite-Volume Truncated Domains -/
section Remark2TruncatedL1
/-- **Phase-Space Truncated Domain `L¹ ≤ √Vol · L²`**: on a compact spatial domain `Ω ⊆ ℝ^d` and
truncated velocity box `velBox γ = [-γ, γ]³` (`0 ≤ γ`), every `g ∈ L²(Ω × [-γ, γ]³)` satisfies
`∫_{Ω × [-γ, γ]³} |g| ≤ √(Vol(Ω) · (2γ)³) · √(∫_{Ω × [-γ, γ]³} g²)`. -/
theorem phaseSpace_l1_le_sqrt_volume_mul_l2 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {γ : ℝ} (hγ : 0 ≤ γ)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω ×ˢ velBox γ))) :
    eLpNorm g 1 (volume.restrict (Ω ×ˢ velBox γ)) ≤
      (volume Ω * ENNReal.ofReal ((2 * γ) ^ 3)) ^ (1 / 2 : ℝ) *
        eLpNorm g 2 (volume.restrict (Ω ×ˢ velBox γ)) ∧
    ∫ p in Ω ×ˢ velBox γ, |g p| ≤ Real.sqrt ((volume Ω).toReal * (2 * γ) ^ 3) *
      Real.sqrt (∫ p in Ω ×ˢ velBox γ, g p ^ 2) := by
  have hvol : volume (Ω ×ˢ velBox γ) = volume Ω * ENNReal.ofReal ((2 * γ) ^ 3) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_velBox hγ]
  obtain ⟨h1, h2⟩ := l1_le_sqrt_volume_mul_l2 (hΩ.prod (isCompact_velBox γ)).measure_lt_top hg
  exact ⟨hvol ▸ h1,
    by rwa [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2⟩

/-- **Truncated-Domain Phase-Space `L¹` Universal Approximation**: for any `0 < d`, compact `Ω`,
`γ ≥ 0`, nonnegative `f ∈ L²(Ω × ℝ³)` with `(1 + ‖v‖²)` velocity moment in `L²(Ω)`, and `ε > 0`,
there exists a depth-2 `Real.sigmoid` `SeparableANN (d + 3) r` achieving `< ε` error in
`L¹(Ω × [-γ, γ]³)`. -/
theorem spinn_truncated_l1_approx {d : ℕ} (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {γ : ℝ} (hγ : 0 ≤ γ)
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_nonneg : ∀ x ∈ Ω, ∀ v, 0 ≤ f (x, v))
    (hf_memLp : MemLp f 2 (volume.restrict (Ω ×ˢ Set.univ)))
    (hf_int : ∀ᵐ x ∂(volume.restrict Ω), Integrable (fun v ↦ f (x, v) * bgkWeight v) volume)
    (hM_memLp : MemLp (fun x ↦ ∫ v, f (x, v) * bgkWeight v) 2 (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d + 3) r), (∀ i, (S.body i).length = 2) ∧
      ∫ p in Ω ×ˢ velBox γ, |f p - spinnProdEval Real.sigmoid S p| < ε := by
  let C : ℝ := Real.sqrt ((volume Ω).toReal * (2 * γ) ^ 3)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  obtain ⟨r, S, hlen, _, hfS_mem, _, hfS_sqrt, _, _⟩ := spinn_phaseSpace_universal_approx hd hΩ
    hf_nonneg hf_memLp hf_int hM_memLp (ε := ε / (C + 1)) (by positivity)
  have hsub : Ω ×ˢ velBox γ ⊆ Ω ×ˢ Set.univ := Set.prod_mono_right (Set.subset_univ _)
  have hl1 := (phaseSpace_l1_le_sqrt_volume_mul_l2 hΩ hγ
    (hfS_mem.mono_measure (Measure.restrict_mono hsub le_rfl))).2
  have hl2_le : Real.sqrt (∫ p in Ω ×ˢ velBox γ, (f p - spinnProdEval Real.sigmoid S p) ^ 2) ≤
      Real.sqrt (∫ p in Ω ×ˢ Set.univ, (f p - spinnProdEval Real.sigmoid S p) ^ 2) :=
    Real.sqrt_le_sqrt (setIntegral_mono_set hfS_mem.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hsub))
  have hprod_lt : C * Real.sqrt (∫ p in Ω ×ˢ Set.univ,
      (f p - spinnProdEval Real.sigmoid S p) ^ 2) < ε := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
    · rw [← hC0, zero_mul]; exact hε
    · refine (mul_lt_mul_of_pos_left hfS_sqrt hCpos).trans_le ?_
      have hdiv : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [show C * (ε / (C + 1)) = ε * (C / (C + 1)) by ring]
  exact ⟨r, S, hlen, hl1.trans_lt ((mul_le_mul_of_nonneg_left hl2_le hC_nn).trans_lt hprod_lt)⟩
end Remark2TruncatedL1
end Papers.arxiv_2403_06342
