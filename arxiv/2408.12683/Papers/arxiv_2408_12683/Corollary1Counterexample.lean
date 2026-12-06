module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski, "New
   Bounds on Quantum Sample Complexity of Measurement Classes", arXiv:2408.12683 (v1),
   https://arxiv.org/abs/2408.12683v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2408_12683.ShadowRiskMinimization
import Mathlib.Analysis.Convex.Extreme
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Corollary 1 Counterexample: No Universal Logarithmic Lower Bound

Genuine-carrier single-qubit counterexample showing that the universal `Ω(log |C*|)` lower bound
claimed in Corollary 1 (`main.tex:421–426`) fails for bounded Hilbert–Schmidt measurement classes,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_12683.closeQubitPOVM` and `Papers.arxiv_2408_12683.closeQubitClass`:
  `m`-element single-qubit measurement class of `1 / 32`-close POVMs on a rational Bloch circle.
- `Papers.arxiv_2408_12683.counterexample_cor1_no_universal_log_lower_bound`: for every `C > 0`
  and `c₀ : ℝ`, exhibits a nonempty single-qubit concept class `𝒞` with finite `extremeConceptClass`
  and conditional loss operators of squared Hilbert–Schmidt norm `≤ 1` whose agnostic quantum sample
  complexity at `(1 / 2, 1 / 4)` is `0 < C * log |𝒞*| - c₀`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder
open MeasureTheory ProbabilityTheory QuantumInformation

namespace Papers.arxiv_2408_12683

section Note5Counterexample

private def circleX (k : ℕ) : ℝ := (1 - (k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2)
private def circleZ (k : ℕ) : ℝ := 2 * (k : ℝ) / (1 + (k : ℝ) ^ 2)

private lemma circle_sq_add_sq (k : ℕ) : circleX k ^ 2 + circleZ k ^ 2 = 1 := by
  have hd : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by positivity
  dsimp only [circleX, circleZ]; field_simp [hd.ne']; ring

private lemma circleX_abs_le_one (k : ℕ) : |circleX k| ≤ 1 := by
  have h := circle_sq_add_sq k; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (circleZ k)]

private lemma circleZ_abs_le_one (k : ℕ) : |circleZ k| ≤ 1 := by
  have h := circle_sq_add_sq k; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (circleX k)]

private def closeEffectMat (a b s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((1 / 2 + s * (1 / 32) * b : ℝ) : ℂ), ((s * (1 / 32) * a : ℝ) : ℂ)],
    ![((s * (1 / 32) * a : ℝ) : ℂ), ((1 / 2 - s * (1 / 32) * b : ℝ) : ℂ)]]

private lemma closeEffectMat_posSemidef {a b s : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hs : |s| ≤ 1) : (closeEffectMat a b s).PosSemidef := by
  have hH : (closeEffectMat a b s).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [closeEffectMat]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ ?_⟩
  have hval : star x ⬝ᵥ closeEffectMat a b s *ᵥ x =
      (((1 / 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + s * (1 / 32) *
        (b * (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) + 2 * a * (star (x 0) * x 1).re) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, closeEffectMat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, Complex.sq_norm,
        Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, closeEffectMat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.mul_re]
      ring
  rw [hval, Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  simp only [Complex.ofReal_re]
  have hab1 : |b * (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2)| ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
    rw [one_mul, abs_le]; constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  have hre01 : |2 * a * (star (x 0) * x 1).re| ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    calc |2 * a * (star (x 0) * x 1).re|
        = 2 * |a| * |(star (x 0) * x 1).re| := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * 1 * ‖star (x 0) * x 1‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) (Complex.abs_re_le_norm _)
            (abs_nonneg _) (by norm_num)
      _ = 2 * ‖x 0‖ * ‖x 1‖ := by rw [mul_one, norm_mul, norm_star]; ring
      _ ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := two_mul_le_add_sq _ _
  have hpert : |s * (1 / 32) * (b * (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) + 2 * a * (star (x 0) * x 1).re)| ≤
      (1 / 16) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    nlinarith [abs_add_le (b * (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2)) (2 * a * (star (x 0) * x 1).re),
      abs_nonneg s, abs_nonneg (b * (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) + 2 * a * (star (x 0) * x 1).re)]
  linarith [(abs_le.mp hpert).1, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

/-- Single-qubit POVM parameterized by the `k`-th rational point on a Bloch circle of radius
`1 / 32` centered at `(I / 2, I / 2)`. -/
def closeQubitPOVM (m : ℕ) (k : Fin m) : QuantumObservable (Fin 2) Bool :=
  QuantumObservable.mk
    (fun b ↦ CStarMatrix.ofMatrix (closeEffectMat (circleX k) (circleZ k) (if b then -1 else 1)))
    (fun b ↦ by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      exact closeEffectMat_posSemidef (circleX_abs_le_one k) (circleZ_abs_le_one k)
        (by split_ifs <;> norm_num))
    (by
      rw [Fintype.sum_bool]
      change CStarMatrix.ofMatrixₗ (R := ℂ) _ + CStarMatrix.ofMatrixₗ (R := ℂ) _ =
        CStarMatrix.ofMatrix 1
      rw [← map_add]; refine congrArg CStarMatrix.ofMatrix ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [closeEffectMat]
      · ring
      · ring)

private lemma closeQubitPOVM_apply (m : ℕ) (k : Fin m) (b : Bool) :
    closeQubitPOVM m k b =
      CStarMatrix.ofMatrix (closeEffectMat (circleX k) (circleZ k) (if b then -1 else 1)) := by
  rfl

/-- `m`-element single-qubit concept class of `1 / 32`-close measurements on the Bloch circle. -/
def closeQubitClass (m : ℕ) : Set (QuantumObservable (Fin 2) Bool) := Set.range (closeQubitPOVM m)

/-- Unfolding of `closeQubitClass`. -/
theorem closeQubitClass_def (m : ℕ) :
    closeQubitClass m = Set.range (closeQubitPOVM m) := by rfl

private lemma closeQubitClass_properties {m : ℕ} (hm : 1 ≤ m) :
    (closeQubitClass m).Nonempty ∧ (extremeConceptClass (closeQubitClass m)).Finite ∧
    (extremeConceptClass (closeQubitClass m)).ncard = m ∧
    (∀ M ∈ closeQubitClass m, ∀ y : Bool,
      (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y) *
        CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y)).trace.re ≤ (1 : ℝ)) ∧
    quantumSampleComplexity (closeQubitClass m) zeroOneLoss (1 / 2) (1 / 4) = 0 := by
  have hfin : (closeQubitClass m).Finite := Set.finite_range _
  have hne : (closeQubitClass m).Nonempty := ⟨closeQubitPOVM m ⟨0, hm⟩, ⟨⟨0, hm⟩, rfl⟩⟩
  have hext : extremeConceptClass (closeQubitClass m) = closeQubitClass m := by
    refine subset_antisymm (extremeConceptClass_subset_of_finite hfin) ?_
    rintro _ ⟨k, rfl⟩
    rw [mem_extremeConceptClass_iff, ((hfin.image effectVec).isClosed_convexHull ℝ).closure_eq]
    let S_disk : Set (Bool → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      {F | F true = 1 - F false ∧ (F false 0 0).im = 0 ∧ (F false 0 1).im = 0 ∧
        (F false 1 0).im = 0 ∧ (F false 1 1).im = 0 ∧ (F false 1 0).re = (F false 0 1).re ∧
        (F false 1 1).re = 1 - (F false 0 0).re ∧
        ((F false 0 1).re) ^ 2 + ((F false 0 0).re - 1 / 2) ^ 2 ≤ (1 / 32 : ℝ) ^ 2}
    have hS_conv : Convex ℝ S_disk := fun F hF G hG a b ha hb hab ↦ by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · calc ((a • F + b • G) true)
            = a • (1 - F false) + b • (1 - G false) := by simp [hF.1, hG.1]
          _ = (a + b) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) - (a • F false + b • G false) := by
              simp only [smul_sub, add_smul]; abel
          _ = 1 - (a • F + b • G) false := by rw [hab, one_smul]; rfl
      · simp [Complex.real_smul, hF.2.1, hG.2.1]
      · simp [Complex.real_smul, hF.2.2.1, hG.2.2.1]
      · simp [Complex.real_smul, hF.2.2.2.1, hG.2.2.2.1]
      · simp [Complex.real_smul, hF.2.2.2.2.1, hG.2.2.2.2.1]
      · simp [Complex.real_smul, hF.2.2.2.2.2.1, hG.2.2.2.2.2.1]
      · simp [Complex.real_smul, hF.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.1]; linarith
      · have hsq : ∀ u₁ v₁ u₂ v₂ : ℝ, u₁ ^ 2 + v₁ ^ 2 ≤ (1 / 32) ^ 2 →
            u₂ ^ 2 + v₂ ^ 2 ≤ (1 / 32) ^ 2 →
            (a * u₁ + b * u₂) ^ 2 + (a * v₁ + b * v₂) ^ 2 ≤ (1 / 32) ^ 2 :=
            fun u₁ v₁ u₂ v₂ h1 h2 ↦ by
          have hid : (a * u₁ + b * u₂) ^ 2 + (a * v₁ + b * v₂) ^ 2 =
              a * (u₁ ^ 2 + v₁ ^ 2) + b * (u₂ ^ 2 + v₂ ^ 2) -
                a * b * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by
            linear_combination (a * u₁ ^ 2 + b * u₂ ^ 2 + a * v₁ ^ 2 + b * v₂ ^ 2) * hab
          have hcross : 0 ≤ a * b * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) :=
            mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
          nlinarith
        have h1' := hF.2.2.2.2.2.2.2
        have h2' := hG.2.2.2.2.2.2.2
        have hgoal := hsq (F false 0 1).re ((F false 0 0).re - 1 / 2)
          (G false 0 1).re ((G false 0 0).re - 1 / 2) h1' h2'
        have heq1 : ((a • F + b • G) false 0 1).re =
            a * (F false 0 1).re + b * (G false 0 1).re := by simp [Complex.real_smul]
        have heq2 : ((a • F + b • G) false 0 0).re - 1 / 2 =
            a * ((F false 0 0).re - 1 / 2) + b * ((G false 0 0).re - 1 / 2) := by
          simp only [Pi.add_apply, Pi.smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
            Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          linarith
        rw [heq1, heq2]; exact hgoal
    have hsub : convexHull ℝ (effectVec '' closeQubitClass m) ⊆ S_disk := by
      refine convexHull_min ?_ hS_conv; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact CStarMatrix.ext fun i j' ↦ by
          rw [effectVec_apply, effectVec_apply, closeQubitPOVM_apply, closeQubitPOVM_apply]
          fin_cases i <;> fin_cases j' <;> simp [CStarMatrix.sub_apply, closeEffectMat]
          · ring
          · ring
      · simp [effectVec_apply, closeQubitPOVM_apply, closeEffectMat]
      · simp [effectVec_apply, closeQubitPOVM_apply, closeEffectMat]
      · simp [effectVec_apply, closeQubitPOVM_apply, closeEffectMat]
      · simp [effectVec_apply, closeQubitPOVM_apply, closeEffectMat]
      · simp [effectVec_apply, closeQubitPOVM_apply, closeEffectMat]
      · simp [effectVec_apply, closeQubitPOVM_apply, closeEffectMat]; ring
      · suffices h01 : ((1 / 32 : ℝ) * circleX j) ^ 2 + ((1 / 32 : ℝ) * circleZ j) ^ 2 ≤
            (1 / 32 : ℝ) ^ 2 by
          simpa [effectVec_apply, closeQubitPOVM_apply, closeEffectMat] using h01
        rw [show ((1 / 32 : ℝ) * circleX j) ^ 2 + ((1 / 32 : ℝ) * circleZ j) ^ 2 =
            (1 / 32 : ℝ) ^ 2 * (circleX j ^ 2 + circleZ j ^ 2) by ring, circle_sq_add_sq, mul_one]
    refine ⟨subset_convexHull ℝ _ ⟨_, ⟨k, rfl⟩, rfl⟩,
      fun F₁ hF₁ F₂ hF₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have h1 := hsub hF₁; have h2 := hsub hF₂
    set u₁ := (F₁ false 0 1).re; set v₁ := (F₁ false 0 0).re - 1 / 2
    set u₂ := (F₂ false 0 1).re; set v₂ := (F₂ false 0 0).re - 1 / 2
    have h1_sq : u₁ ^ 2 + v₁ ^ 2 ≤ (1 / 32) ^ 2 := h1.2.2.2.2.2.2.2
    have h2_sq : u₂ ^ 2 + v₂ ^ 2 ≤ (1 / 32) ^ 2 := h2.2.2.2.2.2.2.2
    have hu_eq : a * u₁ + b * u₂ = (1 / 32) * circleX k := by
      have h01 := congr_arg
        (fun G : Bool → CStarMatrix (Fin 2) (Fin 2) ℂ ↦ (G false 0 1).re) hcomb
      simpa [u₁, u₂, Complex.real_smul, effectVec_apply, closeQubitPOVM_apply, closeEffectMat]
        using h01
    have hv_eq : a * v₁ + b * v₂ = (1 / 32) * circleZ k := by
      have h00 := congr_arg
        (fun G : Bool → CStarMatrix (Fin 2) (Fin 2) ℂ ↦ (G false 0 0).re) hcomb
      simp only [Pi.add_apply, Pi.smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, effectVec_apply, closeQubitPOVM_apply,
        CStarMatrix.ofMatrix_apply, closeEffectMat, Bool.false_eq_true, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val_zero] at h00
      dsimp only [v₁, v₂]; linarith
    have hid1 : (u₁ - (1 / 32) * circleX k) ^ 2 + (v₁ - (1 / 32) * circleZ k) ^ 2 =
        (u₁ ^ 2 + v₁ ^ 2 - (1 / 32) ^ 2) +
          2 * (1 / 32) * (1 / 32 - (circleX k * u₁ + circleZ k * v₁)) := by
      linear_combination (1 / 32) ^ 2 * (circle_sq_add_sq k)
    have hid2 : (u₂ - (1 / 32) * circleX k) ^ 2 + (v₂ - (1 / 32) * circleZ k) ^ 2 =
        (u₂ ^ 2 + v₂ ^ 2 - (1 / 32) ^ 2) +
          2 * (1 / 32) * (1 / 32 - (circleX k * u₂ + circleZ k * v₂)) := by
      linear_combination (1 / 32) ^ 2 * (circle_sq_add_sq k)
    have hd1 : 0 ≤ 1 / 32 - (circleX k * u₁ + circleZ k * v₁) := by
      nlinarith only [hid1, h1_sq, sq_nonneg (u₁ - (1 / 32) * circleX k),
        sq_nonneg (v₁ - (1 / 32) * circleZ k)]
    have hd2 : 0 ≤ 1 / 32 - (circleX k * u₂ + circleZ k * v₂) := by
      nlinarith only [hid2, h2_sq, sq_nonneg (u₂ - (1 / 32) * circleX k),
        sq_nonneg (v₂ - (1 / 32) * circleZ k)]
    have hzero : a * (1 / 32 - (circleX k * u₁ + circleZ k * v₁)) +
        b * (1 / 32 - (circleX k * u₂ + circleZ k * v₂)) = 0 := by
      linear_combination (1 / 32) * hab - circleX k * hu_eq - circleZ k * hv_eq -
        (1 / 32) * circle_sq_add_sq k
    have h01 : 1 / 32 - (circleX k * u₁ + circleZ k * v₁) = 0 := by
      nlinarith only [ha, hb, hd1, hd2, hzero]
    have h02 : 1 / 32 - (circleX k * u₂ + circleZ k * v₂) = 0 := by
      nlinarith only [ha, hb, hd1, hd2, hzero]
    have hu1 : u₁ = (1 / 32) * circleX k ∧ v₁ = (1 / 32) * circleZ k := by
      have hsq : (u₁ - (1 / 32) * circleX k) ^ 2 + (v₁ - (1 / 32) * circleZ k) ^ 2 ≤ 0 := by
        linarith only [hid1, h1_sq, h01]
      exact ⟨by nlinarith only [hsq, sq_nonneg (v₁ - (1 / 32) * circleZ k)],
        by nlinarith only [hsq, sq_nonneg (u₁ - (1 / 32) * circleX k)]⟩
    have hu2 : u₂ = (1 / 32) * circleX k ∧ v₂ = (1 / 32) * circleZ k := by
      have hsq : (u₂ - (1 / 32) * circleX k) ^ 2 + (v₂ - (1 / 32) * circleZ k) ^ 2 ≤ 0 := by
        linarith only [hid2, h2_sq, h02]
      exact ⟨by nlinarith only [hsq, sq_nonneg (v₂ - (1 / 32) * circleZ k)],
        by nlinarith only [hsq, sq_nonneg (u₂ - (1 / 32) * circleX k)]⟩
    have heqF : ∀ F ∈ S_disk, (F false 0 1).re = (1 / 32) * circleX k →
        (F false 0 0).re - 1 / 2 = (1 / 32) * circleZ k → F = effectVec (closeQubitPOVM m k) := by
      intro F hF hFu hFv
      have heq_false : F false = effectVec (closeQubitPOVM m k) false := by
        refine CStarMatrix.ext fun i j' ↦ ?_
        rw [effectVec_apply, closeQubitPOVM_apply]
        fin_cases i <;> fin_cases j' <;>
          refine Complex.ext ?_ (by simp [CStarMatrix.ofMatrix_apply, closeEffectMat,
            hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1])
        all_goals
          rw [CStarMatrix.ofMatrix_apply]
          dsimp [closeEffectMat]
        · linarith
        · linarith
        · linarith [hF.2.2.2.2.2.1]
        · linarith [hF.2.2.2.2.2.2.1]
      funext b'; cases b'
      · exact heq_false
      · rw [hF.1, heq_false]
        exact ((hsub (subset_convexHull ℝ _ ⟨_, ⟨k, rfl⟩, rfl⟩)).1).symm
    exact heqF F₁ h1 hu1.1 hu1.2
  have hinj : Function.Injective (closeQubitPOVM m) := by
    intro j₁ j₂ heq
    have h01 := congr_arg
      (fun M : QuantumObservable (Fin 2) Bool ↦ (M false 0 1).re) heq
    have h00 := congr_arg
      (fun M : QuantumObservable (Fin 2) Bool ↦ (M false 0 0).re) heq
    simp only [closeQubitPOVM_apply, CStarMatrix.ofMatrix_apply, closeEffectMat,
      Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_re] at h01 h00
    have hdiff : ((j₁ : ℝ) - j₂) ^ 2 / ((1 + (j₁ : ℝ) ^ 2) * (1 + (j₂ : ℝ) ^ 2)) = 0 := by
      have hx : circleX j₁ = circleX j₂ := by linarith
      have hz : circleZ j₁ = circleZ j₂ := by linarith
      have h1 : (0 : ℝ) < 1 + (j₁ : ℝ) ^ 2 := by positivity
      have h2 : (0 : ℝ) < 1 + (j₂ : ℝ) ^ 2 := by positivity
      have hd : circleX j₁ * circleX j₂ + circleZ j₁ * circleZ j₂ = 1 := by
        rw [← hx, ← hz]; simpa [sq] using circle_sq_add_sq j₁
      dsimp only [circleX, circleZ] at hd; field_simp [h1.ne', h2.ne'] at hd ⊢; linarith
    have hden : (0 : ℝ) < (1 + (j₁ : ℝ) ^ 2) * (1 + (j₂ : ℝ) ^ 2) := by positivity
    have hsq0 : ((j₁ : ℝ) - j₂) ^ 2 = 0 := (div_eq_zero_iff.mp hdiff).resolve_right hden.ne'
    exact Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))
  have hcard : (extremeConceptClass (closeQubitClass m)).ncard = m := by
    rw [hext, closeQubitClass, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hhs : ∀ M ∈ closeQubitClass m, ∀ y : Bool,
      (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y) *
        CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y)).trace.re ≤ (1 : ℝ) := by
    rintro _ ⟨k, rfl⟩ y
    have hcond : CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m k) y) =
        closeEffectMat (circleX k) (circleZ k) (if y then 1 else -1) := by
      rw [ofMatrix_symm_condLossOp, Fintype.sum_bool]
      cases y <;> simp [closeQubitPOVM_apply]
    rw [hcond, Matrix.trace, Fin.sum_univ_two]
    cases y <;>
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, closeEffectMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ite_true, ite_false,
        Bool.false_eq_true] <;>
      nlinarith [circle_sq_add_sq k]
  refine ⟨hne, by rw [hext]; exact hfin, hcard, hhs, Nat.eq_zero_of_le_zero ?_⟩
  let A₀ : QuantumLearner (Fin 2) Bool :=
    { numOutcomes := fun _ ↦ 1
      meas := fun _ _ ↦ QuantumObservable.mk (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp)
      select := fun _ _ _ ↦ closeQubitPOVM m ⟨0, hm⟩ }
  refine quantumSampleComplexity_le_of_agnoQPACLearnsAt (A := A₀)
    (agnoQPACLearnsAt_iff.mpr fun n _ D hD ↦ ?_)
  have hclose : ∀ j : Fin m,
      genLoss D zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) ≤
        genLoss D zeroOneLoss (closeQubitPOVM m j) + 1 / 4 := fun j ↦ by
    have hpt : ∀ᵐ s ∂D, sampleLoss zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s ≤
        sampleLoss zeroOneLoss (closeQubitPOVM m j) s + 1 / 4 := by
      filter_upwards [hD.ae_isDensityMatrix] with s hs
      have hsub : sampleLoss zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s -
          sampleLoss zeroOneLoss (closeQubitPOVM m j) s =
          ((s.1 * (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s.2)
            - CStarMatrix.ofMatrix.symm
              (condLossOp zeroOneLoss (closeQubitPOVM m j) s.2))).trace).re := by
        rw [sampleLoss_eq_re_trace_condLossOp, sampleLoss_eq_re_trace_condLossOp,
          Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
        rfl
      have hbound : ∀ a b : Fin 2, ‖s.1 a b‖ ≤ 1 := fun a b ↦ by
        refine hs.posSemidef.norm_le_of_norm_apply_self_le (fun c ↦ ?_) a b
        have hnorm : ‖s.1 c c‖ = (s.1 c c).re := by
          simpa using (congrArg Complex.re
            (Complex.eq_coe_norm_of_nonneg hs.posSemidef.diag_nonneg)).symm
        have hsum : ∑ c' : Fin 2, (s.1 c' c').re = 1 := by
          simpa [Matrix.trace, Matrix.diag_apply] using congrArg Complex.re hs.trace
        rw [hnorm, ← hsum]
        exact Finset.single_le_sum (f := fun c' : Fin 2 ↦ (s.1 c' c').re)
          (fun c' _ ↦ (Complex.nonneg_iff.mp hs.posSemidef.diag_nonneg).1) (Finset.mem_univ c)
      have hΔ : ∀ a b : Fin 2,
          ‖(CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s.2) -
            CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m j) s.2)) a b‖ ≤
            1 / 16 := fun a b ↦ by
        have hc0 :
            CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s.2) =
              closeEffectMat (circleX 0) (circleZ 0) (if s.2 then 1 else -1) := by
          rw [ofMatrix_symm_condLossOp, Fintype.sum_bool]
          cases s.2 <;> simp [closeQubitPOVM_apply]
        have hcj :
            CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m j) s.2) =
              closeEffectMat (circleX j) (circleZ j) (if s.2 then 1 else -1) := by
          rw [ofMatrix_symm_condLossOp, Fintype.sum_bool]
          cases s.2 <;> simp [closeQubitPOVM_apply]
        cases hy : s.2
        · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hc0 hcj
          rw [hc0, hcj, Matrix.sub_apply]
          fin_cases a <;> fin_cases b <;> dsimp [closeEffectMat]
          all_goals
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
            constructor <;>
              linarith [abs_le.mp (circleX_abs_le_one 0), abs_le.mp (circleX_abs_le_one j),
                abs_le.mp (circleZ_abs_le_one 0), abs_le.mp (circleZ_abs_le_one j)]
        · simp only [hy, ↓reduceIte] at hc0 hcj
          rw [hc0, hcj, Matrix.sub_apply]
          fin_cases a <;> fin_cases b <;> dsimp [closeEffectMat]
          all_goals
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
            constructor <;>
              linarith [abs_le.mp (circleX_abs_le_one 0), abs_le.mp (circleX_abs_le_one j),
                abs_le.mp (circleZ_abs_le_one 0), abs_le.mp (circleZ_abs_le_one j)]
      have htr : |(s.1 * (CStarMatrix.ofMatrix.symm
            (condLossOp zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s.2) -
            CStarMatrix.ofMatrix.symm
              (condLossOp zeroOneLoss (closeQubitPOVM m j) s.2))).trace.re| ≤ 1 / 4 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        have hrow : ∀ a : Fin 2, ‖∑ b : Fin 2, s.1 a b *
            (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s.2) -
              CStarMatrix.ofMatrix.symm
                (condLossOp zeroOneLoss (closeQubitPOVM m j) s.2)) b a‖ ≤ 1 / 8 := fun a ↦
          (norm_sum_le _ _).trans (by
            have hterm : ∀ b : Fin 2, ‖s.1 a b *
                (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) s.2) -
                  CStarMatrix.ofMatrix.symm
                    (condLossOp zeroOneLoss (closeQubitPOVM m j) s.2)) b a‖ ≤ 1 / 16 := fun b ↦ by
              rw [norm_mul]
              exact (mul_le_mul (hbound a b) (hΔ b a) (norm_nonneg _) zero_le_one).trans_eq
                (one_mul _)
            rw [Fin.sum_univ_two]; linarith [hterm 0, hterm 1])
        rw [Fin.sum_univ_two]; linarith [hrow 0, hrow 1]
      linarith [(abs_le.mp htr).2]
    have := hD.isProbabilityMeasure
    have hint1 := integrable_sampleLoss hD zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩)
    have hint2 := Integrable.add (integrable_sampleLoss hD zeroOneLoss (closeQubitPOVM m j))
      (integrable_const (1 / 4 : ℝ))
    have hle := integral_mono_ae hint1 hint2 hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (integrable_sampleLoss hD zeroOneLoss (closeQubitPOVM m j))
      (integrable_const (1 / 4 : ℝ)), integral_const] at hle
    simpa [genLoss_apply] using hle
  have hgen_lt : genLoss D zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) <
      optLoss D zeroOneLoss (closeQubitClass m) + 1 / 2 := by
    have hle_opt : genLoss D zeroOneLoss (closeQubitPOVM m ⟨0, hm⟩) - 1 / 4 ≤
        optLoss D zeroOneLoss (closeQubitClass m) := by
      rw [le_optLoss_iff hD zeroOneLoss hne]; rintro _ ⟨j, rfl⟩; linarith [hclose j]
    linarith
  have := hD.isProbabilityMeasure
  have hsucc : learnerSuccessProb A₀ D zeroOneLoss (closeQubitClass m) (1 / 2) n = 1 := by
    rw [learnerSuccessProb_apply]
    have hae : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ D), ∀ i : Fin n, (s i).1.IsDensityMatrix :=
      ae_all_iff.mpr fun i ↦
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ D) i).ae hD.ae_isDensityMatrix
    have hconst : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ D),
        (∑ ω : Fin (A₀.numOutcomes n),
          {ω' : Fin (A₀.numOutcomes n) |
            genLoss D zeroOneLoss (A₀.select n (fun i ↦ (s i).2) ω') <
              optLoss D zeroOneLoss (closeQubitClass m) + 1 / 2}.indicator
            (fun ω' ↦
              bornProb (A₀.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω) =
          (1 : ℝ) := by
      filter_upwards [hae] with s hs
      have hns := isDensityMatrix_nSampleState hs
      have hsum := sum_bornProb_eq_one (A₀.meas n (fun i ↦ (s i).2)) hns
      dsimp only [A₀]
      rw [Fin.sum_univ_one, Set.indicator_of_mem hgen_lt]
      simpa [A₀] using hsum
    rw [integral_congr_ae hconst, integral_const]; simp
  rw [hsucc]; norm_num

/-- Counterexample to Corollary 1's universal `Ω(log |C*|)` lower bound (`main.tex:421–426`):
for every constant `C > 0` and offset `c₀ : ℝ`, there exists a nonempty single-qubit concept
class `𝒞` with finite `extremeConceptClass 𝒞` and conditional loss operators of Hilbert–Schmidt
norm squared `≤ 1` whose agnostic quantum sample complexity at `(ε, δ) = (1 / 2, 1 / 4)` is `0`,
strictly below `C * log |𝒞*| - c₀`. -/
theorem counterexample_cor1_no_universal_log_lower_bound {C c₀ : ℝ} (hC : 0 < C) :
    ∃ 𝒞 : Set (QuantumObservable (Fin 2) Bool),
      𝒞.Nonempty ∧ (extremeConceptClass 𝒞).Finite ∧
      (∀ M ∈ 𝒞, ∀ y : Bool,
        (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y) *
          CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y)).trace.re ≤ (1 : ℝ)) ∧
      (quantumSampleComplexity 𝒞 zeroOneLoss (1 / 2) (1 / 4) : ℝ) <
        C * Real.log ((extremeConceptClass 𝒞).ncard : ℝ) - c₀ := by
  obtain ⟨m, hm_ge⟩ := exists_nat_gt (Real.exp (max 0 c₀ / C))
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < Real.exp (max 0 c₀ / C) := Real.exp_pos _
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this.trans hm_ge)
  rcases closeQubitClass_properties hm1 with ⟨hne, hfin, hcard, hhs, hq0⟩
  refine ⟨closeQubitClass m, hne, hfin, hhs, ?_⟩
  rw [hq0, hcard, Nat.cast_zero]
  have hexp_pos : 0 < Real.exp (max 0 c₀ / C) := Real.exp_pos _
  have hlog : max 0 c₀ / C < Real.log (m : ℝ) := by
    rw [← Real.log_exp (max 0 c₀ / C)]; exact Real.log_lt_log hexp_pos hm_ge
  have hmul : max 0 c₀ < C * Real.log (m : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hC).mp hlog
  linarith [le_max_right (0 : ℝ) c₀]

end Note5Counterexample

end Papers.arxiv_2408_12683
end
