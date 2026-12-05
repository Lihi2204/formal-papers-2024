module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté
   Matolcsi, Gábor Somlai, "Functional tilings and the Coven-Meyerowitz tiling conditions",
   arXiv:2411.03854, https://arxiv.org/abs/2411.03854. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03854.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1.2–1.3: Autocorrelation Functions, Unit Averaging, and Cyclotomic Preservation

This module formalizes the properties of unaveraged, unit-dilated, and unit-averaged set
autocorrelations from Section 1.2–1.3 of Kiss, Londner, Matolcsi, and Somlai (*Functional
Tilings and the Coven-Meyerowitz Tiling Conditions*, `arXiv:2411.03854`, *Discrete Analysis*
2025:18, DOI: `10.19086/da.144131`):

1. **Unaveraged autocorrelations**: positivity, value at `0`, total weight, DFT conjugation under
   negation, nonnegative real DFT of `setAutoCorrUnavg`, preservation of cyclotomic divisors, and
   construction of pd-tilings and `(T1)` functional pd-tilings from cyclic tilings.
2. **Unit-averaged autocorrelations & step-class DFT**: representation over `gcdStratum M 1`,
   step-function invariance, nonnegativity, value at `0`, total weight, and Möbius DFT formula.
3. **Integer-valuedness & $\delta_M$ lower bounds**: integer-valued DFT of the unnormalized
   unit-averaged integer convolution sum via `ZMod.dft_gcdStratum_eq_ramanujanSum`, and the
   $(|A|\,\varphi(M))^{-1} \ge \delta_M$ bounds in physical and frequency space.
4. **Cyclotomic preservation under averaging**: invariance of cyclotomic divisibility under unit
   dilation and averaging, yielding `(T1)` functional pd-tilings `(setAutoCorrAvg M A, ...)`
   from cyclic tilings.

## Main declarations

* `Papers.arxiv_2411_03854.setAutoCorrUnavg_nonneg`, `setAutoCorrUnavg_zero`,
  `sum_setAutoCorrUnavg`, `totalWeight_setAutoCorrUnavg`, `dft_setRealWeight_neg`,
  `dft_setAutoCorrUnavg`, `dft_setAutoCorrUnavg_isNonnegReal`,
  `cyclotomic_real_dvd_realMaskPoly_setAutoCorrUnavg_iff`,
  `isPdTilingComplement_setAutoCorrUnavg_of_isTiling`,
  `isFunctionalPdTiling_setAutoCorrUnavg_of_isTiling`.
* `Papers.arxiv_2411_03854.setAutoCorrAvg_eq_avg_dilate`, `isStepFun_setAutoCorrAvg`,
  `setAutoCorrAvg_zero`, `setAutoCorrAvg_nonneg`, `sum_setAutoCorrAvg`,
  `dft_gcdStratum_stepClass_formula`.
* `Papers.arxiv_2411_03854.setAutoCorrAvg_ge_deltaLowerBound`, `dft_setAutoCorrAvg`,
  `dft_setAutoCorrAvg_isNonnegReal`, `dft_sum_unit_autoCorr_isInt`,
  `dft_setAutoCorrAvg_ge_deltaLowerBound`.
* `Papers.arxiv_2411_03854.cyclotomic_dvd_setAutoCorrDilate_iff`,
  `cyclotomic_real_dvd_realMaskPoly_setAutoCorrAvg_iff`,
  `isFunctionalPdTiling_setAutoCorrAvg_of_isTiling`.

## Source correspondence

* `Final_version.tex` (`arXiv:2411.03854`):
  - Section 1.2, L321 & Section 1.3, L366: `setAutoCorrUnavg_*`, `dft_setRealWeight_neg`,
    `cyclotomic_real_dvd_realMaskPoly_setAutoCorrUnavg_iff`,
    `isPdTilingComplement_setAutoCorrUnavg_of_isTiling`,
    `isFunctionalPdTiling_setAutoCorrUnavg_of_isTiling`.
  - `\eqref{avg}` (L374–383) & `\label{fl}` (L385–390): `setAutoCorrAvg_eq_avg_dilate`,
    `isStepFun_setAutoCorrAvg`, `setAutoCorrAvg_zero`, `setAutoCorrAvg_nonneg`,
    `sum_setAutoCorrAvg`, `dft_gcdStratum_stepClass_formula`.
  - `\eqref{eps}`, `\eqref{trace}`, `\eqref{trh}` (L394–410):
    `setAutoCorrAvg_ge_deltaLowerBound`, `dft_setAutoCorrAvg`, `dft_setAutoCorrAvg_isNonnegReal`,
    `dft_sum_unit_autoCorr_isInt`, `dft_setAutoCorrAvg_ge_deltaLowerBound`.
  - L418–420: `cyclotomic_dvd_setAutoCorrDilate_iff`,
    `cyclotomic_real_dvd_realMaskPoly_setAutoCorrAvg_iff`,
    `isFunctionalPdTiling_setAutoCorrAvg_of_isTiling`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped BigOperators Pointwise ArithmeticFunction.Moebius

namespace Papers.arxiv_2411_03854

section PrivateHelpers

private lemma setRealWeight_nonneg {M : ℕ} (A : Finset (ZMod M)) (z : ZMod M) :
    0 ≤ ZMod.setRealWeight A z := by
  rw [ZMod.setRealWeight_apply]; split_ifs <;> positivity

private lemma unit_of_mem_gcdStratum_one {M : ℕ} [NeZero M] {r : ZMod M}
    (hr : r ∈ ZMod.gcdStratum M 1) : ∃ u : (ZMod M)ˣ, (u : ZMod M) = r := by
  rw [ZMod.mem_gcdStratum_iff] at hr
  have hu : IsUnit r := by rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]; exact hr
  obtain ⟨u, rfl⟩ := hu
  exact ⟨u, rfl⟩

private lemma unit_mem_gcdStratum_one {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) :
    (u : ZMod M) ∈ ZMod.gcdStratum M 1 := by
  rw [ZMod.mem_gcdStratum_iff]
  exact ((ZMod.isUnit_iff_coprime (u : ZMod M).val M).mp
    (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)).gcd_eq_one

private lemma sum_units_eq_sum_gcdStratum_one {M : ℕ} [NeZero M] {α : Type*} [AddCommMonoid α]
    (g : ZMod M → α) :
    (∑ u : (ZMod M)ˣ, g (u : ZMod M)) = ∑ r ∈ ZMod.gcdStratum M 1, g r :=
  Finset.sum_bij (fun (u : (ZMod M)ˣ) _ ↦ (u : ZMod M))
    (fun u _ ↦ unit_mem_gcdStratum_one u) (fun _ _ _ _ h ↦ Units.ext h)
    (fun _ hr ↦ by
      obtain ⟨u, rfl⟩ := unit_of_mem_gcdStratum_one hr
      exact ⟨u, Finset.mem_univ u, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_gcdStratum_one {M : ℕ} [NeZero M] :
    (ZMod.gcdStratum M 1).card = M.totient := by
  have h := sum_units_eq_sum_gcdStratum_one (M := M) (fun _ ↦ (1 : ℕ))
  simpa [ZMod.card_units_eq_totient] using h.symm

private lemma dft_smul {M : ℕ} [NeZero M] (c : ℂ) (f : ZMod M → ℂ) (ξ : ZMod M) :
    ZMod.dft (fun z ↦ c * f z) ξ = c * ZMod.dft f ξ := by
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul]; ring

private lemma mem_neg_finset_iff {α : Type*} [InvolutiveNeg α] [DecidableEq α]
    (s : Finset α) (x : α) : x ∈ -s ↔ -x ∈ s := by
  rw [Finset.mem_neg]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩

private lemma dft_setRealWeight_neg_eq {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (ξ : ZMod M) :
    ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight (-A)) ξ =
      star (ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, star_sum]
  have hneg_sum :
      (∑ j : ZMod M,
          ZMod.stdAddChar (-(j * ξ)) • (Complex.ofReal ∘ ZMod.setRealWeight (-A)) j) =
        ∑ j : ZMod M, ZMod.stdAddChar (j * ξ) • (Complex.ofReal ∘ ZMod.setRealWeight A) j := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun j ↦ ?_
    simp only [Equiv.neg_apply, Function.comp_apply, neg_mul, ZMod.setRealWeight_apply,
      mem_neg_finset_iff]
  rw [hneg_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, star_mul']
  have hstar : star (ZMod.stdAddChar (-(j * ξ))) = ZMod.stdAddChar (j * ξ) := by
    rw [Complex.star_def, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      ← ZMod.stdAddChar_apply, ← AddChar.map_neg_eq_inv, neg_neg]
  have hreal : star ((ZMod.setRealWeight A j : ℝ) : ℂ) = ((ZMod.setRealWeight A j : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hstar, hreal, mul_comm]

private lemma dft_setAutoCorrUnavg_eq {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (ξ : ZMod M) :
    ZMod.dft (Complex.ofReal ∘ setAutoCorrUnavg M A) ξ =
      (((A.card : ℝ)⁻¹ * ‖ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hcomp : (Complex.ofReal ∘ setAutoCorrUnavg M A) = fun z ↦ ((A.card : ℝ)⁻¹ : ℂ) *
      (Complex.ofReal ∘ ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight (-A))) z := by
    ext z; simp [setAutoCorrUnavg_apply, Complex.ofReal_mul]
  rw [hcomp, dft_smul, ZMod.dft_realConv_apply, dft_setRealWeight_neg_eq, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

private lemma realConv_setRealWeight_eq_intCast_weightConv {M : ℕ} [NeZero M]
    (A B : Finset (ZMod M)) (z : ZMod M) :
    ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight B) z =
      ((ZMod.weightConv (ZMod.setWeight A) (ZMod.setWeight B) z : ℤ) : ℝ) := by
  rw [ZMod.realConv_apply, ZMod.weightConv_comm, ZMod.weightConv_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Int.cast_mul, mul_comm, ZMod.setRealWeight_eq_intCast_setWeight,
    ZMod.setRealWeight_eq_intCast_setWeight]

private lemma setWeight_unitSmul {M : ℕ} (u : (ZMod M)ˣ) (A : Finset (ZMod M)) (x : ZMod M) :
    ZMod.setWeight (u • A) x = ZMod.setWeight A ((u⁻¹ : (ZMod M)ˣ) * x) := by
  rw [ZMod.setWeight_apply, ZMod.setWeight_apply]
  have hiff : x ∈ u • A ↔ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x ∈ A := by
    rw [Finset.mem_smul_finset]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x, hx, ?_⟩⟩
    · rwa [← hax, Units.smul_def, smul_eq_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
    · rw [Units.smul_def, smul_eq_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
  simp only [hiff]

private lemma setWeight_neg_unitSmul {M : ℕ} (u : (ZMod M)ˣ) (A : Finset (ZMod M)) (x : ZMod M) :
    ZMod.setWeight (-(u • A)) x = ZMod.setWeight (-A) ((u⁻¹ : (ZMod M)ˣ) * x) := by
  rw [ZMod.setWeight_apply, ZMod.setWeight_apply]
  have hiff : x ∈ -(u • A) ↔ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x ∈ -A := by
    rw [mem_neg_finset_iff, mem_neg_finset_iff, Finset.mem_smul_finset]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨-((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x, ?_, ?_⟩⟩
    · have h2 : -(((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x) = a := by
        rw [← mul_neg, ← hax, Units.smul_def, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mul]
      rw [h2]; exact ha
    · simpa [neg_mul] using hx
    · rw [Units.smul_def, smul_eq_mul, neg_mul, mul_neg, ← mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul]
  simp only [hiff]

private lemma weightConv_unitSmul {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) (A : Finset (ZMod M))
    (z : ZMod M) :
    ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z =
      ZMod.weightConv (ZMod.setWeight A) (ZMod.setWeight (-A)) ((u⁻¹ : (ZMod M)ˣ) * z) := by
  rw [ZMod.weightConv_apply, ZMod.weightConv_apply]
  refine Fintype.sum_equiv (u⁻¹).mulLeft _ _ fun y ↦ ?_
  have hmul : (u⁻¹).mulLeft y = ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * y := rfl
  rw [hmul, setWeight_unitSmul, setWeight_neg_unitSmul, mul_sub]

private lemma sum_units_weightConv_unitSmul_eq {M : ℕ} [NeZero M] (A : Finset (ZMod M))
    (z : ZMod M) :
    (∑ u : (ZMod M)ˣ, ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z) =
      ∑ u : (ZMod M)ˣ,
        ZMod.weightConv (ZMod.setWeight A) (ZMod.setWeight (-A)) ((u : ZMod M) * z) := by
  simp_rw [weightConv_unitSmul]; exact Fintype.sum_equiv (Equiv.inv (ZMod M)ˣ) _ _ fun _ ↦ rfl

private lemma isStepFun_sum_units_weightConv {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    ZMod.IsStepFun M (fun z : ZMod M ↦
      (∑ u : (ZMod M)ˣ,
        ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z : ℤ)) := by
  rw [ZMod.isStepFun_iff_forall_unitMul]
  intro v z
  rw [sum_units_weightConv_unitSmul_eq, sum_units_weightConv_unitSmul_eq]
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u ↦ ?_
  have hmul : Equiv.mulRight v u = u * v := rfl
  rw [hmul, Units.val_mul, mul_assoc]

private lemma sum_units_weightConv_nonneg {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (z : ZMod M) :
    0 ≤ ∑ u : (ZMod M)ˣ,
      ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z := by
  refine Finset.sum_nonneg fun u _ ↦ ?_
  rw [ZMod.weightConv_apply]
  refine Finset.sum_nonneg fun y _ ↦ mul_nonneg ?_ ?_ <;>
    (rw [ZMod.setWeight_apply]; split_ifs <;> norm_num)

private lemma mul_mem_gcdStratum_of_unit {M m : ℕ} [NeZero M] (u : (ZMod M)ˣ) {ξ : ZMod M}
    (hξ : ξ ∈ ZMod.gcdStratum M m) : (u : ZMod M) * ξ ∈ ZMod.gcdStratum M m :=
  (ZMod.isStepClosed_iff_forall_unitMul M (ZMod.gcdStratum M m : Set (ZMod M))).mp
    (ZMod.isStepClosed_gcdStratum M m) u ξ hξ

private lemma one_mem_gcdStratum_one {M : ℕ} [NeZero M] : (1 : ZMod M) ∈ ZMod.gcdStratum M 1 := by
  simpa using unit_mem_gcdStratum_one (1 : (ZMod M)ˣ)

private lemma deltaLowerBound_le_inv_card_mul_totient {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hA : A.Nonempty) :
    deltaLowerBound M ≤ ((A.card : ℝ) * (M.totient : ℝ))⁻¹ := by
  have htot : (0 : ℝ) < (M.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  have hden : (0 : ℝ) < (A.card : ℝ) * (M.totient : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hA.card_pos) htot
  have hAM : (A.card : ℝ) ≤ (M : ℝ) := by
    have hle : A.card ≤ M := by
      calc A.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ A
      _ = M := ZMod.card M
    exact_mod_cast hle
  rw [deltaLowerBound_def]
  exact (inv_le_inv₀ (mul_pos (Nat.cast_pos.mpr (NeZero.pos M)) htot) hden).mpr
    (mul_le_mul_of_nonneg_right hAM htot.le)

private lemma setAutoCorrAvg_empty {M : ℕ} [NeZero M] :
    setAutoCorrAvg M (∅ : Finset (ZMod M)) = 0 := by
  ext z
  simp [setAutoCorrAvg_apply, ZMod.unitAverage_apply, setAutoCorrUnavg_apply,
    ZMod.realConv_apply]

end PrivateHelpers

/-! ### Unaveraged Set Autocorrelations and Functional pd-Tilings from Proper Tilings -/

section UnaveragedAutoCorr

variable {M : ℕ} [NeZero M]

/-- Nonnegativity of the unaveraged autocorrelation $h^{(1)}_A(z) \ge 0$. -/
theorem setAutoCorrUnavg_nonneg (A : Finset (ZMod M)) (z : ZMod M) :
    0 ≤ setAutoCorrUnavg M A z := by
  rw [setAutoCorrUnavg_apply, ZMod.realConv_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (setRealWeight_nonneg A y) (setRealWeight_nonneg (-A) (z - y)))

/-- Value of $h^{(1)}_A$ at $0$: $h^{(1)}_A(0) = 1$ whenever $A$ is nonempty. -/
theorem setAutoCorrUnavg_zero {A : Finset (ZMod M)} (hA : A.Nonempty) :
    setAutoCorrUnavg M A 0 = 1 := by
  rw [setAutoCorrUnavg_apply, ZMod.realConv_apply]
  have hsum :
      (∑ y : ZMod M, ZMod.setRealWeight A y * ZMod.setRealWeight (-A) (0 - y)) =
        ∑ y : ZMod M, ZMod.setRealWeight A y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [zero_sub, ZMod.setRealWeight_apply, mem_neg_finset_iff, neg_neg]
    split_ifs <;> ring
  rw [hsum, ZMod.sum_setRealWeight]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hA.card_pos.ne')

/-- Total sum of the unaveraged autocorrelation: $\sum_{z \in \mathbb{Z}/M\mathbb{Z}} h^{(1)}_A(z)
= |A|$ whenever $A$ is nonempty. -/
theorem sum_setAutoCorrUnavg {A : Finset (ZMod M)} (hA : A.Nonempty) :
    ∑ z : ZMod M, setAutoCorrUnavg M A z = (A.card : ℝ) := by
  simp_rw [setAutoCorrUnavg_apply]
  rw [← Finset.mul_sum, ZMod.sum_realConv, ZMod.sum_setRealWeight, ZMod.sum_setRealWeight,
    Finset.card_neg, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hA.card_pos.ne'),
    one_mul]

/-- Total weight $|H^{(1)}_A| = |A|$ whenever $A$ is nonempty. -/
theorem totalWeight_setAutoCorrUnavg {A : Finset (ZMod M)} (hA : A.Nonempty) :
    totalWeight M (setAutoCorrUnavg M A) = (A.card : ℝ) := by
  rw [totalWeight_eq_sum, sum_setAutoCorrUnavg hA]

/-- The discrete Fourier transform of $\mathbf{1}_{-A}$ is the complex conjugate of
$\hat{\mathbf{1}}_A$. -/
theorem dft_setRealWeight_neg (A : Finset (ZMod M)) (ξ : ZMod M) :
    ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight (-A)) ξ =
      star (ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ) :=
  dft_setRealWeight_neg_eq A ξ

/-- Discrete Fourier transform of the unaveraged autocorrelation:
$\widehat{h^{(1)}_A}(\xi) = |A|^{-1} |\hat{\mathbf{1}}_A(\xi)|^2$. -/
theorem dft_setAutoCorrUnavg (A : Finset (ZMod M)) (ξ : ZMod M) :
    ZMod.dft (Complex.ofReal ∘ setAutoCorrUnavg M A) ξ =
      (((A.card : ℝ)⁻¹ * ‖ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ‖ ^ 2 : ℝ) : ℂ) :=
  dft_setAutoCorrUnavg_eq A ξ

/-- The discrete Fourier transform of $h^{(1)}_A$ is nonnegative and real everywhere. -/
theorem dft_setAutoCorrUnavg_isNonnegReal (A : Finset (ZMod M)) (ξ : ZMod M) :
    IsNonnegReal (ZMod.dft (Complex.ofReal ∘ setAutoCorrUnavg M A) ξ) := by
  rw [dft_setAutoCorrUnavg_eq A ξ, isNonnegReal_ofReal_iff]; positivity

/-- Cyclotomic divisibility equivalence between $H^{(1)}_A(X)$ and $A(X)$: for $m \mid M$ with
$m \ne 0$ and nonempty $A$, $\Phi_m(X) \mid H^{(1)}_A(X)$ in $\mathbb{R}[X]$ if and only if
$\Phi_m(X) \mid A(X)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_real_dvd_realMaskPoly_setAutoCorrUnavg_iff {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    {A : Finset (ZMod M)} (hA : A.Nonempty) :
    Polynomial.cyclotomic m ℝ ∣ ZMod.realMaskPoly M (setAutoCorrUnavg M A) ↔
      Polynomial.cyclotomic m ℤ ∣ ZMod.setMaskPoly A := by
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hm hm0,
    cyclotomic_dvd_setMaskPoly_iff_dft_zero hm hm0 A]
  refine forall₂_congr fun ξ _ ↦ ?_
  rw [dft_setAutoCorrUnavg A ξ, Complex.ofReal_eq_zero, mul_eq_zero, inv_eq_zero,
    Nat.cast_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  simp [hA.card_pos.ne']

/-- If $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ is a cyclic tiling, then $h^{(1)}_B$ is a pd-tiling
complement of $A$. -/
theorem isPdTilingComplement_setAutoCorrUnavg_of_isTiling {A B : Finset (ZMod M)}
    (h : ZMod.IsTiling A B) : IsPdTilingComplement M A (setAutoCorrUnavg M B) := by
  have hB : B.Nonempty := h.nonempty_right
  rw [isPdTilingComplement_iff_dft]
  refine ⟨setAutoCorrUnavg_zero hB, setAutoCorrUnavg_nonneg B,
    dft_setAutoCorrUnavg_isNonnegReal B, ?_, fun ξ hξ ↦ ?_⟩
  · rw [totalWeight_setAutoCorrUnavg hB, ← Nat.cast_mul, h.card_mul_card]
  · have hfour := ((isTiling_tfae_poly_cyclotomic_fourier A B).out 1 4).mp h
    rcases hfour.2 ξ hξ with hA0 | hB0
    · exact Or.inl hA0
    · exact Or.inr (by rw [dft_setAutoCorrUnavg B ξ, hB0, norm_zero]; simp)

/-- The prime-power cyclotomic divisor sets of $H^{(1)}_A(X)$ and $A(X)$ coincide when $A$ is
nonempty. -/
theorem realPrimePowCyclotomicDivisors_setAutoCorrUnavg {A : Finset (ZMod M)} (hA : A.Nonempty) :
    realPrimePowCyclotomicDivisors M (setAutoCorrUnavg M A) =
      ZMod.primePowCyclotomicDivisors A := by
  ext s
  rw [mem_realPrimePowCyclotomicDivisors_iff, ZMod.mem_primePowCyclotomicDivisors_iff]
  exact and_congr_right fun hsM ↦ and_congr_right fun hs ↦
    cyclotomic_real_dvd_realMaskPoly_setAutoCorrUnavg_iff hsM hs.ne_zero hA

/-- Condition `(T1)` for $H^{(1)}_A$ is equivalent to condition `(T1)` for $A$ when $A$ is
nonempty. -/
theorem realSatisfiesT1_setAutoCorrUnavg_iff {A : Finset (ZMod M)} (hA : A.Nonempty) :
    RealSatisfiesT1 M (setAutoCorrUnavg M A) ↔ ZMod.SatisfiesT1 A := by
  rw [realSatisfiesT1_iff_totalWeight_eq_prod_minFac, totalWeight_setAutoCorrUnavg hA,
    realPrimePowCyclotomicDivisors_setAutoCorrUnavg hA, ZMod.satisfiesT1_iff_nat, ← Nat.cast_prod,
    Nat.cast_inj]

/-- If $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ is a cyclic tiling, then $(h^{(1)}_A, h^{(1)}_B)$ is
a functional pd-tiling of $\mathbb{Z}/M\mathbb{Z}$ whose prime-power cyclotomic divisors match
those of $A$ and $B$, and both $H^{(1)}_A$ and $H^{(1)}_B$ satisfy `(T1)`. -/
theorem isFunctionalPdTiling_setAutoCorrUnavg_of_isTiling {A B : Finset (ZMod M)}
    (h : ZMod.IsTiling A B) :
    IsFunctionalPdTiling M (setAutoCorrUnavg M A) (setAutoCorrUnavg M B) ∧
      realPrimePowCyclotomicDivisors M (setAutoCorrUnavg M A) =
        ZMod.primePowCyclotomicDivisors A ∧
      RealSatisfiesT1 M (setAutoCorrUnavg M A) ∧ RealSatisfiesT1 M (setAutoCorrUnavg M B) := by
  have hA : A.Nonempty := h.nonempty_left
  have hB : B.Nonempty := h.nonempty_right
  refine ⟨?_, realPrimePowCyclotomicDivisors_setAutoCorrUnavg hA,
    (realSatisfiesT1_setAutoCorrUnavg_iff hA).mpr h.satisfiesT1_left,
    (realSatisfiesT1_setAutoCorrUnavg_iff hB).mpr h.satisfiesT1_right⟩
  rw [isFunctionalPdTiling_iff_dft_mul]
  refine ⟨⟨setAutoCorrUnavg_zero hA, setAutoCorrUnavg_nonneg A,
      dft_setAutoCorrUnavg_isNonnegReal A⟩,
    ⟨setAutoCorrUnavg_zero hB, setAutoCorrUnavg_nonneg B,
      dft_setAutoCorrUnavg_isNonnegReal B⟩, fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ZMod.dft_apply_zero, ZMod.dft_apply_zero]
    simp only [Function.comp_apply, ← Complex.ofReal_sum, sum_setAutoCorrUnavg hA,
      sum_setAutoCorrUnavg hB, ← Nat.cast_mul, h.card_mul_card, Complex.ofReal_natCast]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hξ)]
    have hfour := ((isTiling_tfae_poly_cyclotomic_fourier A B).out 1 4).mp h
    rcases hfour.2 ξ hξ with hA0 | hB0
    · rw [dft_setAutoCorrUnavg A ξ, hA0, norm_zero]; simp
    · rw [dft_setAutoCorrUnavg B ξ, hB0, norm_zero]; simp

end UnaveragedAutoCorr

/-! ### Unit-Averaged Autocorrelations and the Ramanujan–Möbius Step-Class DFT -/

section AveragedAutoCorr

variable {M : ℕ} [NeZero M]

/-- Representation of the unit-averaged autocorrelation as an average of unit dilates over
$R_1$. -/
theorem setAutoCorrAvg_eq_avg_dilate (A : Finset (ZMod M)) (z : ZMod M) :
    setAutoCorrAvg M A z =
      (M.totient : ℝ)⁻¹ * ∑ r ∈ ZMod.gcdStratum M 1, setAutoCorrDilate M A r z := by
  rw [setAutoCorrAvg_apply, ZMod.unitAverage_eq_avg_gcdStratum_one, card_gcdStratum_one]
  simp_rw [setAutoCorrDilate_apply]

/-- The unit-averaged autocorrelation $h_A$ is a step function on $\mathbb{Z}/M\mathbb{Z}$. -/
theorem isStepFun_setAutoCorrAvg (A : Finset (ZMod M)) :
    ZMod.IsStepFun M (setAutoCorrAvg M A) := by
  rw [setAutoCorrAvg_def]; exact ZMod.isStepFun_unitAverage M _

/-- Normalization at $0$: $h_A(0) = 1$ whenever $A$ is nonempty. -/
theorem setAutoCorrAvg_zero {A : Finset (ZMod M)} (hA : A.Nonempty) :
    setAutoCorrAvg M A 0 = 1 := by
  rw [setAutoCorrAvg_apply, ZMod.unitAverage_apply]
  have htot : (M.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  simp_rw [mul_zero, setAutoCorrUnavg_zero hA]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ htot]

/-- Nonnegativity of the unit-averaged autocorrelation $h_A(z) \ge 0$. -/
theorem setAutoCorrAvg_nonneg (A : Finset (ZMod M)) (z : ZMod M) : 0 ≤ setAutoCorrAvg M A z := by
  rw [setAutoCorrAvg_apply, ZMod.unitAverage_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun u _ ↦ setAutoCorrUnavg_nonneg A _)

/-- Total sum of the unit-averaged autocorrelation: $\sum_{z \in \mathbb{Z}/M\mathbb{Z}} h_A(z)
= |A|$ whenever $A$ is nonempty. -/
theorem sum_setAutoCorrAvg {A : Finset (ZMod M)} (hA : A.Nonempty) :
    ∑ z : ZMod M, setAutoCorrAvg M A z = (A.card : ℝ) := by
  rw [setAutoCorrAvg_def, ZMod.sum_unitAverage, sum_setAutoCorrUnavg hA]

/-- Total weight $|H_A| = |A|$ whenever $A$ is nonempty. -/
theorem totalWeight_setAutoCorrAvg {A : Finset (ZMod M)} (hA : A.Nonempty) :
    totalWeight M (setAutoCorrAvg M A) = (A.card : ℝ) := by
  rw [totalWeight_eq_sum, sum_setAutoCorrAvg hA]

/-- Möbius divisor-sum formula for the discrete Fourier transform of the indicator of a step
class $R_m$ ($m \mid M$). -/
theorem dft_gcdStratum_stepClass_formula {m : ℕ} (hm : m ∣ M) (ξ : ZMod M) :
    ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight (ZMod.gcdStratum M m)) ξ =
      ∑ d ∈ (Nat.gcd (M / m) ξ.val).divisors, (d : ℂ) * (μ ((M / m) / d) : ℂ) :=
  ZMod.dft_gcdStratum_eq_sum_moebius hm ξ

end AveragedAutoCorr

/-! ### Integer-Valued Unit Convolution Sum and $\delta_M$ Lower Bounds -/

section PositivityLowerBounds

variable {M : ℕ} [NeZero M]

/-- Representation of $h_A$ as $(|A|\,\varphi(M))^{-1}$ times the integer-valued convolution sum
$\sum_{u \in (\mathbb{Z}/M\mathbb{Z})^\times} (\mathbf{1}_{u A} \ast \mathbf{1}_{-u A})$. -/
theorem setAutoCorrAvg_eq_inv_mul_sum_weightConv (A : Finset (ZMod M)) (z : ZMod M) :
    setAutoCorrAvg M A z =
      ((A.card : ℝ) * (M.totient : ℝ))⁻¹ *
        ((∑ u : (ZMod M)ˣ,
          ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z : ℤ) : ℝ) := by
  rw [setAutoCorrAvg_apply, ZMod.unitAverage_apply]
  simp_rw [setAutoCorrUnavg_apply, ← Finset.mul_sum, ← mul_assoc, mul_inv]
  rw [mul_comm (M.totient : ℝ)⁻¹ (A.card : ℝ)⁻¹]
  congr 1
  rw [sum_units_weightConv_unitSmul_eq, Int.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ realConv_setRealWeight_eq_intCast_weightConv A (-A) _

/-- Physical-space lower bound: every nonzero value of $h_A$ satisfies
$h_A(z) \ge (|A|\,\varphi(M))^{-1} \ge \delta_M$. -/
theorem setAutoCorrAvg_ge_deltaLowerBound {A : Finset (ZMod M)} {z : ZMod M}
    (hz : setAutoCorrAvg M A z ≠ 0) :
    deltaLowerBound M ≤ ((A.card : ℝ) * (M.totient : ℝ))⁻¹ ∧
      ((A.card : ℝ) * (M.totient : ℝ))⁻¹ ≤ setAutoCorrAvg M A z := by
  have hAne : A.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    subst hEmp; simp at hz
  rw [setAutoCorrAvg_eq_inv_mul_sum_weightConv] at hz ⊢
  set S : ℤ := ∑ u : (ZMod M)ˣ,
    ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z
  have hS_ne : S ≠ 0 := fun h0 ↦ hz (by rw [h0, Int.cast_zero, mul_zero])
  have hS_ge_one : (1 : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr
      (lt_of_le_of_ne (sum_units_weightConv_nonneg A z) hS_ne.symm)
  have hden_pos : (0 : ℝ) < (A.card : ℝ) * (M.totient : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hAne.card_pos)
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M)))
  exact ⟨deltaLowerBound_le_inv_card_mul_totient hAne,
    le_mul_of_one_le_right (inv_nonneg.mpr hden_pos.le) hS_ge_one⟩

/-- Discrete Fourier transform of the unit-averaged autocorrelation:
$\hat{h}_A(\xi) = (|A|\,\varphi(M))^{-1} \sum_{r \in R_1} |\hat{\mathbf{1}}_A(r \xi)|^2$. -/
theorem dft_setAutoCorrAvg (A : Finset (ZMod M)) (ξ : ZMod M) :
    ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) ξ =
      (((((A.card : ℝ) * (M.totient : ℝ))⁻¹ *
        ∑ r ∈ ZMod.gcdStratum M 1,
          ‖ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) (r * ξ)‖ ^ 2) : ℝ) : ℂ) := by
  rw [setAutoCorrAvg_def, ZMod.dft_unitAverage]
  simp_rw [dft_setAutoCorrUnavg A]
  have hsum :
      (∑ u : (ZMod M)ˣ,
          (((A.card : ℝ)⁻¹ *
            ‖ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ((u : ZMod M) * ξ)‖ ^ 2 : ℝ) : ℂ)) =
        (((A.card : ℝ)⁻¹ *
          ∑ r ∈ ZMod.gcdStratum M 1,
            ‖ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) (r * ξ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_units_eq_sum_gcdStratum_one
      (fun r ↦ ‖ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) (r * ξ)‖ ^ 2)]
  rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1; rw [← mul_assoc, ← mul_inv, mul_comm (M.totient : ℝ) (A.card : ℝ)]

/-- The discrete Fourier transform of $h_A$ is nonnegative and real everywhere. -/
theorem dft_setAutoCorrAvg_isNonnegReal (A : Finset (ZMod M)) (ξ : ZMod M) :
    IsNonnegReal (ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) ξ) := by
  by_cases hA : A.Nonempty
  · rw [dft_setAutoCorrAvg A ξ, isNonnegReal_ofReal_iff]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have hcomp : Complex.ofReal ∘ setAutoCorrAvg M (∅ : Finset (ZMod M)) = 0 := by
      ext z; simp [setAutoCorrAvg_empty]
    rw [hcomp]
    have hdft0 : ZMod.dft (0 : ZMod M → ℂ) ξ = 0 := by simp [ZMod.dft_apply]
    rw [hdft0]; exact isNonnegReal_zero

/-- The discrete Fourier transform of the unnormalized unit-averaged integer convolution sum
$\sum_{u \in (\mathbb{Z}/M\mathbb{Z})^\times} \mathbf{1}_{u A} \ast \mathbf{1}_{-u A}$ is
integer-valued, proved by decomposing this step function into a $\mathbb{Z}$-linear combination
of stratum indicators `ZMod.gcdStratum M d` ($d \mid M$) and applying Lemma `\label{fl}`
(`ZMod.dft_gcdStratum_eq_ramanujanSum`). -/
theorem dft_sum_unit_autoCorr_isInt (A : Finset (ZMod M)) (ξ : ZMod M) :
    ∃ k : ℤ,
      ZMod.dft (Complex.ofReal ∘ fun z : ZMod M ↦
        ((∑ u : (ZMod M)ˣ,
          ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z : ℤ) : ℝ))
          ξ = (k : ℂ) := by
  let w : ZMod M → ℤ := fun z ↦
    ∑ u : (ZMod M)ˣ, ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) z
  have hw_step : ZMod.IsStepFun M w := isStepFun_sum_units_weightConv A
  have hd_gcd : ∀ d ∈ M.divisors, Nat.gcd (d : ZMod M).val M = d := fun d hd ↦ by
    have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd
    rcases eq_or_lt_of_le (Nat.le_of_dvd (NeZero.pos M) hd_dvd) with rfl | hd_lt
    · simp
    · rw [ZMod.val_natCast_of_lt hd_lt, Nat.gcd_eq_left hd_dvd]
  have hdft_decomp :
      ZMod.dft (Complex.ofReal ∘ fun z : ZMod M ↦ (w z : ℝ)) ξ =
        ∑ d ∈ M.divisors, (w (d : ZMod M) : ℂ) *
          ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight (ZMod.gcdStratum M d)) ξ := by
    rw [ZMod.dft_apply,
      ← Finset.sum_fiberwise_of_maps_to (g := fun j : ZMod M ↦ Nat.gcd j.val M)
        (fun j _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right j.val M, NeZero.ne M⟩)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hcongr :
        (∑ j : ZMod M with Nat.gcd j.val M = d,
            ZMod.stdAddChar (-(j * ξ)) • (Complex.ofReal ∘ fun z : ZMod M ↦ (w z : ℝ)) j) =
          (w (d : ZMod M) : ℂ) *
            ∑ j ∈ ZMod.gcdStratum M d, ZMod.stdAddChar (-(j * ξ)) := by
      rw [ZMod.gcdStratum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hwj : w j = w (d : ZMod M) :=
        (ZMod.isStepFun_iff.mp hw_step) ((Finset.mem_filter.mp hj).2.trans (hd_gcd d hd).symm)
      simp [Function.comp_apply, hwj, mul_comm]
    have hstratum :
        (∑ j ∈ ZMod.gcdStratum M d, ZMod.stdAddChar (-(j * ξ))) =
          ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight (ZMod.gcdStratum M d)) ξ := by
      rw [ZMod.dft_apply]
      simp_rw [Function.comp_apply, ZMod.setRealWeight_apply, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, mul_boole, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcongr, hstratum]
  refine ⟨∑ d ∈ M.divisors, w (d : ZMod M) * PaperLib.Nat.ramanujanSum (M / d) ξ.val, ?_⟩
  rw [hdft_decomp, Int.cast_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Int.cast_mul, ZMod.dft_gcdStratum_eq_ramanujanSum (Nat.dvd_of_mem_divisors hd) ξ]

/-- Frequency-space lower bound: every nonzero value of $\hat{h}_A$ is a nonnegative real
number bounded below by $(|A|\,\varphi(M))^{-1} \ge \delta_M$. -/
theorem dft_setAutoCorrAvg_ge_deltaLowerBound {A : Finset (ZMod M)} {ξ : ZMod M}
    (hξ : ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) ξ ≠ 0) :
    IsNonnegReal (ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) ξ) ∧
      deltaLowerBound M ≤ ((A.card : ℝ) * (M.totient : ℝ))⁻¹ ∧
      ((A.card : ℝ) * (M.totient : ℝ))⁻¹ ≤
        (ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) ξ).re := by
  have hnn := dft_setAutoCorrAvg_isNonnegReal A ξ
  have hAne : A.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp; subst hEmp; apply hξ
    have hcomp : Complex.ofReal ∘ setAutoCorrAvg M (∅ : Finset (ZMod M)) = 0 := by
      ext z; simp [setAutoCorrAvg_empty]
    rw [hcomp]; simp [ZMod.dft_apply]
  have hden_pos : (0 : ℝ) < (A.card : ℝ) * (M.totient : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hAne.card_pos)
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M)))
  let c : ℝ := ((A.card : ℝ) * (M.totient : ℝ))⁻¹
  have hfactor : (Complex.ofReal ∘ setAutoCorrAvg M A) = fun z : ZMod M ↦ (c : ℂ) *
      (Complex.ofReal ∘ fun y : ZMod M ↦ ((∑ u : (ZMod M)ˣ,
        ZMod.weightConv (ZMod.setWeight (u • A)) (ZMod.setWeight (-(u • A))) y : ℤ) : ℝ)) z := by
    ext z; rw [Function.comp_apply, Function.comp_apply, setAutoCorrAvg_eq_inv_mul_sum_weightConv,
      Complex.ofReal_mul]
  obtain ⟨k, hk⟩ := dft_sum_unit_autoCorr_isInt A ξ
  have hdft_eq : ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) ξ = ((c * (k : ℝ) : ℝ) : ℂ) := by
    rw [hfactor, dft_smul, hk, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  have hre : (ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) ξ).re = c * (k : ℝ) := by
    rw [hdft_eq, Complex.ofReal_re]
  have hk_ne : k ≠ 0 := fun hk0 ↦ hξ (by rw [hdft_eq, hk0, Int.cast_zero, mul_zero,
    Complex.ofReal_zero])
  have hk_nonneg : 0 ≤ k := by
    have hmul : 0 ≤ c * (k : ℝ) := by rw [← hre]; exact (isNonnegReal_iff.mp hnn).1
    exact_mod_cast nonneg_of_mul_nonneg_right hmul (inv_pos.mpr hden_pos)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (lt_of_le_of_ne hk_nonneg hk_ne.symm)
  refine ⟨hnn, deltaLowerBound_le_inv_card_mul_totient hAne, ?_⟩
  rw [hre]; exact le_mul_of_one_le_right (inv_nonneg.mpr hden_pos.le) hk_ge_one

end PositivityLowerBounds

/-! ### Cyclotomic Preservation and Condition `(T1)` under Averaging -/

section AveragingPreservation

variable {M : ℕ} [NeZero M]

/-- Invariance of cyclotomic divisibility under unit dilation: for $m \mid M$ ($m \ne 0$) and
$r \in R_1$, $\Phi_m(X) \mid H^{(r)}_A(X)$ if and only if $\Phi_m(X) \mid H^{(1)}_A(X)$. -/
theorem cyclotomic_dvd_setAutoCorrDilate_iff {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    {r : ZMod M} (hr : r ∈ ZMod.gcdStratum M 1) (A : Finset (ZMod M)) :
    Polynomial.cyclotomic m ℝ ∣ ZMod.realMaskPoly M (setAutoCorrDilate M A r) ↔
      Polynomial.cyclotomic m ℝ ∣ ZMod.realMaskPoly M (setAutoCorrUnavg M A) := by
  obtain ⟨u, rfl⟩ := unit_of_mem_gcdStratum_one hr
  have hdil : (Complex.ofReal ∘ setAutoCorrDilate M A (u : ZMod M)) =
      fun z ↦ (Complex.ofReal ∘ setAutoCorrUnavg M A) ((u : ZMod M) * z) := by
    ext z; simp [setAutoCorrDilate_apply]
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hm hm0,
    ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hm hm0]
  refine ⟨fun h ξ hξ ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · have h0 := h ((u : ZMod M) * ξ) (mul_mem_gcdStratum_of_unit u hξ)
    rw [hdil, ZMod.dft_comp_unitMul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul, dft_setAutoCorrUnavg A] at h0
    rw [dft_setAutoCorrUnavg A]; exact h0
  · rw [hdil, ZMod.dft_comp_unitMul, dft_setAutoCorrUnavg A]
    have h0 := h (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * ξ) (mul_mem_gcdStratum_of_unit u⁻¹ hξ)
    rw [dft_setAutoCorrUnavg A] at h0; exact h0

/-- Cyclotomic divisibility equivalence between $H_A(X)$ and $A(X)$: for $m \mid M$ with $m \ne 0$
and nonempty $A$, $\Phi_m(X) \mid H_A(X)$ in $\mathbb{R}[X]$ if and only if
$\Phi_m(X) \mid A(X)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_real_dvd_realMaskPoly_setAutoCorrAvg_iff {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    {A : Finset (ZMod M)} (hA : A.Nonempty) :
    Polynomial.cyclotomic m ℝ ∣ ZMod.realMaskPoly M (setAutoCorrAvg M A) ↔
      Polynomial.cyclotomic m ℤ ∣ ZMod.setMaskPoly A := by
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hm hm0,
    cyclotomic_dvd_setMaskPoly_iff_dft_zero hm hm0 A]
  have hden : ((A.card : ℝ) * (M.totient : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne')
      (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'))
  refine ⟨fun h ξ hξ ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · have h0 := h ξ hξ
    rw [dft_setAutoCorrAvg A ξ, Complex.ofReal_eq_zero, mul_eq_zero, or_iff_right hden,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0
    have h1 := h0 1 one_mem_gcdStratum_one
    rw [one_mul, sq_eq_zero_iff, norm_eq_zero] at h1; exact h1
  · rw [dft_setAutoCorrAvg A ξ, Complex.ofReal_eq_zero, mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun r hr ↦ ?_)
    obtain ⟨u, rfl⟩ := unit_of_mem_gcdStratum_one hr
    rw [h ((u : ZMod M) * ξ) (mul_mem_gcdStratum_of_unit u hξ), norm_zero, sq, mul_zero]

/-- The prime-power cyclotomic divisor sets of $H_A(X)$ and $A(X)$ coincide when $A$ is
nonempty. -/
theorem realPrimePowCyclotomicDivisors_setAutoCorrAvg {A : Finset (ZMod M)} (hA : A.Nonempty) :
    realPrimePowCyclotomicDivisors M (setAutoCorrAvg M A) =
      ZMod.primePowCyclotomicDivisors A := by
  ext s
  rw [mem_realPrimePowCyclotomicDivisors_iff, ZMod.mem_primePowCyclotomicDivisors_iff]
  exact and_congr_right fun hsM ↦ and_congr_right fun hs ↦
    cyclotomic_real_dvd_realMaskPoly_setAutoCorrAvg_iff hsM hs.ne_zero hA

/-- Condition `(T1)` for $H_A$ is equivalent to condition `(T1)` for $A$ when $A$ is
nonempty. -/
theorem realSatisfiesT1_setAutoCorrAvg_iff {A : Finset (ZMod M)} (hA : A.Nonempty) :
    RealSatisfiesT1 M (setAutoCorrAvg M A) ↔ ZMod.SatisfiesT1 A := by
  rw [realSatisfiesT1_iff_totalWeight_eq_prod_minFac, totalWeight_setAutoCorrAvg hA,
    realPrimePowCyclotomicDivisors_setAutoCorrAvg hA, ZMod.satisfiesT1_iff_nat, ← Nat.cast_prod,
    Nat.cast_inj]

/-- If $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ is a cyclic tiling, then the unit-averaged
autocorrelations $(h_A, h_B)$ form a functional pd-tiling of $\mathbb{Z}/M\mathbb{Z}$ such
that both $H_A$ and $H_B$ satisfy `(T1)`. -/
theorem isFunctionalPdTiling_setAutoCorrAvg_of_isTiling {A B : Finset (ZMod M)}
    (h : ZMod.IsTiling A B) :
    IsFunctionalPdTiling M (setAutoCorrAvg M A) (setAutoCorrAvg M B) ∧
      RealSatisfiesT1 M (setAutoCorrAvg M A) ∧ RealSatisfiesT1 M (setAutoCorrAvg M B) := by
  have hA : A.Nonempty := h.nonempty_left
  have hB : B.Nonempty := h.nonempty_right
  refine ⟨?_, (realSatisfiesT1_setAutoCorrAvg_iff hA).mpr h.satisfiesT1_left,
    (realSatisfiesT1_setAutoCorrAvg_iff hB).mpr h.satisfiesT1_right⟩
  rw [isFunctionalPdTiling_iff_dft_mul]
  refine ⟨⟨setAutoCorrAvg_zero hA, setAutoCorrAvg_nonneg A, dft_setAutoCorrAvg_isNonnegReal A⟩,
    ⟨setAutoCorrAvg_zero hB, setAutoCorrAvg_nonneg B, dft_setAutoCorrAvg_isNonnegReal B⟩,
    fun ξ ↦ ?_⟩
  have hstep_zero : ∀ (C : Finset (ZMod M)),
      ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight C) ξ = 0 →
      ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M C) ξ = 0 := fun C hC0 ↦ by
    rw [dft_setAutoCorrAvg C ξ, Complex.ofReal_eq_zero, mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun r hr ↦ ?_)
    obtain ⟨u, rfl⟩ := unit_of_mem_gcdStratum_one hr
    have hstep := (ZMod.isStepClosed_iff_forall_unitMul M _).mp
      (ZMod.isStepClosed_zeroSet_dft_setRealWeight C) u ξ hC0
    rw [hstep, norm_zero, sq, mul_zero]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ZMod.dft_apply_zero, ZMod.dft_apply_zero]
    simp only [Function.comp_apply, ← Complex.ofReal_sum, sum_setAutoCorrAvg hA,
      sum_setAutoCorrAvg hB, ← Nat.cast_mul, h.card_mul_card, Complex.ofReal_natCast]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hξ)]
    have hfour := ((isTiling_tfae_poly_cyclotomic_fourier A B).out 1 4).mp h
    rcases hfour.2 ξ hξ with hA0 | hB0
    · rw [hstep_zero A hA0, zero_mul]
    · rw [hstep_zero B hB0, mul_zero]

end AveragingPreservation

end Papers.arxiv_2411_03854
